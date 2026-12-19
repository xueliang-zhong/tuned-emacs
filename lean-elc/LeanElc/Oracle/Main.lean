import LeanElc.Loader
import LeanElc.WF.Check
import LeanElc.Lift.CFG
import LeanElc.Equiv.Pass
import LeanElc.Equiv.Context

open LeanElc

namespace LeanElc.Oracle

def jStr (s : String) : String := Loader.Write.jsonStr s

def serializeOutcome (fuel : Nat) (o : Outcome) : String :=
  let encodeRoots (roots : List Val) (σ : State) : List String × List String :=
    let s0 := Loader.Write.initSer σ
    let rec go (roots : List Val) (s : Loader.Write.SerState) (acc : List String)
        : Loader.Write.SerState × List String :=
      match roots with
      | [] => (s, acc.reverse)
      | r :: rest =>
          let (rj, s1) := Loader.Write.encVal fuel r s
          go rest s1 (rj :: acc)
    let (s1, rootsJ) := go roots s0 []
    let objJs : List String :=
      (List.range s1.descs.size).map fun i =>
        match s1.descs[i]? with
        | some (some d) => d
        | _ => "[\"opaque\",\"missing\"]"
    (rootsJ, objJs)
  match o with
  | .ret v σ =>
      let (rs, objs) := encodeRoots [v] σ
      "{\"kind\":\"ret\",\"value\":" ++ (rs.headD "null")
        ++ ",\"objects\":[" ++ String.intercalate "," objs ++ "]}"
  | .signal sym data σ =>
      let (rs, objs) := encodeRoots [sym, data] σ
      "{\"kind\":\"signal\",\"sym\":" ++ (rs.headD "null")
        ++ ",\"data\":" ++ (rs.getD 1 "null")
        ++ ",\"objects\":[" ++ String.intercalate "," objs ++ "]}"
  | .throw tag v σ =>
      let (rs, objs) := encodeRoots [tag, v] σ
      "{\"kind\":\"throw\",\"tag\":" ++ (rs.headD "null")
        ++ ",\"val\":" ++ (rs.getD 1 "null")
        ++ ",\"objects\":[" ++ String.intercalate "," objs ++ "]}"
  | .stuck why =>
      "{\"kind\":\"stuck\",\"reason\":" ++ jStr (reprStr why) ++ "}"
  | .oom => "{\"kind\":\"oom\"}"

def runCases (lf : LoadedFile) (casesRoot : Lean.Json) : Except String (List String) := do
  let objsJson ← Loader.getField casesRoot "objects" >>= Loader.asArr
  let casesJson ← Loader.getField casesRoot "cases" >>= Loader.asArr
  let baseRS : Loader.ResolveState :=
    { st := lf.state, objs := objsJson
    , resolved := Array.replicate objsJson.size none }
  let fuel := 1000000
  let rec go (i : Nat) (rs : Loader.ResolveState) (acc : List String)
      : Except String (List String) := do
    if i < casesJson.size then
      let cj := casesJson[i]!
      let fnameJ ← Loader.getField cj "function"
      let fname ← Loader.asStr fnameJ
      let argsJ ← Loader.getField cj "args" >>= Loader.asArr
      let (argsArr, rs1) ← Loader.resolveVals fuel argsJ rs
      let args := argsArr.toList
      match lf.functions.find? (fun f => f.name == fname) with
      | none => throw s!"no exported function {fname}"
      | some f =>
          let out := run_bc 100000 f.code args rs1.st
          let line := serializeOutcome fuel out
          go (i + 1) rs1 (line :: acc)
    else pure acc.reverse
  go 0 baseRS []

end LeanElc.Oracle

open LeanElc LeanElc.Oracle

def main (args : List String) : IO UInt32 := do
  match args with
  | ["roundtrip", programPath, outPath] =>
      let programText ← IO.FS.readFile programPath
      match Loader.loadElcjString programText with
      | .error e => IO.eprintln s!"load error: {e}"; pure 1
      | .ok lf =>
          IO.FS.writeFile outPath (Loader.writeElcj lf)
          pure 0
  | ["cfg", programPath] =>
      let programText ← IO.FS.readFile programPath
      match Loader.loadElcjString programText with
      | .error e => IO.eprintln s!"load error: {e}"; pure 1
      | .ok lf =>
          let mut ok := true
          for f in lf.functions do
            match CFG.build f.code with
            | .error e =>
                IO.println s!"cfg {f.name} FAIL {e}"
                ok := false
            | .ok g =>
                let headers := CFG.loopHeaders g
                IO.println s!"cfg {f.name} blocks={g.blocks.length} backEdges={g.backEdges.length} headers={headers}"
          pure (if ok then 0 else 1)
  | ["wf", programPath] =>
      let programText ← IO.FS.readFile programPath
      match Loader.loadElcjString programText with
      | .error e => IO.eprintln s!"load error: {e}"; pure 1
      | .ok lf =>
          let mut ok := true
          for f in lf.functions do
            match WF.checkWF f.code with
            | .ok info =>
                IO.println s!"wf {f.name} ok instrs={info.instrs.length}"
            | .error e =>
                IO.println s!"wf {f.name} FAIL {repr e}"
                ok := false
          pure (if ok then 0 else 1)
  | ["tv"] =>
      let mut ok := true
      for r in RewriteRule.allExamples do
        let b := RewriteRule.boundedCheck r
        IO.println s!"tv {RewriteRule.name r} {if b then "ok" else "FAIL"}"
        if !b then
          ok := false
      let (rwOpt, changed) := applyAdd1NegatePass rwContextOrigCode
      let b := changed &&
        boundedCheckMany rwContextOrigCode rwOpt rwContextInputs ({} : State) 32
      IO.println s!"tv-context add1-negate-context {if b then "ok" else "FAIL"}"
      if !b then
        ok := false
      pure (if ok then 0 else 1)
  | [programPath, casesPath] =>
      let programText ← IO.FS.readFile programPath
      match Loader.loadElcjString programText with
      | .error e => IO.eprintln s!"load error: {e}"; pure 1
      | .ok lf =>
          let casesText ← IO.FS.readFile casesPath
          match Lean.Json.parse casesText with
          | .error e => IO.eprintln s!"cases parse error: {e}"; pure 1
          | .ok casesRoot =>
              match runCases lf casesRoot with
              | .error e => IO.eprintln s!"run error: {e}"; pure 1
              | .ok lines =>
                  for line in lines do
                    IO.println line
                  pure 0
  | _ =>
      IO.eprintln "usage: lean-elc-run PROGRAM.elcj CASES.json | roundtrip IN OUT"
      pure 1
