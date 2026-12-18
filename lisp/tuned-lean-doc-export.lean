-- Write the documentation table of this toolchain for `tuned-lean-doc.el'.
-- Usage: lean --run tuned-lean-doc-export.lean OUTPUT-FILE
-- One JSON array [category, first token, syntax kind, documentation] a line.
import Lean
open Lean Parser

unsafe def main (args : List String) : IO Unit := do
  let [output] := args | throw (IO.userError "usage: OUTPUT-FILE")
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[`Lean] {} (loadExts := true)
  let categories := (parserExtension.getState env).categories
  let mut out := #[]
  for cat in [`tactic, `conv, `term, `command, `attr] do
    let some c := categories.find? cat | continue
    for (kind, _) in c.kinds.toList do
      try
        let (_, p) ← mkParserOfConstant categories kind |>.run { env, opts := {} }
        let tokens := match p.info.firstTokens with
          | .tokens ts => ts
          | .optTokens ts => ts
          | _ => []
        let doc := (← findDocString? env kind).getD ""
        for t in tokens do
          -- Undocumented tokens too: `#check' is one token, not `check'.
          out := out.push (Json.arr #[cat.toString, t.trimAscii.toString, kind.toString, doc]).compress
      catch _ => pure ()
  IO.FS.writeFile output (String.intercalate "\n" out.toList ++ "\n")
