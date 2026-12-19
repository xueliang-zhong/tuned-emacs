import LeanElc.WF.Check
import LeanElc.Semantics.Run

namespace LeanElc

/-- A basic block: a maximal straight-line run of instructions starting at
`start` (inclusive) and ending at a control transfer. -/
structure BasicBlock where
  start  : Nat
  instrs : List (Nat × Instr × Nat)
  succs  : List Nat
deriving Repr

/-- Reconstructed control-flow graph of a bytecode object. -/
structure CFG where
  blocks    : List BasicBlock
  entry     : Nat
  backEdges : List (Nat × Nat)
deriving Repr

namespace CFG

def controlTargets : Instr → List Nat
  | .goto t | .gotoIfNil t | .gotoIfNotNil t
  | .gotoIfNilElsePop t | .gotoIfNotNilElsePop t
  | .pushcatch t | .pushconditioncase t => [t]
  | _ => []

def isControl : Instr → Bool
  | .goto _ | .gotoIfNil _ | .gotoIfNotNil _
  | .gotoIfNilElsePop _ | .gotoIfNotNilElsePop _
  | .ret | .pushcatch _ | .pushconditioncase _ => true
  | _ => false

def leaders (triples : List (Nat × Instr × Nat)) : List Nat :=
  match triples with
  | [] => []
  | (p0, _, _) :: _ =>
      let ps := p0 :: triples.filterMap (fun t =>
        if isControl t.2.1 then
          some t.2.2  -- next pc after a control transfer
        else none)
      let targets := triples.flatMap (fun t => controlTargets t.2.1)
      (p0 :: (targets ++ ps)).eraseDups

def splitBlocks (triples : List (Nat × Instr × Nat)) (leaders : List Nat) :
    List (Nat × List (Nat × Instr × Nat)) :=
  let rec go (ts : List (Nat × Instr × Nat))
      (curStart : Nat) (curAcc : List (Nat × Instr × Nat))
      (acc : List (Nat × List (Nat × Instr × Nat))) :
      List (Nat × List (Nat × Instr × Nat)) :=
    match ts with
    | [] =>
        if curAcc.isEmpty then acc.reverse
        else (curStart, curAcc.reverse) :: acc.reverse
    | t :: rest =>
        if leaders.contains t.1 && !curAcc.isEmpty && t.1 != curStart then
          go rest t.1 [t] ((curStart, curAcc.reverse) :: acc)
        else
          go rest curStart (t :: curAcc) acc
  match triples with
  | [] => []
  | (p0, _, _) :: _ => go triples p0 [] []

def blockSuccs (starts : List Nat) (ts : List (Nat × Instr × Nat)) : List Nat :=
  match ts.getLast? with
  | none => []
  | some (_, instr, nextPc) =>
      let nextSucc := if starts.contains nextPc then [nextPc] else []
      match instr with
      | .goto t => if starts.contains t then [t] else []
      | .gotoIfNil t | .gotoIfNotNil t
      | .gotoIfNilElsePop t | .gotoIfNotNilElsePop t
      | .pushcatch t | .pushconditioncase t =>
          let a := if starts.contains t then [t] else []
          (a ++ nextSucc).eraseDups
      | .ret => []
      | _ => nextSucc

/-- Build the CFG of a code object.  Returns an error if the bytes do not
decode linearly. -/
def build (c : Code) : Except String CFG :=
  match WF.linearScan c with
  | .error e => .error s!"linear decode failed: {repr e}"
  | .ok triples =>
      let ls := leaders triples
      let raw := splitBlocks triples ls
      let starts := raw.map Prod.fst
      let blocks := raw.map (fun (p, ts) => (p, ts, blockSuccs starts ts))
      let blocks := blocks.map (fun (p, ts, succs) =>
        { start := p, instrs := ts, succs := succs })
      let edges := blocks.flatMap (fun b => b.succs.map (fun s => (b.start, s)))
      let backEdges := edges.filter (fun e => e.2 ≤ e.1)
      let entry := match blocks.head? with | some b => b.start | none => 0
      .ok { blocks := blocks, entry := entry, backEdges := backEdges }

/-- Loop headers are targets of back edges. -/
def loopHeaders (g : CFG) : List Nat :=
  (g.backEdges.map Prod.snd).eraseDups

end CFG

end LeanElc
