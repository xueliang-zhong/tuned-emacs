import LeanElc.Semantics.Run

namespace LeanElc

inductive WFError where
  | linearDecode (pc : Nat) (why : StuckReason)
  | emptyCode
  | badTarget (pc target : Nat)
  | stackUnderflow (pc need avail : Nat)
  | stackOverflow (pc depth maxdepth : Nat)
  | badStackIndex (pc idx depth : Nat)
  | badConstant (pc idx : Nat)
  | badVar (pc idx : Nat)
  | depthConflict (pc d1 d2 : Nat)
  | fuelExhausted
deriving Repr

/-- Verified information about a code object: the instruction boundary
table `(pc, instruction, nextPc)` and the computed stack depth function. -/
structure WFInfo where
  instrs  : List (Nat × Instr × Nat)
  depthAt : Nat → Option Nat

namespace WF

def findInstr : List (Nat × Instr × Nat) → Nat → Option (Instr × Nat)
  | [], _ => none
  | (tpc, instr, next) :: rest, pc =>
      if tpc == pc then some (instr, next) else findInstr rest pc

def isBoundary (instrs : List (Nat × Instr × Nat)) (pc : Nat) : Bool :=
  match findInstr instrs pc with
  | some _ => true
  | none => false

/-- Linearly decode the whole byte stream, checking that operands are in
range and every instruction advances the pc. -/
def linearScanAux (c : Code) : Nat → Nat → List (Nat × Instr × Nat)
    → Except WFError (List (Nat × Instr × Nat))
  | 0, pc, _ => .error (.linearDecode pc (.invalidOperand pc "scan fuel"))
  | fuel + 1, pc, acc =>
      if pc == c.bytes.size then
        .ok acc.reverse
      else if pc > c.bytes.size then
        .error (.linearDecode pc (.endOfCode pc))
      else
        match c.decodeAt pc with
        | .error why => .error (.linearDecode pc why)
        | .ok (instr, nextPc) =>
            if nextPc ≤ pc || nextPc > c.bytes.size then
              .error (.linearDecode pc (.invalidOperand pc "bad instruction length"))
            else
              linearScanAux c fuel nextPc ((pc, instr, nextPc) :: acc)

def linearScan (c : Code) : Except WFError (List (Nat × Instr × Nat)) :=
  linearScanAux c (c.bytes.size + 1) 0 []

def checkConst (c : Code) (pc idx : Nat) : Except WFError Unit :=
  if idx < c.consts.size then .ok ()
  else .error (.badConstant pc idx)

def checkVar (c : Code) (pc idx : Nat) : Except WFError Unit :=
  if idx < c.consts.size then
    match c.consts[idx]? with
    | some (.sym _) => .ok ()
    | _ => .error (.badVar pc idx)
  else .error (.badConstant pc idx)

def edgeTo (instrs : List (Nat × Instr × Nat)) (pc target depth : Nat)
    : Except WFError (Nat × Nat) :=
  if isBoundary instrs target then .ok (target, depth)
  else .error (.badTarget pc target)

def need (pc d n : Nat) : Except WFError Unit :=
  if n ≤ d then .ok () else .error (.stackUnderflow pc n d)

/-- Check local stack discipline and compute outgoing control-flow edges
with their incoming stack depths. -/
def localCheck (c : Code) (instrs : List (Nat × Instr × Nat))
    (pc d : Nat) (instr : Instr) (nextPc : Nat)
    : Except WFError (List (Nat × Nat)) := do
  match instr with
  | .stackRef n =>
      if n < d then
        let e ← edgeTo instrs pc nextPc (d + 1)
        pure [e]
      else .error (.badStackIndex pc n d)
  | .stackSet n =>
      if n < d && 1 ≤ d then
        let e ← edgeTo instrs pc nextPc (d - 1)
        pure [e]
      else .error (.badStackIndex pc n d)
  | .discard =>
      need pc d 1
      let e ← edgeTo instrs pc nextPc (d - 1)
      pure [e]
  | .discardN n preserve =>
      let req := if preserve then n + 1 else n
      need pc d req
      let e ← edgeTo instrs pc nextPc (d - n)
      pure [e]
  | .dup =>
      need pc d 1
      let e ← edgeTo instrs pc nextPc (d + 1)
      pure [e]
  | .constant idx =>
      checkConst c pc idx
      let e ← edgeTo instrs pc nextPc (d + 1)
      pure [e]
  | .goto target =>
      let e ← edgeTo instrs pc target d
      pure [e]
  | .gotoIfNil target | .gotoIfNotNil target =>
      need pc d 1
      let e1 ← edgeTo instrs pc target (d - 1)
      let e2 ← edgeTo instrs pc nextPc (d - 1)
      pure [e1, e2]
  | .gotoIfNilElsePop target | .gotoIfNotNilElsePop target =>
      need pc d 1
      let e1 ← edgeTo instrs pc target d
      let e2 ← edgeTo instrs pc nextPc (d - 1)
      pure [e1, e2]
  | .ret =>
      need pc d 1
      pure []
  | .call nargs =>
      need pc d (nargs + 1)
      let e ← edgeTo instrs pc nextPc (d - nargs)
      pure [e]
  | .switch =>
      need pc d 2
      let e ← edgeTo instrs pc nextPc (d - 2)
      pure [e]
  | .car | .cdr | .carSafe | .cdrSafe | .isNot | .consp | .symbolp
  | .listp | .stringp | .integerp | .numberp | .add1 | .sub1 | .negate
  | .length | .symbolValue | .symbolFunction | .nreverse =>
      need pc d 1
      let e ← edgeTo instrs pc nextPc d
      pure [e]
  | .eq | .memq | .member | .assq | .equal | .nth | .nthcdr
  | .plus | .diff | .mult | .quo | .rem | .numEq | .gtr | .lss
  | .leq | .geq | .max | .min | .aref | .elt | .cons | .concat2
  | .stringEq | .stringLt | .setcar | .setcdr | .nconc =>
      need pc d 2
      let e ← edgeTo instrs pc nextPc (d - 1)
      pure [e]
  | .aset | .substring | .concat3 =>
      need pc d 3
      let e ← edgeTo instrs pc nextPc (d - 2)
      pure [e]
  | .concat4 =>
      need pc d 4
      let e ← edgeTo instrs pc nextPc (d - 3)
      pure [e]
  | .list1 => need pc d 1; let e ← edgeTo instrs pc nextPc d; pure [e]
  | .list2 => need pc d 2; let e ← edgeTo instrs pc nextPc (d - 1); pure [e]
  | .list3 => need pc d 3; let e ← edgeTo instrs pc nextPc (d - 2); pure [e]
  | .list4 => need pc d 4; let e ← edgeTo instrs pc nextPc (d - 3); pure [e]
  | .listN n =>
      need pc d n
      let e ← edgeTo instrs pc nextPc (d - n + 1)
      pure [e]
  | .concatN n =>
      need pc d n
      let e ← edgeTo instrs pc nextPc (d - n + 1)
      pure [e]
  | .varref idx =>
      checkVar c pc idx
      let e ← edgeTo instrs pc nextPc (d + 1)
      pure [e]
  | .varset idx | .varbind idx =>
      checkVar c pc idx
      need pc d 1
      let e ← edgeTo instrs pc nextPc (d - 1)
      pure [e]
  | .unbind _ | .pophandler =>
      let e ← edgeTo instrs pc nextPc d
      pure [e]
  | .pushcatch target | .pushconditioncase target =>
      need pc d 1
      let eTarget ← edgeTo instrs pc target d
      let eFall ← edgeTo instrs pc nextPc (d - 1)
      pure [eTarget, eFall]
  | .unwindProtect =>
      need pc d 1
      let e ← edgeTo instrs pc nextPc (d - 1)
      pure [e]
  | .set | .fset | .get =>
      need pc d 2
      let e ← edgeTo instrs pc nextPc (d - 1)
      pure [e]
  | .raw _ _ => pure []

/-- Add one control-flow edge to the depth map.  Returns the updated map
and whether a new work item was created. -/
def addEdge (c : Code) (instrs : List (Nat × Instr × Nat))
    (depths : Nat → Option Nat) (target d : Nat)
    : Except WFError ((Nat → Option Nat) × Option (Nat × Nat)) :=
  if isBoundary instrs target then
    match depths target with
    | some d' =>
        if d == d' then .ok (depths, none)
        else .error (.depthConflict target d d')
    | none =>
        if d > c.maxdepth then .error (.stackOverflow target d c.maxdepth)
        else .ok ((fun q => if q == target then some d else depths q), some (target, d))
  else .error (.badTarget 0 target)

def addEdges (c : Code) (instrs : List (Nat × Instr × Nat))
    (edges : List (Nat × Nat)) (depths : Nat → Option Nat) :
    Except WFError ((Nat → Option Nat) × List (Nat × Nat)) :=
  match edges with
  | [] => .ok (depths, [])
  | (target, d) :: rest =>
      match addEdge c instrs depths target d with
      | .error e => .error e
      | .ok (depths', newItem) =>
          match addEdges c instrs rest depths' with
          | .error e => .error e
          | .ok (depths'', items) =>
              match newItem with
              | some item => .ok (depths'', item :: items)
              | none => .ok (depths'', items)

def wfLoop (c : Code) (instrs : List (Nat × Instr × Nat)) :
    Nat → List (Nat × Nat) → (Nat → Option Nat) → List Nat → Except WFError WFInfo
  | 0, _, _, _ => .error .fuelExhausted
  | fuel + 1, work, depths, done =>
      match work with
      | [] => .ok { instrs := instrs, depthAt := depths }
      | (pc, d) :: restWork =>
          if done.contains pc then
            wfLoop c instrs fuel restWork depths done
          else
            match findInstr instrs pc with
            | none => .error (.badTarget pc pc)
            | some (instr, nextPc) =>
                if d > c.maxdepth then
                  .error (.stackOverflow pc d c.maxdepth)
                else
                  match localCheck c instrs pc d instr nextPc with
                  | .error e => .error e
                  | .ok edges =>
                      match addEdges c instrs edges depths with
                      | .error e => .error e
                      | .ok (depths', newItems) =>
                          wfLoop c instrs fuel (newItems ++ restWork) depths' (pc :: done)

def checkWF (c : Code) : Except WFError WFInfo :=
  match linearScan c with
  | .error e => .error e
  | .ok instrs =>
      if instrs.isEmpty then
        .error .emptyCode
      else
        let initDepth := c.args.stackSlots
        if initDepth > c.maxdepth then
          .error (.stackOverflow 0 initDepth c.maxdepth)
        else
          let initDepths : Nat → Option Nat := fun q => if q == 0 then some initDepth else none
          wfLoop c instrs (c.bytes.size + 1) [(0, initDepth)] initDepths []

end WF

/-- Declarative well-formedness predicate: `info` is a valid linear decode
and a closed stack-depth annotation satisfying every local check. -/
def WellFormed (c : Code) (info : WFInfo) : Prop :=
  WF.linearScan c = .ok info.instrs ∧
  info.depthAt 0 = some c.args.stackSlots ∧
  ∀ pc d, info.depthAt pc = some d →
    d ≤ c.maxdepth ∧
    ∃ instr nextPc, WF.findInstr info.instrs pc = some (instr, nextPc) ∧
      ∃ edges, WF.localCheck c info.instrs pc d instr nextPc = .ok edges ∧
        ∀ e ∈ edges, info.depthAt e.1 = some e.2

end LeanElc
