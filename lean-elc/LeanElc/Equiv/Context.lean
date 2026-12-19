import LeanElc.Equiv.Pass

namespace LeanElc

/-- Project a primitive outcome to the state-free lifted result relation. -/
def PrimOutcome.lResult : PrimOutcome → LResult Val
  | .value v _ => .ok v
  | .signal sym data _ => .signal sym data
  | .throw tag v _ => .throw tag v
  | .stuck why => .stuck why

/-- Original primitive sequence for the algebraic peephole rule:
`add1; negate`. -/
def add1NegateSeq (σ : State) (x : Val) : PrimOutcome :=
  match Prim.primAdd1 σ [x] with
  | .value v σ' => Prim.primNegate σ' [v]
  | o => o

/-- Rewritten primitive sequence:
`negate; sub1`. -/
def negateSub1Seq (σ : State) (x : Val) : PrimOutcome :=
  match Prim.primNegate σ [x] with
  | .value v σ' => Prim.primSub1 σ' [v]
  | o => o

/-- The same-length algebraic peephole rule is sound on every input value:
`add1; negate` and `negate; sub1` refine identically. -/
theorem add1Negate_rule_step_rel (σ : State) (x : Val) :
    LResultRel (add1NegateSeq σ x).lResult (negateSub1Seq σ x).lResult := by
  cases x with
  | int n =>
      simp [add1NegateSeq, negateSub1Seq, PrimOutcome.lResult, LResultRel,
        Prim.primAdd1, Prim.primNegate, Prim.primSub1, Prim.value]
      omega
  | float bits =>
      simp [add1NegateSeq, negateSub1Seq, PrimOutcome.lResult, LResultRel,
        Prim.primAdd1, Prim.primNegate]
  | sym id =>
      simp [add1NegateSeq, negateSub1Seq, PrimOutcome.lResult, LResultRel,
        Prim.primAdd1, Prim.primNegate, Prim.wrongType, Prim.makeSignal]
  | ref p =>
      simp [add1NegateSeq, negateSub1Seq, PrimOutcome.lResult, LResultRel,
        Prim.primAdd1, Prim.primNegate, Prim.wrongType, Prim.makeSignal]

/-- Direct branch targets of one decoded instruction. -/
def branchTargetsOf : Instr → List Nat
  | .goto t | .gotoIfNil t | .gotoIfNotNil t
  | .gotoIfNilElsePop t | .gotoIfNotNilElsePop t
  | .pushcatch t | .pushconditioncase t => [t]
  | _ => []

/-- Rewrite every non-overlapping `add1; negate` instruction pair to the
same-length `negate; sub1` pair.  The second instruction must not be a branch
target, so every entry point executes a complete rule instance. -/
def rewriteAdd1NegateTriples (targets : List Nat) (data : Array UInt8) :
    List (Nat × Instr × Nat) → Array UInt8 × Bool
  | [] => (data, false)
  | (pc, .add1, nextPc) :: (pc2, .negate, nextPc2) :: rest =>
      if pc2 == nextPc && pc2 == pc + 1 && nextPc2 == pc2 + 1 &&
          !targets.contains pc2 then
        let data' := (data.set! pc (UInt8.ofNat 91)).set! pc2 (UInt8.ofNat 83)
        let (dataFinal, _) := rewriteAdd1NegateTriples targets data' rest
        (dataFinal, true)
      else
        let (dataFinal, changed) :=
          rewriteAdd1NegateTriples targets data ((pc2, .negate, nextPc2) :: rest)
        (dataFinal, changed)
  | _ :: rest =>
      let (dataFinal, changed) := rewriteAdd1NegateTriples targets data rest
      (dataFinal, changed)

/-- Reusable bytecode pass entry point.  Returns the rewritten code together
with a flag indicating whether at least one rule instance was rewritten. -/
def applyAdd1NegatePass (c : Code) : Code × Bool :=
  match WF.linearScan c with
  | .error _ => (c, false)
  | .ok triples =>
      let targets := triples.flatMap (fun t => branchTargetsOf t.2.1)
      let (data, changed) := rewriteAdd1NegateTriples targets c.bytes.data triples
      ({ c with bytes := ByteArray.mk data }, changed)

/-- Bounded contextual TV check for the pass on an arbitrary code object.
If no rule instance occurs, the check returns `true`; if at least one is
rewritten, the original and rewritten code are compared on all supplied
inputs. -/
def contextCheck (c : Code) (inputs : List (List Val)) (σ : State)
    (fuel : Nat) : Bool :=
  let (c', changed) := applyAdd1NegatePass c
  if changed then boundedCheckMany c c' inputs σ fuel else true

/-- A concrete compiled contextual example from
`(defun rw-neg-add1-ctx (a b) (+ (* b 2) (- (+ a 1))))`. -/
def rwContextOrigCode : Code :=
  { args := ArgDesc.ofBits 514
  , bytes := ByteArray.mk ([137, 192, 95, 2, 84, 91, 92, 135].map UInt8.ofNat).toArray
  , consts := #[.int 2]
  , maxdepth := 4 }

/-- Representative inputs for the contextual rewrite fixture. -/
def rwContextInputs : List (List Val) :=
  [ [Val.int 1, Val.int 2]
  , [Val.int (-3), Val.int 5]
  , [Val.sym 0, Val.int 2]
  , [Val.float 1, Val.int (-4)]
  ]

end LeanElc
