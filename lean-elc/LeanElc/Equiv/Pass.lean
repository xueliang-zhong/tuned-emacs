import LeanElc.Equiv.ConstFold

namespace LeanElc

/-- Small arithmetic opcodes used by the parameterized constant-folding
rewrite. -/
inductive ArithOp where
  | plus | diff | mult | max | min
deriving Repr, DecidableEq, Inhabited

namespace ArithOp

def byte : ArithOp → Nat
  | .plus => 92
  | .diff => 90
  | .mult => 95
  | .max => 93
  | .min => 94

def name : ArithOp → String
  | .plus => "+"
  | .diff => "-"
  | .mult => "*"
  | .max => "max"
  | .min => "min"

def instr : ArithOp → Instr
  | .plus => .plus
  | .diff => .diff
  | .mult => .mult
  | .max => .max
  | .min => .min

def prim : ArithOp → State → List Val → PrimOutcome
  | .plus => Prim.primPlus
  | .diff => Prim.primDiff
  | .mult => Prim.primMult
  | .max => Prim.primMax
  | .min => Prim.primMin

def fold : ArithOp → Int → Int → Int
  | .plus, a, b => a + b
  | .diff, a, b => a - b
  | .mult, a, b => a * b
  | .max, a, b => if a ≥ b then a else b
  | .min, a, b => if a ≤ b then a else b

end ArithOp

def passBytes (xs : List Nat) : ByteArray :=
  ByteArray.mk (xs.map UInt8.ofNat).toArray

/-- Parameterized short-circuit `and`/`or` code before removing the
redundant `dup` before `ret`. -/
def shortCircuitOrigCode (isOr : Bool) : Code :=
  { args := ArgDesc.ofBits 514
  , bytes := passBytes [1, (if isOr then 134 else 133), 5, 0, 137, 135]
  , consts := #[]
  , maxdepth := 3 }

/-- Parameterized short-circuit code after the peephole rewrite. -/
def shortCircuitOptCode (isOr : Bool) : Code :=
  { args := ArgDesc.ofBits 514
  , bytes := passBytes [1, (if isOr then 134 else 133), 4, 0, 135]
  , consts := #[]
  , maxdepth := 3 }

@[simp] theorem shortCircuitOrig_args (isOr : Bool) :
    (shortCircuitOrigCode isOr).args =
      { mandatory := 2, rest := false, nonrest := 2 } := rfl
@[simp] theorem shortCircuitOpt_args (isOr : Bool) :
    (shortCircuitOptCode isOr).args =
      { mandatory := 2, rest := false, nonrest := 2 } := rfl

@[simp] theorem shortCircuitOrig_dec0 (isOr : Bool) :
    (shortCircuitOrigCode isOr).decodeAt 0 = .ok (.stackRef 1, 1) := by
  cases isOr <;> rfl

@[simp] theorem shortCircuitOrig_dec1 (isOr : Bool) :
    (shortCircuitOrigCode isOr).decodeAt 1 =
      .ok ((if isOr then Instr.gotoIfNotNilElsePop 5
             else Instr.gotoIfNilElsePop 5), 4) := by
  cases isOr <;> rfl

@[simp] theorem shortCircuitOrig_dec4 (isOr : Bool) :
    (shortCircuitOrigCode isOr).decodeAt 4 = .ok (.dup, 5) := by
  cases isOr <;> rfl

@[simp] theorem shortCircuitOrig_dec5 (isOr : Bool) :
    (shortCircuitOrigCode isOr).decodeAt 5 = .ok (.ret, 6) := by
  cases isOr <;> rfl

@[simp] theorem shortCircuitOpt_dec0 (isOr : Bool) :
    (shortCircuitOptCode isOr).decodeAt 0 = .ok (.stackRef 1, 1) := by
  cases isOr <;> rfl

@[simp] theorem shortCircuitOpt_dec1 (isOr : Bool) :
    (shortCircuitOptCode isOr).decodeAt 1 =
      .ok ((if isOr then Instr.gotoIfNotNilElsePop 4
             else Instr.gotoIfNilElsePop 4), 4) := by
  cases isOr <;> rfl

@[simp] theorem shortCircuitOpt_dec4 (isOr : Bool) :
    (shortCircuitOptCode isOr).decodeAt 4 = .ok (.ret, 5) := by
  cases isOr <;> rfl

def branchCond (isOr : Bool) (v : Val) : Bool :=
  if isOr then v.isTruthy else v.isNil

def shortCircuitResult (isOr : Bool) (a b : Val) : Val :=
  if branchCond isOr a then a else b

theorem shortCircuitOrig_step0 (isOr : Bool) (σ : State) (a b : Val) :
    Step.step (loopState (shortCircuitOrigCode isOr) σ 0 #[a, b]) =
      .running (loopState (shortCircuitOrigCode isOr) σ 1 #[a, b, a]) := by
  simp [Step.step, Step.execInstr, Step.setHead, Frame.ref?, Frame.push, loopState]

theorem shortCircuitOrig_step1 (isOr : Bool) (σ : State) (a b : Val) :
    Step.step (loopState (shortCircuitOrigCode isOr) σ 1 #[a, b, a]) =
      if branchCond isOr a then
        .running (loopState (shortCircuitOrigCode isOr) σ 5 #[a, b, a])
      else
        .running (loopState (shortCircuitOrigCode isOr) σ 4 #[a, b]) := by
  cases isOr <;> cases h : a.isNil <;>
    simp [Step.step, Step.execInstr, Step.setHead, Frame.pop?, loopState,
      branchCond, h, Val.isTruthy, Val.isNil]

theorem shortCircuitOrig_step4 (isOr : Bool) (σ : State) (a b : Val) :
    Step.step (loopState (shortCircuitOrigCode isOr) σ 4 #[a, b]) =
      .running (loopState (shortCircuitOrigCode isOr) σ 5 #[a, b, b]) := by
  simp [Step.step, Step.execInstr, Step.setHead, Frame.push, loopState]

theorem shortCircuitOrig_step_ret (isOr : Bool) (σ : State) (a b x : Val) :
    Step.step (loopState (shortCircuitOrigCode isOr) σ 5 #[a, b, x]) =
      .finished (.ret x (finalState σ)) := by
  simp [Step.step, Step.execInstr, Step.setHead, Frame.pop?, Step.popN,
    loopState, finalState]

theorem shortCircuitOpt_step0 (isOr : Bool) (σ : State) (a b : Val) :
    Step.step (loopState (shortCircuitOptCode isOr) σ 0 #[a, b]) =
      .running (loopState (shortCircuitOptCode isOr) σ 1 #[a, b, a]) := by
  simp [Step.step, Step.execInstr, Step.setHead, Frame.ref?, Frame.push, loopState]

theorem shortCircuitOpt_step1 (isOr : Bool) (σ : State) (a b : Val) :
    Step.step (loopState (shortCircuitOptCode isOr) σ 1 #[a, b, a]) =
      if branchCond isOr a then
        .running (loopState (shortCircuitOptCode isOr) σ 4 #[a, b, a])
      else
        .running (loopState (shortCircuitOptCode isOr) σ 4 #[a, b]) := by
  cases isOr <;> cases h : a.isNil <;>
    simp [Step.step, Step.execInstr, Step.setHead, Frame.pop?, loopState,
      branchCond, h, Val.isTruthy, Val.isNil]

theorem shortCircuitOpt_step_ret (isOr : Bool) (σ : State) (a b x : Val) :
    Step.step (loopState (shortCircuitOptCode isOr) σ 4 #[a, b, x]) =
      .finished (.ret x (finalState σ)) := by
  simp [Step.step, Step.execInstr, Step.setHead, Frame.pop?, Step.popN,
    loopState, finalState]

theorem shortCircuitOpt_step_ret_two (isOr : Bool) (σ : State) (a b : Val) :
    Step.step (loopState (shortCircuitOptCode isOr) σ 4 #[a, b]) =
      .finished (.ret b (finalState σ)) := by
  simp [Step.step, Step.execInstr, Step.setHead, Frame.pop?, Step.popN,
    loopState, finalState]

/-- Exact fuel-4 result of the unoptimized short-circuit and/or code. -/
theorem shortCircuitOrig_run_valid (isOr : Bool) (σ : State) (a b : Val)
    (hD : σ.evalDepth + 1 ≤ defaultMaxEvalDepth) :
    run_bc 4 (shortCircuitOrigCode isOr) [a, b] σ =
      .ret (shortCircuitResult isOr a b) (finalState σ) := by
  unfold run_bc
  rw [startsState_eq_valid (shortCircuitOrigCode isOr) (shortCircuitOrig_args isOr)
    σ a b hD]
  simp only
  cases h : branchCond isOr a with
  | true =>
      have hs1 := shortCircuitOrig_step1 isOr σ a b
      simp only [h] at hs1
      rw [show 4 = 3 + 1 by omega,
        run_succ_running _ _ _ (shortCircuitOrig_step0 isOr σ a b)]
      rw [show 3 = 2 + 1 by omega,
        run_succ_running _ _ _ hs1]
      rw [run_succ_finished 1 _ _ (shortCircuitOrig_step_ret isOr σ a b a)]
      simp [shortCircuitResult, h]
  | false =>
      have hs1 := shortCircuitOrig_step1 isOr σ a b
      simp only [h] at hs1
      rw [show 4 = 3 + 1 by omega,
        run_succ_running _ _ _ (shortCircuitOrig_step0 isOr σ a b)]
      rw [show 3 = 2 + 1 by omega,
        run_succ_running _ _ _ hs1]
      rw [show 2 = 1 + 1 by omega,
        run_succ_running _ _ _ (shortCircuitOrig_step4 isOr σ a b)]
      rw [run_succ_finished 0 _ _ (shortCircuitOrig_step_ret isOr σ a b b)]
      simp [shortCircuitResult, h]

/-- Exact fuel-4 result of the peephole-optimized short-circuit code. -/
theorem shortCircuitOpt_run_valid (isOr : Bool) (σ : State) (a b : Val)
    (hD : σ.evalDepth + 1 ≤ defaultMaxEvalDepth) :
    run_bc 4 (shortCircuitOptCode isOr) [a, b] σ =
      .ret (shortCircuitResult isOr a b) (finalState σ) := by
  unfold run_bc
  rw [startsState_eq_valid (shortCircuitOptCode isOr) (shortCircuitOpt_args isOr)
    σ a b hD]
  simp only
  cases h : branchCond isOr a with
  | true =>
      have hs1 := shortCircuitOpt_step1 isOr σ a b
      simp only [h] at hs1
      rw [show 4 = 3 + 1 by omega,
        run_succ_running _ _ _ (shortCircuitOpt_step0 isOr σ a b)]
      rw [show 3 = 2 + 1 by omega,
        run_succ_running _ _ _ hs1]
      rw [run_succ_finished 1 _ _ (shortCircuitOpt_step_ret isOr σ a b a)]
      simp [shortCircuitResult, h]
  | false =>
      have hs1 := shortCircuitOpt_step1 isOr σ a b
      simp only [h] at hs1
      rw [show 4 = 3 + 1 by omega,
        run_succ_running _ _ _ (shortCircuitOpt_step0 isOr σ a b)]
      rw [show 3 = 2 + 1 by omega,
        run_succ_running _ _ _ hs1]
      rw [run_succ_finished 1 _ _ (shortCircuitOpt_step_ret_two isOr σ a b)]
      simp [shortCircuitResult, h]

theorem shortCircuit_accepts_two_iff (n : Nat) :
    ({ mandatory := 2, rest := false, nonrest := 2 } : ArgDesc).accepts n = true ↔ n = 2 := by
  simp [ArgDesc.accepts]
  omega

private theorem shortCircuit_startState_wrong_args_eq (isOr : Bool) (σ : State)
    (args : List Val)
    (hacc : (shortCircuitOrigCode isOr).args.accepts args.length = false) :
    Step.startState σ (shortCircuitOrigCode isOr) args =
      Step.startState σ (shortCircuitOptCode isOr) args := by
  have hacc' : ({ mandatory := 2, rest := false, nonrest := 2 } : ArgDesc).accepts
      args.length = false := by simpa using hacc
  have hacc2' : ({ mandatory := 2, rest := false, nonrest := 2 } : ArgDesc).accepts
      args.length = false := by simpa using hacc
  unfold Step.startState
  simp [shortCircuitOrig_args, shortCircuitOpt_args, hacc', hacc2']

private theorem shortCircuit_startState_depth_eq (isOr : Bool) (σ : State)
    (args : List Val)
    (hacc : (shortCircuitOrigCode isOr).args.accepts args.length = true)
    (hdep : defaultMaxEvalDepth < σ.evalDepth + 1) :
    Step.startState σ (shortCircuitOrigCode isOr) args =
      Step.startState σ (shortCircuitOptCode isOr) args := by
  have hacc' : ({ mandatory := 2, rest := false, nonrest := 2 } : ArgDesc).accepts
      args.length = true := by simpa using hacc
  have hacc2' : ({ mandatory := 2, rest := false, nonrest := 2 } : ArgDesc).accepts
      args.length = true := by simpa using hacc
  unfold Step.startState Step.calleeStack
  simp [shortCircuitOrig_args, shortCircuitOpt_args, hacc', hacc2', hdep]

private theorem pass_run_bc_eq_of_startState_eq {c1 c2 : Code} {args : List Val}
    {σ : State}
    (h : Step.startState σ c1 args = Step.startState σ c2 args) :
    ∀ fuel, run_bc fuel c1 args σ = run_bc fuel c2 args σ := by
  intro fuel
  unfold run_bc
  rw [h]

/-- Parameterized short-circuit peephole equivalence for both `and` and `or`. -/
theorem shortCircuit_refines (isOr : Bool) (A : EnvAssumption) :
    Refines (shortCircuitOrigCode isOr) (shortCircuitOptCode isOr) A := by
  intro σ args hA hwf1 hwf2 r1 r2 h1 h2
  by_cases hacc : (shortCircuitOrigCode isOr).args.accepts args.length = true
  · by_cases hD : σ.evalDepth + 1 ≤ defaultMaxEvalDepth
    · have hlen : args.length = 2 := by
        have hacc' : ({ mandatory := 2, rest := false, nonrest := 2 } : ArgDesc).accepts
            args.length = true := by simpa using hacc
        exact shortCircuit_accepts_two_iff args.length |>.mp hacc'
      cases args with
      | nil => simp at hlen
      | cons a rest =>
          cases rest with
          | nil => simp at hlen
          | cons b rest2 =>
              cases rest2 with
              | nil =>
                  have ho := shortCircuitOrig_run_valid isOr σ a b hD
                  have hp := shortCircuitOpt_run_valid isOr σ a b hD
                  have hr1 : r1 = .ok (shortCircuitResult isOr a b) := by
                    have hm := run_bc_rel_matches_run (shortCircuitOrigCode isOr)
                      [a, b] σ 4
                      (.ret (shortCircuitResult isOr a b) (finalState σ)) r1
                      ho (by simp) h1
                    simpa [Outcome.toLResult] using hm.symm
                  have hr2 : r2 = .ok (shortCircuitResult isOr a b) := by
                    have hm := run_bc_rel_matches_run (shortCircuitOptCode isOr)
                      [a, b] σ 4
                      (.ret (shortCircuitResult isOr a b) (finalState σ)) r2
                      hp (by simp) h2
                    simpa [Outcome.toLResult] using hm.symm
                  rw [hr1, hr2]
                  exact lResultRel_refl _
              | cons c rest3 => simp at hlen
    · have hdep : defaultMaxEvalDepth < σ.evalDepth + 1 := by omega
      have hs := shortCircuit_startState_depth_eq isOr σ args hacc hdep
      have heq := run_bc_rel_eq_of_run_bc_eq
        (shortCircuitOrigCode isOr) (shortCircuitOptCode isOr) args σ
        (pass_run_bc_eq_of_startState_eq hs) h1 h2
      rw [heq]
      exact lResultRel_refl _
  · have hacc_false : (shortCircuitOrigCode isOr).args.accepts args.length = false := by
      cases h : (shortCircuitOrigCode isOr).args.accepts args.length <;> simp_all
    have hs := shortCircuit_startState_wrong_args_eq isOr σ args hacc_false
    have heq := run_bc_rel_eq_of_run_bc_eq
      (shortCircuitOrigCode isOr) (shortCircuitOptCode isOr) args σ
      (pass_run_bc_eq_of_startState_eq hs) h1 h2
    rw [heq]
    exact lResultRel_refl _

theorem shortCircuit_boundedCheck (isOr : Bool) (σ : State) (a b : Val)
    (hD : σ.evalDepth + 1 ≤ defaultMaxEvalDepth) :
    boundedCheck (shortCircuitOrigCode isOr) (shortCircuitOptCode isOr)
      [a, b] σ 4 = true := by
  unfold boundedCheck
  rw [shortCircuitOrig_run_valid isOr σ a b hD,
    shortCircuitOpt_run_valid isOr σ a b hD]
  exact boundedOutcomeEq_self _

/-- Parameterized constant-folding code before folding: evaluate `a op b`. -/
def foldArithOrigCode (op : ArithOp) (a b : Int) : Code :=
  { args := ArgDesc.ofBits 0
  , bytes := passBytes [192, 193, op.byte, 135]
  , consts := #[.int a, .int b]
  , maxdepth := 2 }

/-- Parameterized constant-folding code after folding. -/
def foldArithOptCode (op : ArithOp) (a b : Int) : Code :=
  { args := ArgDesc.ofBits 0
  , bytes := passBytes [192, 135]
  , consts := #[.int (op.fold a b)]
  , maxdepth := 1 }

@[simp] theorem foldArithOrig_args (op : ArithOp) (a b : Int) :
    (foldArithOrigCode op a b).args =
      { mandatory := 0, rest := false, nonrest := 0 } := rfl
@[simp] theorem foldArithOpt_args (op : ArithOp) (a b : Int) :
    (foldArithOptCode op a b).args =
      { mandatory := 0, rest := false, nonrest := 0 } := rfl

@[simp] theorem foldArithOrig_dec0 (op : ArithOp) (a b : Int) :
    (foldArithOrigCode op a b).decodeAt 0 = .ok (.constant 0, 1) := by
  unfold Code.decodeAt foldArithOrigCode passBytes
  cases op <;> simp [ArithOp.byte, ByteArray.size]

@[simp] theorem foldArithOrig_dec1 (op : ArithOp) (a b : Int) :
    (foldArithOrigCode op a b).decodeAt 1 = .ok (.constant 1, 2) := by
  unfold Code.decodeAt foldArithOrigCode passBytes
  cases op <;> simp [ArithOp.byte, ByteArray.size]

@[simp] theorem foldArithOrig_dec2 (op : ArithOp) (a b : Int) :
    (foldArithOrigCode op a b).decodeAt 2 = .ok (op.instr, 3) := by
  unfold Code.decodeAt foldArithOrigCode passBytes
  cases op <;> simp [ArithOp.byte, ArithOp.instr, ByteArray.size]

@[simp] theorem foldArithOrig_dec3 (op : ArithOp) (a b : Int) :
    (foldArithOrigCode op a b).decodeAt 3 = .ok (.ret, 4) := by
  unfold Code.decodeAt foldArithOrigCode passBytes
  cases op <;> simp [ArithOp.byte, ByteArray.size]

@[simp] theorem foldArithOpt_dec0 (op : ArithOp) (a b : Int) :
    (foldArithOptCode op a b).decodeAt 0 = .ok (.constant 0, 1) := by
  unfold Code.decodeAt foldArithOptCode passBytes
  simp [ByteArray.size]

@[simp] theorem foldArithOpt_dec1 (op : ArithOp) (a b : Int) :
    (foldArithOptCode op a b).decodeAt 1 = .ok (.ret, 2) := by
  unfold Code.decodeAt foldArithOptCode passBytes
  simp [ByteArray.size]

@[simp] theorem foldArithOrig_consts_size (op : ArithOp) (a b : Int) :
    (foldArithOrigCode op a b).consts.size = 2 := rfl
@[simp] theorem foldArithOpt_consts_size (op : ArithOp) (a b : Int) :
    (foldArithOptCode op a b).consts.size = 1 := rfl
@[simp] theorem foldArithOrig_const0 (op : ArithOp) (a b : Int) :
    (foldArithOrigCode op a b).consts[0]! = .int a := rfl
@[simp] theorem foldArithOrig_const1 (op : ArithOp) (a b : Int) :
    (foldArithOrigCode op a b).consts[1]! = .int b := rfl
@[simp] theorem foldArithOpt_const0 (op : ArithOp) (a b : Int) :
    (foldArithOptCode op a b).consts[0]! = .int (op.fold a b) := rfl

theorem arith_exec (op : ArithOp) (σ : State) (pc : Nat) (f : Frame) :
    Step.execInstr σ pc f op.instr = Step.execPrim2 σ f op.prim := by
  cases op <;> rfl

theorem arith_prim_eval (op : ArithOp) (σ : State) (a b : Int) :
    op.prim σ [.int a, .int b] = Prim.value (.int (op.fold a b)) σ := by
  cases op <;>
    simp [ArithOp.prim, ArithOp.fold, Prim.value,
      Prim.primPlus, Prim.primPlus.go, Prim.primDiff, Prim.primDiff.go,
      Prim.primMult, Prim.primMult.go, Prim.primMax, Prim.primMin]

theorem foldArithOrig_step0 (op : ArithOp) (a b : Int) (σ : State) :
    Step.step (loopState (foldArithOrigCode op a b) σ 0 #[]) =
      .running (loopState (foldArithOrigCode op a b) σ 1 #[.int a]) := by
  simp [Step.step, Step.execInstr, Step.setHead, Frame.push, loopState]

theorem foldArithOrig_step1 (op : ArithOp) (a b : Int) (σ : State) :
    Step.step (loopState (foldArithOrigCode op a b) σ 1 #[.int a]) =
      .running (loopState (foldArithOrigCode op a b) σ 2 #[.int a, .int b]) := by
  simp [Step.step, Step.execInstr, Step.setHead, Frame.push, loopState]

theorem foldArithOrig_step2 (op : ArithOp) (a b : Int) (σ : State) :
    Step.step (loopState (foldArithOrigCode op a b) σ 2 #[.int a, .int b]) =
      .running (loopState (foldArithOrigCode op a b) σ 3 #[.int (op.fold a b)]) := by
  simp [Step.step, arith_exec, Step.execPrim2, Step.popN,
    Frame.pop?, Step.setHead, Step.applyPrimOutcome, Frame.push, loopState,
    arith_prim_eval, Prim.value]

theorem foldArithOrig_step3 (op : ArithOp) (a b : Int) (σ : State) :
    Step.step (loopState (foldArithOrigCode op a b) σ 3 #[.int (op.fold a b)]) =
      .finished (.ret (.int (op.fold a b)) (finalState σ)) := by
  simp [Step.step, Step.execInstr, Step.setHead, Frame.pop?, Step.popN,
    loopState, finalState]

theorem foldArithOpt_step0 (op : ArithOp) (a b : Int) (σ : State) :
    Step.step (loopState (foldArithOptCode op a b) σ 0 #[]) =
      .running (loopState (foldArithOptCode op a b) σ 1 #[.int (op.fold a b)]) := by
  simp [Step.step, Step.execInstr, Step.setHead, Frame.push, loopState]

theorem foldArithOpt_step1 (op : ArithOp) (a b : Int) (σ : State) :
    Step.step (loopState (foldArithOptCode op a b) σ 1 #[.int (op.fold a b)]) =
      .finished (.ret (.int (op.fold a b)) (finalState σ)) := by
  simp [Step.step, Step.execInstr, Step.setHead, Frame.pop?, Step.popN,
    loopState, finalState]

theorem foldArithOrig_run_valid (op : ArithOp) (a b : Int) (σ : State)
    (hD : σ.evalDepth + 1 ≤ defaultMaxEvalDepth) :
    run_bc 4 (foldArithOrigCode op a b) [] σ =
      .ret (.int (op.fold a b)) (finalState σ) := by
  unfold run_bc
  rw [startState_empty_eq (foldArithOrigCode op a b) (foldArithOrig_args op a b) σ hD]
  simp only
  rw [show 4 = 3 + 1 by omega,
    run_succ_running _ _ _ (foldArithOrig_step0 op a b σ)]
  rw [show 3 = 2 + 1 by omega,
    run_succ_running _ _ _ (foldArithOrig_step1 op a b σ)]
  rw [show 2 = 1 + 1 by omega,
    run_succ_running _ _ _ (foldArithOrig_step2 op a b σ)]
  rw [run_succ_finished 0 _ _ (foldArithOrig_step3 op a b σ)]

theorem foldArithOpt_run_valid (op : ArithOp) (a b : Int) (σ : State)
    (hD : σ.evalDepth + 1 ≤ defaultMaxEvalDepth) :
    run_bc 4 (foldArithOptCode op a b) [] σ =
      .ret (.int (op.fold a b)) (finalState σ) := by
  unfold run_bc
  rw [startState_empty_eq (foldArithOptCode op a b) (foldArithOpt_args op a b) σ hD]
  simp only
  rw [show 4 = 3 + 1 by omega,
    run_succ_running _ _ _ (foldArithOpt_step0 op a b σ)]
  rw [run_succ_finished 2 _ _ (foldArithOpt_step1 op a b σ)]

theorem foldArith_accepts_zero_iff (n : Nat) :
    ({ mandatory := 0, rest := false, nonrest := 0 } : ArgDesc).accepts n = true ↔ n = 0 := by
  simp [ArgDesc.accepts]

private theorem foldArith_startState_wrong_args_eq (op : ArithOp) (a b : Int)
    (σ : State) (args : List Val)
    (hacc : (foldArithOrigCode op a b).args.accepts args.length = false) :
    Step.startState σ (foldArithOrigCode op a b) args =
      Step.startState σ (foldArithOptCode op a b) args := by
  have hacc' : ({ mandatory := 0, rest := false, nonrest := 0 } : ArgDesc).accepts
      args.length = false := by simpa using hacc
  have hacc2' : ({ mandatory := 0, rest := false, nonrest := 0 } : ArgDesc).accepts
      args.length = false := by simpa using hacc
  unfold Step.startState
  simp [foldArithOrig_args, foldArithOpt_args, hacc', hacc2']

private theorem foldArith_startState_depth_eq (op : ArithOp) (a b : Int)
    (σ : State) (args : List Val)
    (hacc : (foldArithOrigCode op a b).args.accepts args.length = true)
    (hdep : defaultMaxEvalDepth < σ.evalDepth + 1) :
    Step.startState σ (foldArithOrigCode op a b) args =
      Step.startState σ (foldArithOptCode op a b) args := by
  have hacc' : ({ mandatory := 0, rest := false, nonrest := 0 } : ArgDesc).accepts
      args.length = true := by simpa using hacc
  have hacc2' : ({ mandatory := 0, rest := false, nonrest := 0 } : ArgDesc).accepts
      args.length = true := by simpa using hacc
  unfold Step.startState Step.calleeStack
  simp [foldArithOrig_args, foldArithOpt_args, hacc', hacc2', hdep]

/-- Parameterized arithmetic constant folding: all five total integer binary
operations on literal constants preserve eventual bytecode outcomes. -/
theorem foldArith_refines (op : ArithOp) (a b : Int) (A : EnvAssumption) :
    Refines (foldArithOrigCode op a b) (foldArithOptCode op a b) A := by
  intro σ args hA hwf1 hwf2 r1 r2 h1 h2
  by_cases hacc : (foldArithOrigCode op a b).args.accepts args.length = true
  · by_cases hD : σ.evalDepth + 1 ≤ defaultMaxEvalDepth
    · have hlen : args.length = 0 := by
        have hacc' : ({ mandatory := 0, rest := false, nonrest := 0 } : ArgDesc).accepts
            args.length = true := by simpa using hacc
        exact foldArith_accepts_zero_iff args.length |>.mp hacc'
      cases args with
      | nil =>
          have ho := foldArithOrig_run_valid op a b σ hD
          have hp := foldArithOpt_run_valid op a b σ hD
          have hr1 : r1 = .ok (.int (op.fold a b)) := by
            have hm := run_bc_rel_matches_run (foldArithOrigCode op a b)
              [] σ 4 (.ret (.int (op.fold a b)) (finalState σ)) r1
              ho (by simp) h1
            simpa [Outcome.toLResult] using hm.symm
          have hr2 : r2 = .ok (.int (op.fold a b)) := by
            have hm := run_bc_rel_matches_run (foldArithOptCode op a b)
              [] σ 4 (.ret (.int (op.fold a b)) (finalState σ)) r2
              hp (by simp) h2
            simpa [Outcome.toLResult] using hm.symm
          rw [hr1, hr2]
          exact lResultRel_refl _
      | cons x rest => simp at hlen
    · have hdep : defaultMaxEvalDepth < σ.evalDepth + 1 := by omega
      have hs := foldArith_startState_depth_eq op a b σ args hacc hdep
      have heq := run_bc_rel_eq_of_run_bc_eq
        (foldArithOrigCode op a b) (foldArithOptCode op a b) args σ
        (pass_run_bc_eq_of_startState_eq hs) h1 h2
      rw [heq]
      exact lResultRel_refl _
  · have hacc_false : (foldArithOrigCode op a b).args.accepts args.length = false := by
      cases h : (foldArithOrigCode op a b).args.accepts args.length <;> simp_all
    have hs := foldArith_startState_wrong_args_eq op a b σ args hacc_false
    have heq := run_bc_rel_eq_of_run_bc_eq
      (foldArithOrigCode op a b) (foldArithOptCode op a b) args σ
      (pass_run_bc_eq_of_startState_eq hs) h1 h2
    rw [heq]
    exact lResultRel_refl _

theorem foldArith_boundedCheck (op : ArithOp) (a b : Int) (σ : State)
    (hD : σ.evalDepth + 1 ≤ defaultMaxEvalDepth) :
    boundedCheck (foldArithOrigCode op a b) (foldArithOptCode op a b) [] σ 4 = true := by
  unfold boundedCheck
  rw [foldArithOrig_run_valid op a b σ hD,
    foldArithOpt_run_valid op a b σ hD]
  exact boundedOutcomeEq_self _

/-- A parameterized rewrite-pass rule family covering both short-circuit
and/or and integer constant folding. -/
inductive RewriteRule where
  | shortCircuit (isOr : Bool)
  | constFold (op : ArithOp) (a b : Int)
deriving Repr, DecidableEq

namespace RewriteRule

def orig : RewriteRule → Code
  | .shortCircuit isOr => shortCircuitOrigCode isOr
  | .constFold op a b => foldArithOrigCode op a b

def opt : RewriteRule → Code
  | .shortCircuit isOr => shortCircuitOptCode isOr
  | .constFold op a b => foldArithOptCode op a b

def name : RewriteRule → String
  | .shortCircuit false => "short-circuit-and"
  | .shortCircuit true => "short-circuit-or"
  | .constFold op a b => s!"const-fold-{op.name}-{a}-{b}"

/-- Executable bounded TV check for one rule instance. -/
def boundedCheck (r : RewriteRule) : Bool :=
  match r with
  | .shortCircuit isOr =>
      boundedCheckMany (shortCircuitOrigCode isOr) (shortCircuitOptCode isOr)
        [ [.sym 0, .int 1], [.int 1, .int 2], [.int 3, .sym 1]
        , [.float 1, .sym 5], [.sym 1, .sym 0] ] ({ } : State) 4
  | .constFold op a b =>
      boundedCheckMany (foldArithOrigCode op a b) (foldArithOptCode op a b)
        [[]] ({} : State) 4

def allExamples : List RewriteRule :=
  [ .shortCircuit false, .shortCircuit true
  , .constFold .plus 2 3, .constFold .diff 10 4, .constFold .mult (-3) 4
  , .constFold .max (-2) 5, .constFold .min (-2) 5 ]

theorem refines (r : RewriteRule) (A : EnvAssumption) :
    Refines r.orig r.opt A := by
  cases r with
  | shortCircuit isOr => exact shortCircuit_refines isOr A
  | constFold op a b => exact foldArith_refines op a b A

end RewriteRule

end LeanElc
