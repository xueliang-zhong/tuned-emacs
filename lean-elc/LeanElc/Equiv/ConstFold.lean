import LeanElc.Equiv.Rewrite

namespace LeanElc

/-- Argument descriptor for the zero-argument constant-folding example. -/
abbrev constFoldArgs : ArgDesc := ArgDesc.ofBits 0

/-- Before constant folding: `(+ 2 3)` is evaluated by three instructions. -/
def constFoldOrigCode : Code :=
  { args := constFoldArgs
  , bytes := ByteArray.mk ([192, 193, 92, 135].map UInt8.ofNat).toArray
  , consts := #[.int 2, .int 3]
  , maxdepth := 2 }

/-- After constant folding: the constant expression is replaced by its value
and the addition/ret sequence is shortened. -/
def constFoldOptCode : Code :=
  { args := constFoldArgs
  , bytes := ByteArray.mk ([192, 135].map UInt8.ofNat).toArray
  , consts := #[.int 5]
  , maxdepth := 1 }

@[simp] theorem constFoldOrig_args :
    constFoldOrigCode.args = { mandatory := 0, rest := false, nonrest := 0 } := rfl
@[simp] theorem constFoldOpt_args :
    constFoldOptCode.args = { mandatory := 0, rest := false, nonrest := 0 } := rfl

@[simp] theorem constFoldOrig_dec0 :
    constFoldOrigCode.decodeAt 0 = .ok (.constant 0, 1) := rfl
@[simp] theorem constFoldOrig_dec1 :
    constFoldOrigCode.decodeAt 1 = .ok (.constant 1, 2) := rfl
@[simp] theorem constFoldOrig_dec2 :
    constFoldOrigCode.decodeAt 2 = .ok (.plus, 3) := rfl
@[simp] theorem constFoldOrig_dec3 :
    constFoldOrigCode.decodeAt 3 = .ok (.ret, 4) := rfl

@[simp] theorem constFoldOpt_dec0 :
    constFoldOptCode.decodeAt 0 = .ok (.constant 0, 1) := rfl
@[simp] theorem constFoldOpt_dec1 :
    constFoldOptCode.decodeAt 1 = .ok (.ret, 2) := rfl

@[simp] theorem constFoldOrig_consts_size : constFoldOrigCode.consts.size = 2 := rfl
@[simp] theorem constFoldOpt_consts_size : constFoldOptCode.consts.size = 1 := rfl
@[simp] theorem constFoldOrig_const0 : constFoldOrigCode.consts[0]! = .int 2 := rfl
@[simp] theorem constFoldOrig_const1 : constFoldOrigCode.consts[1]! = .int 3 := rfl
@[simp] theorem constFoldOpt_const0 : constFoldOptCode.consts[0]! = .int 5 := rfl

theorem startState_empty_eq (c : Code)
    (hargs : c.args = { mandatory := 0, rest := false, nonrest := 0 })
    (σ : State) (hD : σ.evalDepth + 1 ≤ defaultMaxEvalDepth) :
    Step.startState σ c [] = .ok (loopState c σ 0 #[]) := by
  have hacc : ({ mandatory := 0, rest := false, nonrest := 0 } : ArgDesc).accepts
      (0 : Nat) = true := rfl
  unfold Step.startState Step.calleeStack
  simp only [hargs, hacc, Bool.not_true, Bool.false_eq_true, ite_false,
    List.length_nil, List.range_zero, List.map_nil, Array.toArray_toList,
    show ¬ (σ.evalDepth + 1 > defaultMaxEvalDepth) from by omega, loopState]

theorem constFoldOrig_step0 (σ : State) :
    Step.step (loopState constFoldOrigCode σ 0 #[]) =
      .running (loopState constFoldOrigCode σ 1 #[.int 2]) := by
  simp [Step.step, Step.execInstr, Step.setHead, Frame.push, loopState]

theorem constFoldOrig_step1 (σ : State) :
    Step.step (loopState constFoldOrigCode σ 1 #[.int 2]) =
      .running (loopState constFoldOrigCode σ 2 #[.int 2, .int 3]) := by
  simp [Step.step, Step.execInstr, Step.setHead, Frame.push, loopState]

theorem constFoldOrig_step2 (σ : State) :
    Step.step (loopState constFoldOrigCode σ 2 #[.int 2, .int 3]) =
      .running (loopState constFoldOrigCode σ 3 #[.int 5]) := by
  simp [Step.step, Step.execInstr, Step.execPrim2, Step.popN, Frame.pop?,
    Step.setHead, Step.applyPrimOutcome, Frame.push, loopState,
    Prim.primPlus, Prim.primPlus.go, Prim.value]

theorem constFoldOrig_step3 (σ : State) :
    Step.step (loopState constFoldOrigCode σ 3 #[.int 5]) =
      .finished (.ret (.int 5) (finalState σ)) := by
  simp [Step.step, Step.execInstr, Step.setHead, Frame.pop?, Step.popN,
    loopState, finalState]

theorem constFoldOpt_step0 (σ : State) :
    Step.step (loopState constFoldOptCode σ 0 #[]) =
      .running (loopState constFoldOptCode σ 1 #[.int 5]) := by
  simp [Step.step, Step.execInstr, Step.setHead, Frame.push, loopState]

theorem constFoldOpt_step1 (σ : State) :
    Step.step (loopState constFoldOptCode σ 1 #[.int 5]) =
      .finished (.ret (.int 5) (finalState σ)) := by
  simp [Step.step, Step.execInstr, Step.setHead, Frame.pop?, Step.popN,
    loopState, finalState]

/-- Exact fuel-4 result of the unfolded constant-expression bytecode. -/
theorem constFoldOrig_run_valid (σ : State)
    (hD : σ.evalDepth + 1 ≤ defaultMaxEvalDepth) :
    run_bc 4 constFoldOrigCode [] σ = .ret (.int 5) (finalState σ) := by
  unfold run_bc
  rw [startState_empty_eq constFoldOrigCode constFoldOrig_args σ hD]
  simp only
  rw [show 4 = 3 + 1 by omega,
    run_succ_running _ _ _ (constFoldOrig_step0 σ)]
  rw [show 3 = 2 + 1 by omega,
    run_succ_running _ _ _ (constFoldOrig_step1 σ)]
  rw [show 2 = 1 + 1 by omega,
    run_succ_running _ _ _ (constFoldOrig_step2 σ)]
  rw [run_succ_finished 0 _ _ (constFoldOrig_step3 σ)]

/-- Exact fuel-4 result of the constant-folded bytecode. -/
theorem constFoldOpt_run_valid (σ : State)
    (hD : σ.evalDepth + 1 ≤ defaultMaxEvalDepth) :
    run_bc 4 constFoldOptCode [] σ = .ret (.int 5) (finalState σ) := by
  unfold run_bc
  rw [startState_empty_eq constFoldOptCode constFoldOpt_args σ hD]
  simp only
  rw [show 4 = 3 + 1 by omega,
    run_succ_running _ _ _ (constFoldOpt_step0 σ)]
  rw [run_succ_finished 2 _ _ (constFoldOpt_step1 σ)]

theorem accepts_zero_iff (n : Nat) :
    ({ mandatory := 0, rest := false, nonrest := 0 } : ArgDesc).accepts n = true ↔ n = 0 := by
  simp [ArgDesc.accepts]

private theorem startState_wrong_args_eq (σ : State) (args : List Val)
    (hacc : constFoldOrigCode.args.accepts args.length = false) :
    Step.startState σ constFoldOrigCode args =
      Step.startState σ constFoldOptCode args := by
  have hacc' : ({ mandatory := 0, rest := false, nonrest := 0 } : ArgDesc).accepts
      args.length = false := by simpa using hacc
  have hacc2' : ({ mandatory := 0, rest := false, nonrest := 0 } : ArgDesc).accepts
      args.length = false := by simpa using hacc
  unfold Step.startState
  simp [constFoldOrig_args, constFoldOpt_args, hacc', hacc2']

private theorem startState_depth_eq (σ : State) (args : List Val)
    (hacc : constFoldOrigCode.args.accepts args.length = true)
    (hdep : defaultMaxEvalDepth < σ.evalDepth + 1) :
    Step.startState σ constFoldOrigCode args =
      Step.startState σ constFoldOptCode args := by
  have hacc' : ({ mandatory := 0, rest := false, nonrest := 0 } : ArgDesc).accepts
      args.length = true := by simpa using hacc
  have hacc2' : ({ mandatory := 0, rest := false, nonrest := 0 } : ArgDesc).accepts
      args.length = true := by simpa using hacc
  unfold Step.startState Step.calleeStack
  simp [constFoldOrig_args, constFoldOpt_args, hacc', hacc2', hdep]

private theorem run_bc_eq_of_startState_eq {c1 c2 : Code} {args : List Val} {σ : State}
    (h : Step.startState σ c1 args = Step.startState σ c2 args) :
    ∀ fuel, run_bc fuel c1 args σ = run_bc fuel c2 args σ := by
  intro fuel
  unfold run_bc
  rw [h]

/-- Arithmetic constant folding on the real zero-argument bytecode pair:
`(+ 2 3)` is folded to the constant `5`, preserving all eventual outcomes
under every environment assumption. -/
theorem constFold_peephole_refines (A : EnvAssumption) :
    Refines constFoldOrigCode constFoldOptCode A := by
  intro σ args hA hwf1 hwf2 r1 r2 h1 h2
  by_cases hacc : constFoldOrigCode.args.accepts args.length = true
  · by_cases hD : σ.evalDepth + 1 ≤ defaultMaxEvalDepth
    · have hlen : args.length = 0 := by
        have hacc' : ({ mandatory := 0, rest := false, nonrest := 0 } : ArgDesc).accepts
            args.length = true := by simpa using hacc
        exact accepts_zero_iff args.length |>.mp hacc'
      cases args with
      | nil =>
          have ho := constFoldOrig_run_valid σ hD
          have hp := constFoldOpt_run_valid σ hD
          have hr1 : r1 = .ok (.int 5) := by
            have hm := run_bc_rel_matches_run constFoldOrigCode [] σ
              4 (.ret (.int 5) (finalState σ)) r1 ho (by simp) h1
            simpa [Outcome.toLResult] using hm.symm
          have hr2 : r2 = .ok (.int 5) := by
            have hm := run_bc_rel_matches_run constFoldOptCode [] σ
              4 (.ret (.int 5) (finalState σ)) r2 hp (by simp) h2
            simpa [Outcome.toLResult] using hm.symm
          rw [hr1, hr2]
          exact lResultRel_refl _
      | cons a rest => simp at hlen
    · have hdep : defaultMaxEvalDepth < σ.evalDepth + 1 := by omega
      have hs := startState_depth_eq σ args hacc hdep
      have heq := run_bc_rel_eq_of_run_bc_eq constFoldOrigCode constFoldOptCode
        args σ (run_bc_eq_of_startState_eq hs) h1 h2
      rw [heq]
      exact lResultRel_refl _
  · have hacc_false : constFoldOrigCode.args.accepts args.length = false := by
      cases h : constFoldOrigCode.args.accepts args.length <;> simp_all
    have hs := startState_wrong_args_eq σ args hacc_false
    have heq := run_bc_rel_eq_of_run_bc_eq constFoldOrigCode constFoldOptCode
      args σ (run_bc_eq_of_startState_eq hs) h1 h2
    rw [heq]
    exact lResultRel_refl _

/-- Bounded checker agreement for the constant-folded zero-argument code. -/
theorem constFold_boundedCheck (σ : State)
    (hD : σ.evalDepth + 1 ≤ defaultMaxEvalDepth) :
    boundedCheck constFoldOrigCode constFoldOptCode [] σ 4 = true := by
  unfold boundedCheck
  rw [constFoldOrig_run_valid σ hD, constFoldOpt_run_valid σ hD]
  exact boundedOutcomeEq_self _

end LeanElc
