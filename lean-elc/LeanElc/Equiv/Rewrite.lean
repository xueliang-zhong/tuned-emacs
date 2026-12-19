import LeanElc.Equiv.Refines
import LeanElc.Equiv.Bounded

namespace LeanElc

/-- The two-argument descriptor for the compiled `and` function. -/
abbrev andArgs : ArgDesc := ArgDesc.ofBits 514

/-- Compiled bytecode of `(defun rw-and (a b) (and a b))` before the
`dup; ret` peephole rewrite. -/
def andOrigCode : Code :=
  { args := andArgs
  , bytes := ByteArray.mk ([1, 133, 5, 0, 137, 135].map UInt8.ofNat).toArray
  , consts := #[]
  , maxdepth := 3 }

/-- Result of the peephole pass that removes the `dup` immediately before
`ret` and retargets the branch to the shortened return instruction. -/
def andOptCode : Code :=
  { args := andArgs
  , bytes := ByteArray.mk ([1, 133, 4, 0, 135].map UInt8.ofNat).toArray
  , consts := #[]
  , maxdepth := 3 }

@[simp] theorem and_args_eq :
    andOrigCode.args = { mandatory := 2, rest := false, nonrest := 2 } := rfl
@[simp] theorem and_opt_args_eq :
    andOptCode.args = { mandatory := 2, rest := false, nonrest := 2 } := rfl

@[simp] theorem andOrig_dec0 : andOrigCode.decodeAt 0 = .ok (.stackRef 1, 1) := rfl
@[simp] theorem andOrig_dec1 : andOrigCode.decodeAt 1 = .ok (.gotoIfNilElsePop 5, 4) := rfl
@[simp] theorem andOrig_dec4 : andOrigCode.decodeAt 4 = .ok (.dup, 5) := rfl
@[simp] theorem andOrig_dec5 : andOrigCode.decodeAt 5 = .ok (.ret, 6) := rfl

@[simp] theorem andOpt_dec0 : andOptCode.decodeAt 0 = .ok (.stackRef 1, 1) := rfl
@[simp] theorem andOpt_dec1 : andOptCode.decodeAt 1 = .ok (.gotoIfNilElsePop 4, 4) := rfl
@[simp] theorem andOpt_dec4 : andOptCode.decodeAt 4 = .ok (.ret, 5) := rfl

/-- Final state after a successful return to the top-level caller. -/
def finalState (σ : State) : State :=
  { heap := σ.heap, syms := σ.syms, frames := [],
    specpdl := σ.specpdl, evalDepth := σ.evalDepth, mode := .run,
    nextFrameId := σ.nextFrameId + 1 }

/-- One active frame with an arbitrary code object and stack. -/
def loopState (c : Code) (σ : State) (pc : Nat) (st : Array Val) : State :=
  { heap := σ.heap, syms := σ.syms,
    frames := [{ code := c, pc := pc, stack := st,
                 frameId := σ.nextFrameId, specBase := σ.specpdl.length }],
    specpdl := σ.specpdl, evalDepth := σ.evalDepth + 1,
    mode := .run, nextFrameId := σ.nextFrameId + 1 }

theorem startsState_eq_valid (c : Code)
    (hargs : c.args = { mandatory := 2, rest := false, nonrest := 2 })
    (σ : State) (a b : Val)
    (hD : σ.evalDepth + 1 ≤ defaultMaxEvalDepth) :
    Step.startState σ c [a, b] = .ok (loopState c σ 0 #[a, b]) := by
  have hacc' : ({ mandatory := 2, rest := false, nonrest := 2 } : ArgDesc).accepts
      (0 + 1 + 1) = true := rfl
  unfold Step.startState Step.calleeStack
  simp only [hargs, hacc', Bool.not_true, Bool.false_eq_true, ite_false,
    List.length_cons, List.length_nil, Nat.add_sub_cancel,
    List.range_succ, List.range_zero, List.map_cons, List.map_nil,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
    List.drop_succ_cons, List.drop_zero, List.nil_append, List.cons_append,
    show ¬ (σ.evalDepth + 1 > defaultMaxEvalDepth) from by omega, loopState]

theorem run_succ_running (fuel : Nat) (σ σ' : State)
    (h : Step.step σ = .running σ') : run (fuel + 1) σ = run fuel σ' := by
  show (match Step.step σ with | .finished o => o | .running σ'' => run fuel σ'') = run fuel σ'
  rw [h]

theorem run_succ_finished (fuel : Nat) (σ : State) (o : Outcome)
    (h : Step.step σ = .finished o) : run (fuel + 1) σ = o := by
  show (match Step.step σ with | .finished o' => o' | .running σ'' => run fuel σ'') = o
  rw [h]

theorem andOrig_step0 (σ : State) (a b : Val) :
    Step.step (loopState andOrigCode σ 0 #[a, b]) =
      .running (loopState andOrigCode σ 1 #[a, b, a]) := by
  simp [Step.step, Step.execInstr, Step.setHead, Frame.ref?, Frame.push,
    loopState]

theorem andOrig_step1_nil (σ : State) (a b : Val) (h : a.isNil = true) :
    Step.step (loopState andOrigCode σ 1 #[a, b, a]) =
      .running (loopState andOrigCode σ 5 #[a, b, a]) := by
  simp [Step.step, Step.execInstr, Step.setHead, Frame.pop?, loopState, h]

theorem andOrig_step1_nonNil (σ : State) (a b : Val) (h : a.isNil = false) :
    Step.step (loopState andOrigCode σ 1 #[a, b, a]) =
      .running (loopState andOrigCode σ 4 #[a, b]) := by
  simp [Step.step, Step.execInstr, Step.setHead, Frame.pop?, loopState, h]

theorem andOrig_step4 (σ : State) (a b : Val) :
    Step.step (loopState andOrigCode σ 4 #[a, b]) =
      .running (loopState andOrigCode σ 5 #[a, b, b]) := by
  simp [Step.step, Step.execInstr, Step.setHead, Frame.push, loopState]

theorem andOrig_step_ret (σ : State) (a b x : Val) :
    Step.step (loopState andOrigCode σ 5 #[a, b, x]) =
      .finished (.ret x (finalState σ)) := by
  simp [Step.step, Step.execInstr, Step.setHead, Frame.pop?, Step.popN,
    loopState, finalState]

theorem andOpt_step0 (σ : State) (a b : Val) :
    Step.step (loopState andOptCode σ 0 #[a, b]) =
      .running (loopState andOptCode σ 1 #[a, b, a]) := by
  simp [Step.step, Step.execInstr, Step.setHead, Frame.ref?, Frame.push,
    loopState]

theorem andOpt_step1_nil (σ : State) (a b : Val) (h : a.isNil = true) :
    Step.step (loopState andOptCode σ 1 #[a, b, a]) =
      .running (loopState andOptCode σ 4 #[a, b, a]) := by
  simp [Step.step, Step.execInstr, Step.setHead, Frame.pop?, loopState, h]

theorem andOpt_step1_nonNil (σ : State) (a b : Val) (h : a.isNil = false) :
    Step.step (loopState andOptCode σ 1 #[a, b, a]) =
      .running (loopState andOptCode σ 4 #[a, b]) := by
  simp [Step.step, Step.execInstr, Step.setHead, Frame.pop?, loopState, h]

theorem andOpt_step_ret (σ : State) (a b x : Val) :
    Step.step (loopState andOptCode σ 4 #[a, b, x]) =
      .finished (.ret x (finalState σ)) := by
  simp [Step.step, Step.execInstr, Step.setHead, Frame.pop?, Step.popN,
    loopState, finalState]

theorem andOpt_step_ret_two (σ : State) (a b : Val) :
    Step.step (loopState andOptCode σ 4 #[a, b]) =
      .finished (.ret b (finalState σ)) := by
  simp [Step.step, Step.execInstr, Step.setHead, Frame.pop?, Step.popN,
    loopState, finalState]

/-- Exact fuel-4 result of the original compiled `and`. -/
theorem andOrig_run_valid (σ : State) (a b : Val)
    (hD : σ.evalDepth + 1 ≤ defaultMaxEvalDepth) :
    run_bc 4 andOrigCode [a, b] σ =
      .ret (if a.isNil then a else b) (finalState σ) := by
  unfold run_bc
  rw [startsState_eq_valid andOrigCode and_args_eq σ a b hD]
  simp only
  cases h : a.isNil with
  | true =>
      rw [show 4 = 3 + 1 by omega,
        run_succ_running _ _ _ (andOrig_step0 σ a b)]
      rw [show 3 = 2 + 1 by omega,
        run_succ_running _ _ _ (andOrig_step1_nil σ a b h)]
      rw [run_succ_finished 1 _ _ (andOrig_step_ret σ a b a)]
      simp [h]
  | false =>
      rw [show 4 = 3 + 1 by omega,
        run_succ_running _ _ _ (andOrig_step0 σ a b)]
      rw [show 3 = 2 + 1 by omega,
        run_succ_running _ _ _ (andOrig_step1_nonNil σ a b h)]
      rw [show 2 = 1 + 1 by omega,
        run_succ_running _ _ _ (andOrig_step4 σ a b)]
      rw [run_succ_finished 0 _ _ (andOrig_step_ret σ a b b)]
      simp [h]

/-- Exact fuel-4 result of the peephole-optimized `and`. -/
theorem andOpt_run_valid (σ : State) (a b : Val)
    (hD : σ.evalDepth + 1 ≤ defaultMaxEvalDepth) :
    run_bc 4 andOptCode [a, b] σ =
      .ret (if a.isNil then a else b) (finalState σ) := by
  unfold run_bc
  rw [startsState_eq_valid andOptCode and_opt_args_eq σ a b hD]
  simp only
  cases h : a.isNil with
  | true =>
      rw [show 4 = 3 + 1 by omega,
        run_succ_running _ _ _ (andOpt_step0 σ a b)]
      rw [show 3 = 2 + 1 by omega,
        run_succ_running _ _ _ (andOpt_step1_nil σ a b h)]
      rw [run_succ_finished 1 _ _ (andOpt_step_ret σ a b a)]
      simp [h]
  | false =>
      rw [show 4 = 3 + 1 by omega,
        run_succ_running _ _ _ (andOpt_step0 σ a b)]
      rw [show 3 = 2 + 1 by omega,
        run_succ_running _ _ _ (andOpt_step1_nonNil σ a b h)]
      rw [run_succ_finished 1 _ _ (andOpt_step_ret_two σ a b)]
      simp [h]

theorem accepts_two_iff (n : Nat) :
    ({ mandatory := 2, rest := false, nonrest := 2 } : ArgDesc).accepts n = true ↔ n = 2 := by
  simp [ArgDesc.accepts]
  omega

private theorem startState_wrong_args_eq (σ : State) (args : List Val)
    (hacc : andOrigCode.args.accepts args.length = false) :
    Step.startState σ andOrigCode args = Step.startState σ andOptCode args := by
  have hacc2 : andOptCode.args.accepts args.length = false := by
    simpa using hacc
  have hacc' : ({ mandatory := 2, rest := false, nonrest := 2 } : ArgDesc).accepts
      args.length = false := by simpa using hacc
  have hacc2' : ({ mandatory := 2, rest := false, nonrest := 2 } : ArgDesc).accepts
      args.length = false := by simpa using hacc2
  unfold Step.startState
  simp [and_args_eq, and_opt_args_eq, hacc', hacc2']

private theorem startState_depth_eq (σ : State) (args : List Val)
    (hacc : andOrigCode.args.accepts args.length = true)
    (hdep : defaultMaxEvalDepth < σ.evalDepth + 1) :
    Step.startState σ andOrigCode args = Step.startState σ andOptCode args := by
  have hacc2 : andOptCode.args.accepts args.length = true := by
    simpa using hacc
  have hacc' : ({ mandatory := 2, rest := false, nonrest := 2 } : ArgDesc).accepts
      args.length = true := by simpa using hacc
  have hacc2' : ({ mandatory := 2, rest := false, nonrest := 2 } : ArgDesc).accepts
      args.length = true := by simpa using hacc2
  unfold Step.startState Step.calleeStack
  simp [and_args_eq, and_opt_args_eq, hacc', hacc2', hdep]

private theorem run_bc_eq_of_startState_eq {c1 c2 : Code} {args : List Val} {σ : State}
    (h : Step.startState σ c1 args = Step.startState σ c2 args) :
    ∀ fuel, run_bc fuel c1 args σ = run_bc fuel c2 args σ := by
  intro fuel
  unfold run_bc
  rw [h]

/-- The concrete peephole rewrite `dup; ret ⟶ ret` preserves all eventual
bytecode results for the compiled `and` function under every environment
assumption. -/
theorem and_peephole_refines (A : EnvAssumption) :
    Refines andOrigCode andOptCode A := by
  intro σ args hA hwf1 hwf2 r1 r2 h1 h2
  by_cases hacc : andOrigCode.args.accepts args.length = true
  · by_cases hD : σ.evalDepth + 1 ≤ defaultMaxEvalDepth
    · have hlen : args.length = 2 := by
        have hacc' : ({ mandatory := 2, rest := false, nonrest := 2 } : ArgDesc).accepts
            args.length = true := by simpa using hacc
        exact accepts_two_iff args.length |>.mp hacc'
      cases args with
      | nil => simp at hlen
      | cons a rest =>
          cases rest with
          | nil => simp at hlen
          | cons b rest2 =>
              cases rest2 with
              | nil =>
                  have ho := andOrig_run_valid σ a b hD
                  have hp := andOpt_run_valid σ a b hD
                  have hr1 : r1 = .ok (if a.isNil then a else b) := by
                    have hm := run_bc_rel_matches_run andOrigCode [a, b] σ
                      4 (.ret (if a.isNil then a else b) (finalState σ)) r1
                      ho (by simp) h1
                    simpa [Outcome.toLResult] using hm.symm
                  have hr2 : r2 = .ok (if a.isNil then a else b) := by
                    have hm := run_bc_rel_matches_run andOptCode [a, b] σ
                      4 (.ret (if a.isNil then a else b) (finalState σ)) r2
                      hp (by simp) h2
                    simpa [Outcome.toLResult] using hm.symm
                  rw [hr1, hr2]
                  exact lResultRel_refl _
              | cons c rest3 => simp at hlen
    · have hdep : defaultMaxEvalDepth < σ.evalDepth + 1 := by omega
      have hs := startState_depth_eq σ args hacc hdep
      have heq := run_bc_rel_eq_of_run_bc_eq andOrigCode andOptCode args σ
        (run_bc_eq_of_startState_eq hs) h1 h2
      rw [heq]
      exact lResultRel_refl _
  · have hacc_false : andOrigCode.args.accepts args.length = false := by
      cases h : andOrigCode.args.accepts args.length <;> simp_all
    have hs := startState_wrong_args_eq σ args hacc_false
    have heq := run_bc_rel_eq_of_run_bc_eq andOrigCode andOptCode args σ
      (run_bc_eq_of_startState_eq hs) h1 h2
    rw [heq]
    exact lResultRel_refl _

/-- Bounded checker agreement for valid two-argument inputs. -/
theorem and_peephole_boundedCheck (σ : State) (a b : Val)
    (hD : σ.evalDepth + 1 ≤ defaultMaxEvalDepth) :
    boundedCheck andOrigCode andOptCode [a, b] σ 4 = true := by
  unfold boundedCheck
  rw [andOrig_run_valid σ a b hD, andOpt_run_valid σ a b hD]
  exact boundedOutcomeEq_self _

end LeanElc
