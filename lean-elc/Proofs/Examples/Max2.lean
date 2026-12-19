import LeanElc

namespace LeanElc.Examples.Max2

open LeanElc

def bytesOf (xs : List Nat) : ByteArray :=
  ByteArray.mk (xs.map UInt8.ofNat).toArray

/-- Compiled bytecode of `(defun my-max2 (a b) (if (> a b) a b))`. -/
def code : Code :=
  { args := ArgDesc.ofBits 514
  , bytes := bytesOf [1, 1, 86, 131, 8, 0, 1, 135, 135]
  , consts := #[]
  , maxdepth := 4 }

@[simp] theorem dec0 : code.decodeAt 0 = .ok (.stackRef 1, 1) := rfl
@[simp] theorem dec1 : code.decodeAt 1 = .ok (.stackRef 1, 2) := rfl
@[simp] theorem dec2 : code.decodeAt 2 = .ok (.gtr, 3) := rfl
@[simp] theorem dec3 : code.decodeAt 3 = .ok (.gotoIfNil 8, 6) := rfl
@[simp] theorem dec6 : code.decodeAt 6 = .ok (.stackRef 1, 7) := rfl
@[simp] theorem dec7 : code.decodeAt 7 = .ok (.ret, 8) := rfl
@[simp] theorem dec8 : code.decodeAt 8 = .ok (.ret, 9) := rfl
@[simp] theorem code_args : code.args = { mandatory := 2, rest := false, nonrest := 2 } := rfl
@[simp] theorem code_accepts : code.args.accepts 2 = true := rfl

def loopState (σ : State) (pc : Nat) (st : Array Val) : State :=
  { heap := σ.heap, syms := σ.syms,
    frames := [{ code := code, pc := pc, stack := st,
                 frameId := σ.nextFrameId, specBase := σ.specpdl.length }],
    specpdl := σ.specpdl, evalDepth := σ.evalDepth + 1,
    mode := .run, nextFrameId := σ.nextFrameId + 1 }

theorem startState_eq (σ : State) (a b : Val) (hD : σ.evalDepth + 1 ≤ defaultMaxEvalDepth) :
    Step.startState σ code [a, b] = .ok (loopState σ 0 #[a, b]) := by
  unfold Step.startState Step.calleeStack
  simp only [code_accepts, Bool.not_true, Bool.false_eq_true, ite_false,
    code_args, List.length_cons, List.length_nil, Nat.add_sub_cancel,
    List.range_succ, List.range_zero, List.map_cons, List.map_nil,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
    List.drop_succ_cons, List.drop_zero, List.nil_append, List.cons_append,
    show ¬ (σ.evalDepth + 1 > defaultMaxEvalDepth) from by omega, loopState]
  rfl

theorem run_succ_running (fuel : Nat) (σ σ' : State)
    (h : Step.step σ = .running σ') : run (fuel + 1) σ = run fuel σ' := by
  show (match Step.step σ with | .finished o => o | .running σ'' => run fuel σ'') = run fuel σ'
  rw [h]

theorem run_succ_finished (fuel : Nat) (σ : State) (o : Outcome)
    (h : Step.step σ = .finished o) : run (fuel + 1) σ = o := by
  show (match Step.step σ with | .finished o' => o' | .running σ'' => run fuel σ'') = o
  rw [h]

theorem step_pc0 (σ : State) (a b : Val) :
    Step.step (loopState σ 0 #[a, b]) =
      .running (loopState σ 1 #[a, b, a]) := by
  simp [Frame.push, Frame.ref?, Step.step, loopState, Step.execInstr, Step.setHead]

theorem step_pc1 (σ : State) (a b : Val) :
    Step.step (loopState σ 1 #[a, b, a]) =
      .running (loopState σ 2 #[a, b, a, b]) := by
  simp [Frame.push, Frame.ref?, Step.step, loopState, Step.execInstr, Step.setHead]

theorem step_pc2_gt (σ : State) (a b : Int) (h : a > b) :
    Step.step (loopState σ 2 #[.int a, .int b, .int a, .int b]) =
      .running (loopState σ 3 #[.int a, .int b, .sym 1]) := by
  simp [Frame.push, Prim.value, Val.t, Val.nil, Step.step, loopState, Step.execInstr,
    Step.setHead, Step.execPrim2, Step.applyPrimOutcome, Step.popN, Frame.pop?,
    Prim.primGt, h]

theorem step_pc2_le (σ : State) (a b : Int) (h : ¬ a > b) :
    Step.step (loopState σ 2 #[.int a, .int b, .int a, .int b]) =
      .running (loopState σ 3 #[.int a, .int b, .nil]) := by
  simp [Frame.push, Prim.value, Val.t, Val.nil, Step.step, loopState, Step.execInstr,
    Step.setHead, Step.execPrim2, Step.applyPrimOutcome, Step.popN, Frame.pop?,
    Prim.primGt, h]

theorem step_pc3_true (σ : State) (a b : Val) :
    Step.step (loopState σ 3 #[a, b, .sym 1]) =
      .running (loopState σ 6 #[a, b]) := by
  simp [Frame.push, Val.isNil, Val.isTruthy, Val.t, Val.nil, Step.step, loopState,
    Step.execInstr, Step.setHead, Frame.pop?, Step.popN]

theorem step_pc3_false (σ : State) (a b : Val) :
    Step.step (loopState σ 3 #[a, b, .nil]) =
      .running (loopState σ 8 #[a, b]) := by
  simp [Frame.push, Val.isNil, Val.isTruthy, Val.t, Val.nil, Step.step, loopState,
    Step.execInstr, Step.setHead, Frame.pop?, Step.popN]

theorem step_pc6 (σ : State) (a b : Val) :
    Step.step (loopState σ 6 #[a, b]) =
      .running (loopState σ 7 #[a, b, a]) := by
  simp [Frame.push, Frame.ref?, Step.step, loopState, Step.execInstr, Step.setHead]

theorem step_pc7 (σ : State) (a b : Val) :
    Step.step (loopState σ 7 #[a, b, a]) =
      .finished (.ret a
        { heap := σ.heap, syms := σ.syms, frames := [],
          specpdl := σ.specpdl, evalDepth := σ.evalDepth, mode := .run,
          nextFrameId := σ.nextFrameId + 1 }) := by
  simp [Frame.push, Step.step, loopState, Step.execInstr, Step.setHead, Frame.pop?, Step.popN]

theorem step_pc8 (σ : State) (a b : Val) :
    Step.step (loopState σ 8 #[a, b]) =
      .finished (.ret b
        { heap := σ.heap, syms := σ.syms, frames := [],
          specpdl := σ.specpdl, evalDepth := σ.evalDepth, mode := .run,
          nextFrameId := σ.nextFrameId + 1 }) := by
  simp [Frame.push, Step.step, loopState, Step.execInstr, Step.setHead, Frame.pop?, Step.popN]

def max2Lift (a b : Val) : LResult Val :=
  match a, b with
  | .int x, .int y => .ok (.int (if x > y then x else y))
  | _, _ => .stuck (.badObject "max2 lift expects integers")

theorem lift_ok (σ : State) (a b : Int)
    (hD : σ.evalDepth + 1 ≤ defaultMaxEvalDepth) :
    run_bc_rel code [.int a, .int b] σ (.ok (.int (if a > b then a else b))) := by
  refine ⟨6, ?_⟩
  unfold run_bc
  simp only [startState_eq σ (.int a) (.int b) hD]
  by_cases hab : a > b
  · rw [if_pos hab]
    rw [show 6 = 5 + 1 by omega,
      run_succ_running _ _ _ (step_pc0 σ (.int a) (.int b))]
    rw [show 5 = 4 + 1 by omega,
      run_succ_running _ _ _ (step_pc1 σ (.int a) (.int b))]
    rw [show 4 = 3 + 1 by omega,
      run_succ_running _ _ _ (step_pc2_gt σ a b hab)]
    rw [show 3 = 2 + 1 by omega,
      run_succ_running _ _ _ (step_pc3_true σ (.int a) (.int b))]
    rw [show 2 = 1 + 1 by omega,
      run_succ_running _ _ _ (step_pc6 σ (.int a) (.int b))]
    rw [run_succ_finished 0 _ _ (step_pc7 σ (.int a) (.int b))]
    rfl
  · rw [if_neg hab]
    rw [show 6 = 5 + 1 by omega,
      run_succ_running _ _ _ (step_pc0 σ (.int a) (.int b))]
    rw [show 5 = 4 + 1 by omega,
      run_succ_running _ _ _ (step_pc1 σ (.int a) (.int b))]
    rw [show 4 = 3 + 1 by omega,
      run_succ_running _ _ _ (step_pc2_le σ a b hab)]
    rw [show 3 = 2 + 1 by omega,
      run_succ_running _ _ _ (step_pc3_false σ (.int a) (.int b))]
    rw [run_succ_finished 1 _ _ (step_pc8 σ (.int a) (.int b))]
    rfl

end LeanElc.Examples.Max2
