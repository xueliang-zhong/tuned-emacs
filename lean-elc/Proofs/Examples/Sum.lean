import LeanElc

namespace LeanElc.Examples.Sum

open LeanElc

def bytesOf (xs : List Nat) : ByteArray :=
  ByteArray.mk (xs.map UInt8.ofNat).toArray

/-- Compiled bytecode of `(let ((s 0)) (while (consp l) (setq s (+ s (car l)) l (cdr l))) s)`. -/
def code : Code :=
  { args := ArgDesc.ofBits 257
  , bytes := bytesOf [192, 1, 58, 131, 19, 0, 137, 2, 64, 92, 178, 1, 1, 65, 178, 2, 130, 1, 0, 135]
  , consts := #[.int 0]
  , maxdepth := 4 }

@[simp] theorem dec0 : code.decodeAt 0 = .ok (.constant 0, 1) := rfl
@[simp] theorem dec1 : code.decodeAt 1 = .ok (.stackRef 1, 2) := rfl
@[simp] theorem dec2 : code.decodeAt 2 = .ok (.consp, 3) := rfl
@[simp] theorem dec3 : code.decodeAt 3 = .ok (.gotoIfNil 19, 6) := rfl
@[simp] theorem dec6 : code.decodeAt 6 = .ok (.dup, 7) := rfl
@[simp] theorem dec7 : code.decodeAt 7 = .ok (.stackRef 2, 8) := rfl
@[simp] theorem dec8 : code.decodeAt 8 = .ok (.car, 9) := rfl
@[simp] theorem dec9 : code.decodeAt 9 = .ok (.plus, 10) := rfl
@[simp] theorem dec10 : code.decodeAt 10 = .ok (.stackSet 1, 12) := rfl
@[simp] theorem dec12 : code.decodeAt 12 = .ok (.stackRef 1, 13) := rfl
@[simp] theorem dec13 : code.decodeAt 13 = .ok (.cdr, 14) := rfl
@[simp] theorem dec14 : code.decodeAt 14 = .ok (.stackSet 2, 16) := rfl
@[simp] theorem dec16 : code.decodeAt 16 = .ok (.goto 1, 19) := rfl
@[simp] theorem dec19 : code.decodeAt 19 = .ok (.ret, 20) := rfl
@[simp] theorem code_args : code.args = { mandatory := 1, rest := false, nonrest := 1 } := rfl
@[simp] theorem code_accepts : code.args.accepts 1 = true := rfl
@[simp] theorem code_consts : code.consts = #[.int 0] := rfl
@[simp] theorem code_consts_size : code.consts.size = 1 := rfl

def loopState (σ : State) (pc : Nat) (st : Array Val) : State :=
  { heap := σ.heap, syms := σ.syms,
    frames := [{ code := code, pc := pc, stack := st,
                 frameId := σ.nextFrameId, specBase := σ.specpdl.length }],
    specpdl := σ.specpdl, evalDepth := σ.evalDepth + 1,
    mode := .run, nextFrameId := σ.nextFrameId + 1 }

theorem startState_eq (σ : State) (l : Val) (hD : σ.evalDepth + 1 ≤ defaultMaxEvalDepth) :
    Step.startState σ code [l] = .ok (loopState σ 0 #[l]) := by
  unfold Step.startState Step.calleeStack
  simp only [code_accepts, Bool.not_true, Bool.false_eq_true, ite_false,
    code_args, Nat.add_sub_cancel, List.range_one, List.map_cons, List.map_nil,
    List.getElem?_cons_zero, Option.getD_some, List.drop_succ_cons, List.drop_zero,
    List.nil_append, List.cons_append, Bool.false_eq_true, ite_false,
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

theorem step_pc0 (σ : State) (l : Val) :
    Step.step (loopState σ 0 #[l]) = .running (loopState σ 1 #[l, .int 0]) := by
  simp [Frame.push, Val.nil, Val.t, code_consts, code_consts_size, Step.step,
    loopState, Step.execInstr, Step.setHead]

theorem step_pc1 (σ : State) (l : Val) (s : Int) :
    Step.step (loopState σ 1 #[l, .int s]) =
      .running (loopState σ 2 #[l, .int s, l]) := by
  simp [Frame.push, Frame.ref?, Step.step, loopState, Step.execInstr, Step.setHead]

theorem step_pc2_cons (σ : State) (p : Ptr) (X d : Val) (s : Int)
    (hheap : σ.heap[p]? = some (.cons X d)) :
    Step.step (loopState σ 2 #[.ref p, .int s, .ref p]) =
      .running (loopState σ 3 #[.ref p, .int s, .sym 1]) := by
  simp [Frame.push, Prim.value, Val.isNil, Val.isTruthy, Val.nil, Val.t, Step.step,
    loopState, Step.execInstr, Step.setHead, Step.execPrim1, Step.applyPrimOutcome,
    Step.popN, Frame.pop?, Prim.primConsp, Prim.isCons, Prim.getObj?, hheap]

theorem step_pc2_nil (σ : State) (s : Int) :
    Step.step (loopState σ 2 #[.nil, .int s, .nil]) =
      .running (loopState σ 3 #[.nil, .int s, .nil]) := by
  simp [Frame.push, Prim.value, Val.isNil, Val.isTruthy, Val.nil, Val.t, Step.step,
    loopState, Step.execInstr, Step.setHead, Step.execPrim1, Step.applyPrimOutcome,
    Step.popN, Frame.pop?, Prim.primConsp, Prim.isCons, Prim.getObj?]

theorem step_pc3_cons (σ : State) (p : Ptr) (s : Int) :
    Step.step (loopState σ 3 #[.ref p, .int s, .sym 1]) =
      .running (loopState σ 6 #[.ref p, .int s]) := by
  simp [Frame.push, Val.isNil, Val.isTruthy, Val.nil, Val.t, Step.step, loopState,
    Step.execInstr, Step.setHead, Frame.pop?, Step.popN]

theorem step_pc3_nil (σ : State) (s : Int) :
    Step.step (loopState σ 3 #[.nil, .int s, .nil]) =
      .running (loopState σ 19 #[.nil, .int s]) := by
  simp [Frame.push, Val.isNil, Val.isTruthy, Val.nil, Val.t, Step.step, loopState,
    Step.execInstr, Step.setHead, Frame.pop?, Step.popN]

theorem step_pc6 (σ : State) (p : Ptr) (s : Int) :
    Step.step (loopState σ 6 #[.ref p, .int s]) =
      .running (loopState σ 7 #[.ref p, .int s, .int s]) := by
  simp [Frame.push, Step.step, loopState, Step.execInstr, Step.setHead, Frame.pop?, Step.popN]

theorem step_pc7 (σ : State) (p : Ptr) (s : Int) :
    Step.step (loopState σ 7 #[.ref p, .int s, .int s]) =
      .running (loopState σ 8 #[.ref p, .int s, .int s, .ref p]) := by
  simp [Frame.push, Frame.ref?, Step.step, loopState, Step.execInstr, Step.setHead]

theorem step_pc8 (σ : State) (p : Ptr) (X d : Val) (s : Int)
    (hheap : σ.heap[p]? = some (.cons X d)) :
    Step.step (loopState σ 8 #[.ref p, .int s, .int s, .ref p]) =
      .running (loopState σ 9 #[.ref p, .int s, .int s, X]) := by
  simp [Frame.push, Prim.value, Val.isNil, Val.isTruthy, Val.t, Val.nil, Step.step,
    loopState, Step.execInstr, Step.setHead, Step.execPrim1, Step.applyPrimOutcome,
    Step.popN, Frame.pop?, Prim.primCar, Prim.getObj?, hheap]

theorem step_pc9 (σ : State) (p : Ptr) (a s : Int) :
    Step.step (loopState σ 9 #[.ref p, .int s, .int s, .int a]) =
      .running (loopState σ 10 #[.ref p, .int s, .int (s + a)]) := by
  simp [Frame.push, Prim.value, Val.isNil, Val.isTruthy, Val.t, Val.nil, Step.step,
    loopState, Step.execInstr, Step.setHead, Step.execPrim2, Step.applyPrimOutcome,
    Step.popN, Frame.pop?, Prim.primPlus, Prim.primPlus.go]

theorem step_pc10 (σ : State) (p : Ptr) (s' : Int) :
    Step.step (loopState σ 10 #[.ref p, .int s, .int s']) =
      .running (loopState σ 12 #[.ref p, .int s']) := by
  simp [Frame.push, Step.step, loopState, Step.execInstr, Step.setHead]

theorem step_pc12 (σ : State) (p : Ptr) (s : Int) :
    Step.step (loopState σ 12 #[.ref p, .int s]) =
      .running (loopState σ 13 #[.ref p, .int s, .ref p]) := by
  simp [Frame.push, Frame.ref?, Step.step, loopState, Step.execInstr, Step.setHead]

theorem step_pc13 (σ : State) (p : Ptr) (X d : Val) (s : Int)
    (hheap : σ.heap[p]? = some (.cons X d)) :
    Step.step (loopState σ 13 #[.ref p, .int s, .ref p]) =
      .running (loopState σ 14 #[.ref p, .int s, d]) := by
  simp [Frame.push, Prim.value, Val.isNil, Val.isTruthy, Val.t, Val.nil, Step.step,
    loopState, Step.execInstr, Step.setHead, Step.execPrim1, Step.applyPrimOutcome,
    Step.popN, Frame.pop?, Prim.primCdr, Prim.getObj?, hheap]

theorem step_pc14 (σ : State) (p : Ptr) (d : Val) (s : Int) :
    Step.step (loopState σ 14 #[.ref p, .int s, d]) =
      .running (loopState σ 16 #[d, .int s]) := by
  simp [Frame.push, Step.step, loopState, Step.execInstr, Step.setHead]

theorem step_pc16 (σ : State) (d : Val) (s : Int) :
    Step.step (loopState σ 16 #[d, .int s]) =
      .running (loopState σ 1 #[d, .int s]) := by
  simp [Frame.push, Step.step, loopState, Step.execInstr, Step.setHead]

theorem step_pc19 (σ : State) (l : Val) (s : Int) :
    Step.step (loopState σ 19 #[l, .int s]) =
      .finished (.ret (.int s)
        { heap := σ.heap, syms := σ.syms, frames := [],
          specpdl := σ.specpdl, evalDepth := σ.evalDepth, mode := .run,
          nextFrameId := σ.nextFrameId + 1 }) := by
  simp [Frame.push, Step.step, loopState, Step.execInstr, Step.setHead, Frame.pop?, Step.popN]


/-- Fuel-mode lifted function for the integer sum loop. -/
def sumInts : List Int → Int
  | [] => 0
  | a :: rest => a + sumInts rest

def sumLoop (h : Heap) (l : Val) (s : Int) : Nat → LResult Val
  | 0 => .stuck (.badFrame "sum lift fuel")
  | fuel + 1 =>
      match l with
      | .ref p =>
          match h[p]? with
          | some (.cons (.int a) d) => sumLoop h d (s + a) fuel
          | some (.cons _ _) => .stuck (.badObject "sum: non-integer element")
          | _ => .ok (.int s)
      | _ => .ok (.int s)

def sumLift (fuel : Nat) (h : Heap) (l : Val) : LResult Val :=
  sumLoop h l 0 fuel

@[simp] theorem sumLoop_succ (h : Heap) (l : Val) (s : Int) (fuel : Nat) :
    sumLoop h l s (fuel + 1) =
      match l with
      | .ref p =>
          match h[p]? with
          | some (.cons (.int a) d) => sumLoop h d (s + a) fuel
          | some (.cons _ _) => .stuck (.badObject "sum: non-integer element")
          | _ => .ok (.int s)
      | _ => .ok (.int s) := rfl

theorem sumLoop_spec (h : Heap) (xs : List Int) :
    ∀ (l : Val) (s : Int) (extra : Nat),
      IsList h l (xs.map Val.int) →
      sumLoop h l s (xs.length + extra + 1) = .ok (.int (s + sumInts xs)) := by
  induction xs with
  | nil =>
      intro l s extra hL
      cases hL with
      | nil =>
          change sumLoop h .nil s (extra + 1) = .ok (.int (s + 0))
          simp [sumLoop, Val.nil]
  | cons a rest ih =>
      intro l s extra hL
      simp only [List.map_cons, List.length_cons]
      cases hL with
      | cons hp hd =>
          rename_i p d
          have hfuel : (rest.length + 1) + extra + 1 = (rest.length + extra + 1) + 1 := by omega
          rw [hfuel, sumLoop_succ]
          dsimp only
          rw [hp]
          dsimp only
          rw [ih d (s + a) extra hd]
          congr 1
          simp only [Val.int.injEq]
          simp only [sumInts]
          omega

theorem sumLift_spec (h : Heap) (l : Val) (xs : List Int)
    (hL : IsList h l (xs.map Val.int)) :
    sumLift (xs.length + 1) h l = .ok (.int (sumInts xs)) := by
  have h := sumLoop_spec h xs l 0 0 hL
  simpa [sumLift, sumInts] using h

theorem run_sum_loop_cons (σ : State) (p : Ptr) (a : Int) (d : Val) (s : Int)
    (hheap : σ.heap[p]? = some (.cons (.int a) d)) :
    ∀ k : Nat,
      run (12 + k) (loopState σ 1 #[.ref p, .int s]) =
        run k (loopState σ 1 #[d, .int (s + a)]) := by
  intro k
  rw [show 12 + k = (11 + k) + 1 by omega,
    run_succ_running _ _ _ (step_pc1 σ (.ref p) s)]
  rw [show 11 + k = (10 + k) + 1 by omega,
    run_succ_running _ _ _ (step_pc2_cons σ p (.int a) d s hheap)]
  rw [show 10 + k = (9 + k) + 1 by omega,
    run_succ_running _ _ _ (step_pc3_cons σ p s)]
  rw [show 9 + k = (8 + k) + 1 by omega,
    run_succ_running _ _ _ (step_pc6 σ p s)]
  rw [show 8 + k = (7 + k) + 1 by omega,
    run_succ_running _ _ _ (step_pc7 σ p s)]
  rw [show 7 + k = (6 + k) + 1 by omega,
    run_succ_running _ _ _ (step_pc8 σ p (.int a) d s hheap)]
  rw [show 6 + k = (5 + k) + 1 by omega,
    run_succ_running _ _ _ (step_pc9 σ p a s)]
  rw [show 5 + k = (4 + k) + 1 by omega,
    run_succ_running _ _ _ (step_pc10 σ p (s + a))]
  rw [show 4 + k = (3 + k) + 1 by omega,
    run_succ_running _ _ _ (step_pc12 σ p (s + a))]
  rw [show 3 + k = (2 + k) + 1 by omega,
    run_succ_running _ _ _ (step_pc13 σ p (.int a) d (s + a) hheap)]
  rw [show 2 + k = (1 + k) + 1 by omega,
    run_succ_running _ _ _ (step_pc14 σ p d (s + a))]
  rw [show 1 + k = k + 1 by omega,
    run_succ_running k _ _ (step_pc16 σ d (s + a))]

theorem run_sum_loop_nil (σ : State) (s : Int) (k : Nat) :
    run (4 + k) (loopState σ 1 #[.nil, .int s]) =
      .ret (.int s)
        { heap := σ.heap, syms := σ.syms, frames := [],
          specpdl := σ.specpdl, evalDepth := σ.evalDepth, mode := .run,
          nextFrameId := σ.nextFrameId + 1 } := by
  rw [show 4 + k = (3 + k) + 1 by omega,
    run_succ_running _ _ _ (step_pc1 σ .nil s)]
  rw [show 3 + k = (2 + k) + 1 by omega,
    run_succ_running _ _ _ (step_pc2_nil σ s)]
  rw [show 2 + k = (1 + k) + 1 by omega,
    run_succ_running _ _ _ (step_pc3_nil σ s)]
  rw [show 1 + k = k + 1 by omega,
    run_succ_finished k _ _ (step_pc19 σ .nil s)]

theorem run_sum_loop_proper (σ : State) (xs : List Int) :
    ∀ (l : Val) (s : Int) (k : Nat),
      IsList σ.heap l (xs.map Val.int) →
      ∃ finalState : State,
        run (12 * xs.length + 4 + k) (loopState σ 1 #[l, .int s]) =
          .ret (.int (s + sumInts xs)) finalState := by
  induction xs with
  | nil =>
      intro l s k hL
      cases hL with
      | nil =>
          refine ⟨{ heap := σ.heap, syms := σ.syms, frames := [],
                    specpdl := σ.specpdl, evalDepth := σ.evalDepth, mode := .run,
                    nextFrameId := σ.nextFrameId + 1 }, ?_⟩
          simpa [sumInts] using run_sum_loop_nil σ s k
  | cons a rest ih =>
      intro l s k hL
      simp only [List.map_cons, List.length_cons]
      cases hL with
      | cons hp hd =>
          rename_i p d
          have hsplit : 12 * (rest.length + 1) + 4 + k =
              12 + (12 * rest.length + 4 + k) := by omega
          rw [hsplit]
          rw [run_sum_loop_cons σ p a d s hp (12 * rest.length + 4 + k)]
          obtain ⟨st, hst⟩ := ih d (s + a) k hd
          refine ⟨st, ?_⟩
          rw [hst]
          congr 1
          simp only [Val.int.injEq, sumInts]
          omega

theorem lift_ok (σ : State) (l : Val) (xs : List Int)
    (hL : IsList σ.heap l (xs.map Val.int))
    (hD : σ.evalDepth + 1 ≤ defaultMaxEvalDepth) :
    run_bc_rel code [l] σ (.ok (.int (sumInts xs))) := by
  refine ⟨12 * xs.length + 5, ?_⟩
  unfold run_bc
  simp only [startState_eq σ l hD]
  have hstep0 : run (12 * xs.length + 5) (loopState σ 0 #[l]) =
      run (12 * xs.length + 4) (loopState σ 1 #[l, .int 0]) := by
    rw [show 12 * xs.length + 5 = (12 * xs.length + 4) + 1 by omega]
    simp [run, step_pc0]
  rw [hstep0]
  obtain ⟨st, hst⟩ := run_sum_loop_proper σ xs l 0 0 hL
  rw [hst]
  simp [Outcome.toLResult]

-- Lifted function and main proof are in SumProof.lean to keep this file short.
end LeanElc.Examples.Sum
