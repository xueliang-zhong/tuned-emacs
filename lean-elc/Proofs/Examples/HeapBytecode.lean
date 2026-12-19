import LeanElc

namespace LeanElc.Examples.HeapBytecode

open LeanElc

/-- Bytecode of the compiled function
`(defun heap-write-then-read (cell other v) (setcar cell v) (car other))`. -/
def writeThenReadCode : Code :=
  { args := ArgDesc.ofBits 771
  , bytes := ByteArray.mk ([2, 1, 160, 136, 1, 64, 135].map UInt8.ofNat).toArray
  , consts := #[]
  , maxdepth := 5 }

@[simp] theorem dec0 : writeThenReadCode.decodeAt 0 = .ok (.stackRef 2, 1) := rfl
@[simp] theorem dec1 : writeThenReadCode.decodeAt 1 = .ok (.stackRef 1, 2) := rfl
@[simp] theorem dec2 : writeThenReadCode.decodeAt 2 = .ok (.setcar, 3) := rfl
@[simp] theorem dec3 : writeThenReadCode.decodeAt 3 = .ok (.discard, 4) := rfl
@[simp] theorem dec4 : writeThenReadCode.decodeAt 4 = .ok (.stackRef 1, 5) := rfl
@[simp] theorem dec5 : writeThenReadCode.decodeAt 5 = .ok (.car, 6) := rfl
@[simp] theorem dec6 : writeThenReadCode.decodeAt 6 = .ok (.ret, 7) := rfl
@[simp] theorem code_args : writeThenReadCode.args =
    { mandatory := 3, rest := false, nonrest := 3 } := rfl
@[simp] theorem code_accepts : writeThenReadCode.args.accepts 3 = true := rfl

/-- Machine state with one active frame of `writeThenReadCode`. -/
def loopState (σ : State) (pc : Nat) (st : Array Val) : State :=
  { heap := σ.heap, syms := σ.syms,
    frames := [{ code := writeThenReadCode, pc := pc, stack := st,
                 frameId := σ.nextFrameId, specBase := σ.specpdl.length }],
    specpdl := σ.specpdl, evalDepth := σ.evalDepth + 1,
    mode := .run, nextFrameId := σ.nextFrameId + 1 }

theorem startState_eq (σ : State) (p q : Ptr) (v : Val)
    (hD : σ.evalDepth + 1 ≤ defaultMaxEvalDepth) :
    Step.startState σ writeThenReadCode [.ref p, .ref q, v] =
      .ok (loopState σ 0 #[.ref p, .ref q, v]) := by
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

theorem primSetcar_cons (σ : State) (p : Ptr) (old d v : Val)
    (hp : σ.heap[p]? = some (.cons old d)) :
    Prim.primSetcar σ [.ref p, v] =
      .value v { σ with heap := σ.heap.set! p (.cons v d) } := by
  have hlt : p < σ.heap.size := Heap.lt_of_getElem?_some hp
  have hset : σ.heap.set? p (.cons v d) = some (σ.heap.set! p (.cons v d)) := by
    simp [Heap.set?, hlt]
  simp [Prim.primSetcar, Prim.value, Prim.getObj?, hp, hset]

theorem primCar_cons (σ : State) (q : Ptr) (a b : Val)
    (hq : σ.heap[q]? = some (.cons a b)) :
    Prim.primCar σ [.ref q] = .value a σ := by
  simp [Prim.primCar, Prim.value, Prim.getObj?, hq, Val.isNil]

theorem step_pc0 (σ : State) (p q : Ptr) (v : Val) :
    Step.step (loopState σ 0 #[.ref p, .ref q, v]) =
      .running (loopState σ 1 #[.ref p, .ref q, v, .ref p]) := by
  simp [Frame.push, Frame.ref?, Step.step, loopState, Step.execInstr, Step.setHead]

theorem step_pc1 (σ : State) (p q : Ptr) (v : Val) :
    Step.step (loopState σ 1 #[.ref p, .ref q, v, .ref p]) =
      .running (loopState σ 2 #[.ref p, .ref q, v, .ref p, v]) := by
  simp [Frame.push, Frame.ref?, Step.step, loopState, Step.execInstr, Step.setHead]

theorem step_pc2 (σ : State) (p q : Ptr) (old d v : Val)
    (hp : σ.heap[p]? = some (.cons old d)) :
    Step.step (loopState σ 2 #[.ref p, .ref q, v, .ref p, v]) =
      .running (loopState { σ with heap := σ.heap.set! p (.cons v d) } 3
        #[.ref p, .ref q, v, v]) := by
  have hlt : p < σ.heap.size := Heap.lt_of_getElem?_some hp
  have hset : σ.heap.set? p (.cons v d) = some (σ.heap.set! p (.cons v d)) := by
    simp [Heap.set?, hlt]
  simp [Step.step, Step.execInstr, Step.execPrim2, Step.popN, Frame.pop?,
    loopState, Step.setHead, Step.applyPrimOutcome, Frame.push,
    Prim.primSetcar, Prim.value, Prim.getObj?, hp, hset]

theorem step_pc3 (σ : State) (p q : Ptr) (v : Val) :
    Step.step (loopState σ 3 #[.ref p, .ref q, v, v]) =
      .running (loopState σ 4 #[.ref p, .ref q, v]) := by
  simp [Step.step, Step.execInstr, Frame.pop?, Step.setHead, loopState, Frame.push]

theorem step_pc4 (σ : State) (p q : Ptr) (v : Val) :
    Step.step (loopState σ 4 #[.ref p, .ref q, v]) =
      .running (loopState σ 5 #[.ref p, .ref q, v, .ref q]) := by
  simp [Frame.push, Frame.ref?, Step.step, loopState, Step.execInstr, Step.setHead]

theorem step_pc5 (σ : State) (p q : Ptr) (a b v : Val)
    (hq : σ.heap[q]? = some (.cons a b)) :
    Step.step (loopState σ 5 #[.ref p, .ref q, v, .ref q]) =
      .running (loopState σ 6 #[.ref p, .ref q, v, a]) := by
  simp [Step.step, Step.execInstr, Step.execPrim1, Step.popN, Frame.pop?,
    loopState, Step.setHead, Step.applyPrimOutcome, Frame.push,
    Prim.primCar, Prim.value, Prim.getObj?, hq, Val.isNil]

theorem step_pc6 (σ : State) (p q : Ptr) (v a : Val) :
    Step.step (loopState σ 6 #[.ref p, .ref q, v, a]) =
      .finished (.ret a
        { heap := σ.heap, syms := σ.syms, frames := [],
          specpdl := σ.specpdl, evalDepth := σ.evalDepth, mode := .run,
          nextFrameId := σ.nextFrameId + 1 }) := by
  simp [Step.step, Step.execInstr, Frame.pop?, Step.setHead, Step.popN,
    loopState, Frame.push]

/-- Exact fuel-7 execution of the compiled heap-tier function. -/
theorem run_write_then_read (σ : State) (p q : Ptr) (old d a b v : Val)
    (hp : σ.heap[p]? = some (.cons old d))
    (hq : σ.heap[q]? = some (.cons a b))
    (hpq : p ≠ q)
    (hD : σ.evalDepth + 1 ≤ defaultMaxEvalDepth) :
    run 7 (loopState σ 0 #[.ref p, .ref q, v]) =
      .ret a
        { heap := σ.heap.set! p (.cons v d), syms := σ.syms, frames := [],
          specpdl := σ.specpdl, evalDepth := σ.evalDepth, mode := .run,
          nextFrameId := σ.nextFrameId + 1 } := by
  have hframe : Heap.Frame σ.heap (σ.heap.set! p (.cons v d))
      (Heap.Footprint.singleton p) :=
    Heap.frame_set! σ.heap p (.cons v d)
  have hq' : (σ.heap.set! p (.cons v d))[q]? = some (.cons a b) :=
    hframe.pointsTo_of_disjoint (Heap.disjoint_singletons hpq) rfl hq
  rw [show 7 = 6 + 1 by omega,
    run_succ_running _ _ _ (step_pc0 σ p q v)]
  rw [show 6 = 5 + 1 by omega,
    run_succ_running _ _ _ (step_pc1 σ p q v)]
  rw [show 5 = 4 + 1 by omega,
    run_succ_running _ _ _ (step_pc2 σ p q old d v hp)]
  rw [show 4 = 3 + 1 by omega,
    run_succ_running _ _ _ (step_pc3 { σ with heap := σ.heap.set! p (.cons v d) } p q v)]
  rw [show 3 = 2 + 1 by omega,
    run_succ_running _ _ _ (step_pc4 { σ with heap := σ.heap.set! p (.cons v d) } p q v)]
  rw [show 2 = 1 + 1 by omega,
    run_succ_running _ _ _
      (step_pc5 { σ with heap := σ.heap.set! p (.cons v d) } p q a b v hq')]
  rw [run_succ_finished 0 _ _
    (step_pc6 { σ with heap := σ.heap.set! p (.cons v d) } p q v a)]

/-- End-to-end bytecode result relation for the heap-tier function. -/
theorem write_then_read_run_bc_rel (σ : State) (p q : Ptr) (old d a b v : Val)
    (hp : σ.heap[p]? = some (.cons old d))
    (hq : σ.heap[q]? = some (.cons a b))
    (hpq : p ≠ q)
    (hD : σ.evalDepth + 1 ≤ defaultMaxEvalDepth) :
    run_bc_rel writeThenReadCode [.ref p, .ref q, v] σ (.ok a) := by
  refine ⟨7, ?_⟩
  unfold run_bc
  rw [startState_eq σ p q v hD]
  simp only
  rw [run_write_then_read σ p q old d a b v hp hq hpq hD]
  rfl

/-- The same run preserves the frame of the modified cell `p` and leaves the
disjoint cell `q` untouched. -/
theorem write_then_read_frame (σ : State) (p q : Ptr) (old d a b v : Val)
    (hp : σ.heap[p]? = some (.cons old d))
    (hq : σ.heap[q]? = some (.cons a b))
    (hpq : p ≠ q)
    (hD : σ.evalDepth + 1 ≤ defaultMaxEvalDepth) :
    run_bc_rel writeThenReadCode [.ref p, .ref q, v] σ (.ok a) ∧
    Heap.Frame σ.heap (σ.heap.set! p (.cons v d)) (Heap.Footprint.singleton p) ∧
    (σ.heap.set! p (.cons v d))[q]? = some (.cons a b) := by
  have hr := write_then_read_run_bc_rel σ p q old d a b v hp hq hpq hD
  have hframe : Heap.Frame σ.heap (σ.heap.set! p (.cons v d))
      (Heap.Footprint.singleton p) :=
    Heap.frame_set! σ.heap p (.cons v d)
  have hq' : (σ.heap.set! p (.cons v d))[q]? = some (.cons a b) :=
    hframe.pointsTo_of_disjoint (Heap.disjoint_singletons hpq) rfl hq
  exact ⟨hr, hframe, hq'⟩

end LeanElc.Examples.HeapBytecode
