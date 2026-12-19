import LeanElc

namespace LeanElc.Examples.MyLen

open LeanElc

def bytesOf (xs : List Nat) : ByteArray :=
  ByteArray.mk (xs.map UInt8.ofNat).toArray

/-- Exact bytecode of the compiled `let`-loop version of `my-len`. -/
def code : Code :=
  { args := ArgDesc.ofBits 257
  , bytes := bytesOf [192, 1, 58, 131, 14, 0, 84, 1, 65, 178, 2, 130, 1, 0, 135]
  , consts := #[.int 0]
  , maxdepth := 3 }

@[simp] theorem dec0 : code.decodeAt 0 = .ok (.constant 0, 1) := rfl
@[simp] theorem dec1 : code.decodeAt 1 = .ok (.stackRef 1, 2) := rfl
@[simp] theorem dec2 : code.decodeAt 2 = .ok (.consp, 3) := rfl
@[simp] theorem dec3 : code.decodeAt 3 = .ok (.gotoIfNil 14, 6) := rfl
@[simp] theorem dec6 : code.decodeAt 6 = .ok (.add1, 7) := rfl
@[simp] theorem dec7 : code.decodeAt 7 = .ok (.stackRef 1, 8) := rfl
@[simp] theorem dec8 : code.decodeAt 8 = .ok (.cdr, 9) := rfl
@[simp] theorem dec9 : code.decodeAt 9 = .ok (.stackSet 2, 11) := rfl
@[simp] theorem dec11 : code.decodeAt 11 = .ok (.goto 1, 14) := rfl
@[simp] theorem dec14 : code.decodeAt 14 = .ok (.ret, 15) := rfl

/-- Machine state with one active frame of `code` at `pc` and stack `st`. -/
def loopState (σ : State) (pc : Nat) (st : Array Val) : State :=
  { heap := σ.heap, syms := σ.syms,
    frames := [{ code := code, pc := pc, stack := st,
                 frameId := σ.nextFrameId, specBase := σ.specpdl.length }],
    specpdl := σ.specpdl, evalDepth := σ.evalDepth + 1,
    mode := .run, nextFrameId := σ.nextFrameId + 1 }

@[simp] theorem code_args : code.args = { mandatory := 1, rest := false, nonrest := 1 } := rfl
@[simp] theorem code_accepts : code.args.accepts 1 = true := rfl
@[simp] theorem code_stackSlots : code.args.stackSlots = 1 := rfl
@[simp] theorem code_consts : code.consts = #[.int 0] := rfl
@[simp] theorem code_consts_size : code.consts.size = 1 := rfl

theorem startState_eq (σ : State) (l : Val) (hD : σ.evalDepth + 1 ≤ defaultMaxEvalDepth) :
    Step.startState σ code [l] = .ok (loopState σ 0 #[l]) := by
  unfold Step.startState Step.calleeStack
  simp only [code_accepts, Bool.not_true, Bool.false_eq_true, ite_false,
    code_args, Nat.add_sub_cancel, List.range_one, List.map_cons, List.map_nil,
    List.getElem?_cons_zero, Option.getD_some, List.drop_succ_cons, List.drop_zero,
    List.nil_append, List.cons_append, Array.toArray_toList, Bool.false_eq_true,
    ite_false, show ¬ (σ.evalDepth + 1 > defaultMaxEvalDepth) from by omega,
    loopState]
  rfl

theorem step_pc0 (σ : State) (l : Val) :
    Step.step (loopState σ 0 #[l]) = .running (loopState σ 1 #[l, .int 0]) := by
  simp [Frame.push, Prim.value, Val.isNil, Val.isTruthy, Val.nil, Val.t, code_consts, code_consts_size, Step.step, loopState, Step.execInstr, Step.setHead]

theorem step_pc1 (σ : State) (l : Val) (n : Int) :
    Step.step (loopState σ 1 #[l, .int n]) =
      .running (loopState σ 2 #[l, .int n, l]) := by
  simp [Frame.push, Prim.value, Val.isNil, Val.isTruthy, Val.nil, Val.t, code_consts, code_consts_size, Step.step, loopState, Step.execInstr, Step.setHead, Frame.ref?]

theorem step_pc2_cons (σ : State) (p : Ptr) (X d : Val) (n : Int)
    (hheap : σ.heap[p]? = some (.cons X d)) :
    Step.step (loopState σ 2 #[.ref p, .int n, .ref p]) =
      .running (loopState σ 3 #[.ref p, .int n, .sym 1]) := by
  simp [Frame.push, Prim.value, Val.isNil, Val.isTruthy, Val.nil, Val.t, code_consts, code_consts_size, Step.step, loopState, Step.execInstr, Step.setHead, Step.execPrim1,
    Step.applyPrimOutcome, Step.popN, Frame.pop?, Prim.primConsp, Prim.isCons,
    Prim.getObj?, hheap, Step.setHead]

theorem step_pc2_nil (σ : State) (n : Int) :
    Step.step (loopState σ 2 #[.nil, .int n, .nil]) =
      .running (loopState σ 3 #[.nil, .int n, .nil]) := by
  simp [Frame.push, Prim.value, Val.isNil, Val.isTruthy, Val.nil, Val.t, code_consts, code_consts_size, Step.step, loopState, Step.execInstr, Step.setHead, Step.execPrim1,
    Step.applyPrimOutcome, Step.popN, Frame.pop?, Prim.primConsp, Prim.isCons,
    Prim.getObj?]

theorem step_pc3_cons (σ : State) (p : Ptr) (n : Int) :
    Step.step (loopState σ 3 #[.ref p, .int n, .sym 1]) =
      .running (loopState σ 6 #[.ref p, .int n]) := by
  simp [Frame.push, Prim.value, Val.isNil, Val.isTruthy, Val.nil, Val.t, code_consts, code_consts_size, Step.step, loopState, Step.execInstr, Step.setHead, Step.popN, Frame.pop?]

theorem step_pc3_nil (σ : State) (n : Int) :
    Step.step (loopState σ 3 #[.nil, .int n, .nil]) =
      .running (loopState σ 14 #[.nil, .int n]) := by
  simp [Frame.push, Prim.value, Val.isNil, Val.isTruthy, Val.nil, Val.t, code_consts, code_consts_size, Step.step, loopState, Step.execInstr, Step.setHead, Step.popN, Frame.pop?]

theorem step_pc6 (σ : State) (p : Ptr) (n : Int) :
    Step.step (loopState σ 6 #[.ref p, .int n]) =
      .running (loopState σ 7 #[.ref p, .int (n + 1)]) := by
  simp [Frame.push, Prim.value, Val.isNil, Val.isTruthy, Val.nil, Val.t, code_consts, code_consts_size, Step.step, loopState, Step.execInstr, Step.setHead, Step.execPrim1,
    Step.applyPrimOutcome, Step.popN, Frame.pop?, Prim.primAdd1]

theorem step_pc7 (σ : State) (p : Ptr) (n : Int) :
    Step.step (loopState σ 7 #[.ref p, .int n]) =
      .running (loopState σ 8 #[.ref p, .int n, .ref p]) := by
  simp [Frame.push, Prim.value, Val.isNil, Val.isTruthy, Val.nil, Val.t, code_consts, code_consts_size, Step.step, loopState, Step.execInstr, Step.setHead, Frame.ref?]

theorem step_pc8 (σ : State) (p : Ptr) (X d : Val) (n : Int)
    (hheap : σ.heap[p]? = some (.cons X d)) :
    Step.step (loopState σ 8 #[.ref p, .int n, .ref p]) =
      .running (loopState σ 9 #[.ref p, .int n, d]) := by
  simp [Frame.push, Prim.value, Val.isNil, Val.isTruthy, Val.nil, Val.t, code_consts, code_consts_size, Step.step, loopState, Step.execInstr, Step.setHead, Step.execPrim1,
    Step.applyPrimOutcome, Step.popN, Frame.pop?, Prim.primCdr, Prim.getObj?, hheap]

theorem step_pc9 (σ : State) (p : Ptr) (d : Val) (n : Int) :
    Step.step (loopState σ 9 #[.ref p, .int n, d]) =
      .running (loopState σ 11 #[d, .int n]) := by
  simp [Frame.push, Prim.value, Val.isNil, Val.isTruthy, Val.nil, Val.t, code_consts, code_consts_size, Step.step, loopState, Step.execInstr, Step.setHead]

theorem step_pc11 (σ : State) (d : Val) (n : Int) :
    Step.step (loopState σ 11 #[d, .int n]) =
      .running (loopState σ 1 #[d, .int n]) := by
  simp [Frame.push, Prim.value, Val.isNil, Val.isTruthy, Val.nil, Val.t, code_consts, code_consts_size, Step.step, loopState, Step.execInstr, Step.setHead]

theorem step_pc14 (σ : State) (l : Val) (n : Int) :
    Step.step (loopState σ 14 #[l, .int n]) =
      .finished (.ret (.int n)
        { heap := σ.heap, syms := σ.syms, frames := [],
          specpdl := σ.specpdl, evalDepth := σ.evalDepth, mode := .run,
          nextFrameId := σ.nextFrameId + 1 }) := by
  simp [Frame.push, Prim.value, Val.isNil, Val.isTruthy, Val.nil, Val.t, code_consts, code_consts_size, Step.step, loopState, Step.execInstr, Step.setHead, Step.popN, Frame.pop?]


/-- Fuel-mode lifted function for `my-len`. -/
def myLenLoop (h : Heap) (l : Val) (n : Int) : Nat → LResult Val
  | 0 => .stuck (.badFrame "my-len lift fuel")
  | fuel + 1 =>
      match l with
      | .ref p =>
          match h[p]? with
          | some (.cons _ d) => myLenLoop h d (n + 1) fuel
          | _ => .ok (.int n)
      | _ => .ok (.int n)

def myLenLift (fuel : Nat) (h : Heap) (l : Val) : LResult Val :=
  myLenLoop h l 0 fuel

@[simp] theorem myLenLoop_succ (h : Heap) (l : Val) (n : Int) (fuel : Nat) :
    myLenLoop h l n (fuel + 1) =
      match l with
      | .ref p =>
          match h[p]? with
          | some (.cons _ d) => myLenLoop h d (n + 1) fuel
          | _ => .ok (.int n)
      | _ => .ok (.int n) := rfl

theorem myLenLoop_spec (h : Heap) (l : Val) (xs : List Val)
    (hL : IsList h l xs) :
    ∀ (n : Int) (extra : Nat),
      myLenLoop h l n (xs.length + extra + 1) =
        .ok (.int (n + (xs.length : Int))) := by
  induction hL with
  | nil =>
      intro n extra
      change myLenLoop h .nil n (extra + 1) = .ok (.int (n + 0))
      simp [myLenLoop, Val.nil]
  | @cons p a d rest hp hd ih =>
      intro n extra
      simp only [List.length_cons]
      have hfuel : (rest.length + 1) + extra + 1 = (rest.length + extra + 1) + 1 := by omega
      rw [hfuel, myLenLoop_succ]
      dsimp only
      rw [hp]
      dsimp only
      rw [ih (n + 1) extra]
      congr 1
      simp only [Val.int.injEq]
      push_cast
      omega

theorem myLenLift_spec (h : Heap) (l : Val) (xs : List Val) (hL : IsList h l xs) :
    myLenLift (xs.length + 1) h l = .ok (.int (xs.length : Int)) := by
  have h := myLenLoop_spec h l xs hL 0 0
  simpa [myLenLift] using h

theorem run_succ_running (fuel : Nat) (σ σ' : State)
    (h : Step.step σ = .running σ') :
    run (fuel + 1) σ = run fuel σ' := by
  show (match Step.step σ with
    | .finished o => o
    | .running σ'' => run fuel σ'') = run fuel σ'
  rw [h]

theorem run_succ_finished (fuel : Nat) (σ : State) (o : Outcome)
    (h : Step.step σ = .finished o) :
    run (fuel + 1) σ = o := by
  show (match Step.step σ with
    | .finished o' => o'
    | .running σ'' => run fuel σ'') = o
  rw [h]

theorem run_loop_cons (σ : State) (p : Ptr) (X d : Val) (n : Int)
    (hheap : σ.heap[p]? = some (.cons X d)) :
    ∀ k : Nat,
      run (8 + k) (loopState σ 1 #[.ref p, .int n]) =
        run k (loopState σ 1 #[d, .int (n + 1)]) := by
  intro k
  rw [show 8 + k = (7 + k) + 1 by omega,
    run_succ_running _ _ _ (step_pc1 σ (.ref p) n)]
  rw [show 7 + k = (6 + k) + 1 by omega,
    run_succ_running _ _ _ (step_pc2_cons σ p X d n hheap)]
  rw [show 6 + k = (5 + k) + 1 by omega,
    run_succ_running _ _ _ (step_pc3_cons σ p n)]
  rw [show 5 + k = (4 + k) + 1 by omega,
    run_succ_running _ _ _ (step_pc6 σ p n)]
  rw [show 4 + k = (3 + k) + 1 by omega,
    run_succ_running _ _ _ (step_pc7 σ p (n + 1))]
  rw [show 3 + k = (2 + k) + 1 by omega,
    run_succ_running _ _ _ (step_pc8 σ p X d (n + 1) hheap)]
  rw [show 2 + k = (1 + k) + 1 by omega,
    run_succ_running _ _ _ (step_pc9 σ p d (n + 1))]
  rw [show 1 + k = k + 1 by omega,
    run_succ_running k _ _ (step_pc11 σ d (n + 1))]

theorem run_loop_nil (σ : State) (n : Int) (k : Nat) :
    run (4 + k) (loopState σ 1 #[.nil, .int n]) =
      .ret (.int n)
        { heap := σ.heap, syms := σ.syms, frames := [],
          specpdl := σ.specpdl, evalDepth := σ.evalDepth, mode := .run,
          nextFrameId := σ.nextFrameId + 1 } := by
  rw [show 4 + k = (3 + k) + 1 by omega,
    run_succ_running _ _ _ (step_pc1 σ .nil n)]
  rw [show 3 + k = (2 + k) + 1 by omega,
    run_succ_running _ _ _ (step_pc2_nil σ n)]
  rw [show 2 + k = (1 + k) + 1 by omega,
    run_succ_running _ _ _ (step_pc3_nil σ n)]
  rw [show 1 + k = k + 1 by omega,
    run_succ_finished k _ _ (step_pc14 σ .nil n)]

theorem run_loop_proper (σ : State) (l : Val) (xs : List Val)
    (hL : IsList σ.heap l xs) :
    ∀ (n : Int) (k : Nat), ∃ finalState : State,
      run (8 * xs.length + 4 + k) (loopState σ 1 #[l, .int n]) =
        .ret (.int (n + (xs.length : Int))) finalState := by
  induction hL with
  | nil =>
      intro n k
      refine ⟨{ heap := σ.heap, syms := σ.syms, frames := [],
                specpdl := σ.specpdl, evalDepth := σ.evalDepth, mode := .run,
                nextFrameId := σ.nextFrameId + 1 }, ?_⟩
      simpa using run_loop_nil σ n k
  | @cons p a d rest hp hd ih =>
      intro n k
      simp only [List.length_cons]
      have hsplit : 8 * (rest.length + 1) + 4 + k =
          8 + (8 * rest.length + 4 + k) := by omega
      rw [hsplit]
      rw [run_loop_cons σ p a d n hp (8 * rest.length + 4 + k)]
      obtain ⟨st, hst⟩ := ih (n + 1) k
      refine ⟨st, ?_⟩
      rw [hst]
      congr 1
      simp only [Val.int.injEq]
      push_cast
      omega

theorem lift_ok (σ : State) (l : Val) (xs : List Val)
    (hL : IsList σ.heap l xs)
    (hD : σ.evalDepth + 1 ≤ defaultMaxEvalDepth) :
    run_bc_rel code [l] σ (.ok (.int (xs.length : Int))) := by
  refine ⟨8 * xs.length + 5, ?_⟩
  unfold run_bc
  simp only [startState_eq σ l hD]
  have hstep0 : run (8 * xs.length + 5) (loopState σ 0 #[l]) =
      run (8 * xs.length + 4) (loopState σ 1 #[l, .int 0]) := by
    rw [show 8 * xs.length + 5 = (8 * xs.length + 4) + 1 by omega]
    simp [run, step_pc0]
  rw [hstep0]
  obtain ⟨st, hst⟩ := run_loop_proper σ l xs hL 0 0
  rw [hst]
  simp [Outcome.toLResult]

end LeanElc.Examples.MyLen
