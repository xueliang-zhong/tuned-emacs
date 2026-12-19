import LeanElc.Semantics.Run

namespace LeanElc

/-- A minimal source-level Core expression: closed integer arithmetic with
unary/binary operations.  Variables and control forms can be added without
changing the compiler/semantics interface below. -/
inductive Core.Expr where
  | zero
  | var (i : Nat)
  | add1 (a : Core.Expr)
  | sub1 (a : Core.Expr)
  | neg (a : Core.Expr)
  | plus (a b : Core.Expr)
  | diff (a b : Core.Expr)
  | mult (a b : Core.Expr)
  | max (a b : Core.Expr)
  | min (a b : Core.Expr)
  | letBind (a b : Core.Expr)
  | ifZero (c t e : Core.Expr)
deriving Repr, DecidableEq

namespace Core

/-- Big-step semantics of the minimal Core expression language.  `env` is
top-first (de Bruijn index 0 is `env[0]`); `letBind` prepends a binding. -/
def Expr.eval (env : List Int) : Expr → Int
  | .zero => 0
  | .var i => env.getD i 0
  | .add1 a => eval env a + 1
  | .sub1 a => eval env a - 1
  | .neg a => -(eval env a)
  | .plus a b => eval env a + eval env b
  | .diff a b => eval env a - eval env b
  | .mult a b => eval env a * eval env b
  | .max a b => if eval env a ≥ eval env b then eval env a else eval env b
  | .min a b => if eval env a ≤ eval env b then eval env a else eval env b
  | .letBind a b => eval (eval env a :: env) b
  | .ifZero c t e => if eval env c == 0 then eval env t else eval env e

/-- Target stack-machine instruction subset used by the Core compiler. -/
inductive Op where
  | const0 | constNil | constT | add1 | sub1 | negate | plus | diff | mult | max | min | ret
deriving Repr, DecidableEq

namespace Op

def byte : Op → Nat
  | .const0 => 192 | .constNil => 193 | .constT => 194
  | .add1 => 84 | .sub1 => 83 | .negate => 91
  | .plus => 92 | .diff => 90 | .mult => 95 | .max => 93 | .min => 94
  | .ret => 135

def instr : Op → Instr
  | .const0 => .constant 0 | .constNil => .constant 1 | .constT => .constant 2
  | .add1 => .add1 | .sub1 => .sub1 | .negate => .negate
  | .plus => .plus | .diff => .diff | .mult => .mult | .max => .max | .min => .min
  | .ret => .ret

end Op

def passBytes (xs : List Nat) : ByteArray :=
  ByteArray.mk (xs.map UInt8.ofNat).toArray

/-- A code object for the Core subset.  Slot 0 is the integer zero; slots
1 and 2 are the canonical `nil` and `t` symbols used by truthiness tests. -/
def coreCode (n : Nat) (bytes : List Nat) : Code :=
  { args := { mandatory := n, rest := false, nonrest := n }
  , bytes := passBytes bytes
  , consts := #[.int 0, .sym 0, .sym 1]
  , maxdepth := 1024 }

/-- One-frame machine state for running a Core code body with `n` arguments. -/
def coreState (n : Nat) (bytes : List Nat) (σ : State) (pc : Nat) (st : Array Val) : State :=
  { heap := σ.heap, syms := σ.syms,
    frames := [{ code := coreCode n bytes, pc := pc, stack := st,
                 frameId := σ.nextFrameId, specBase := σ.specpdl.length }],
    specpdl := σ.specpdl, evalDepth := σ.evalDepth + 1,
    mode := .run, nextFrameId := σ.nextFrameId + 1 }

/-- Final state after returning from the single frame. -/
def coreFinalState (σ : State) : State :=
  { heap := σ.heap, syms := σ.syms, frames := [],
    specpdl := σ.specpdl, evalDepth := σ.evalDepth, mode := .run,
    nextFrameId := σ.nextFrameId + 1 }

/-- Decoding one generated Core instruction after an arbitrary byte prefix. -/
theorem decodeAt_append (n : Nat) (pre suf : List Nat) (op : Op) :
    Code.decodeAt (coreCode n (pre ++ op.byte :: suf)) pre.length =
      .ok (op.instr, pre.length + 1) := by
  cases op <;> unfold Code.decodeAt coreCode Op.byte Op.instr passBytes <;>
    simp [ByteArray.size]

/-- Generic stack-pop lemmas for one-pushed and two-pushed stacks. -/
@[simp] theorem popN_one_push (c : Code) (pc : Nat) (st : Array Val) (x : Val)
    (fid sb : Nat) (cl : Bool) (pm : ExecMode) :
    Step.popN { code := c, pc := pc, stack := st.push x, frameId := fid,
                specBase := sb, cleanup := cl, pausedMode := pm } 1 =
      some ([x], { code := c, pc := pc, stack := st, frameId := fid,
                   specBase := sb, cleanup := cl, pausedMode := pm }) := by
  unfold Step.popN
  simp [Array.toList_extract]

@[simp] theorem popN_two_push (c : Code) (pc : Nat) (st : Array Val) (a b : Val)
    (fid sb : Nat) (cl : Bool) (pm : ExecMode) :
    Step.popN { code := c, pc := pc, stack := (st.push a).push b, frameId := fid,
                specBase := sb, cleanup := cl, pausedMode := pm } 2 =
      some ([a, b], { code := c, pc := pc, stack := st, frameId := fid,
                      specBase := sb, cleanup := cl, pausedMode := pm }) := by
  unfold Step.popN
  simp [Array.toList_extract]
  have h : st.size + 1 + 1 - st.size = 2 := by omega
  rw [h]
  rfl

theorem coreCode_consts_size (n : Nat) (bytes : List Nat) :
    (coreCode n bytes).consts.size = 3 := rfl
theorem coreCode_consts_eq (n : Nat) (bytes : List Nat) :
    (coreCode n bytes).consts = #[.int 0, .sym 0, .sym 1] := rfl

theorem step_const0 (n : Nat) (pre suf : List Nat) (σ : State) (st : Array Val) :
    Step.step (coreState n (pre ++ Op.const0.byte :: suf) σ pre.length st) =
      .running (coreState n (pre ++ Op.const0.byte :: suf) σ (pre.length + 1)
        (st.push (.int 0))) := by
  simp [Step.step, coreState, Op.instr, decodeAt_append n, Step.execInstr, Step.setHead,
    Frame.push, coreCode_consts_size, coreCode_consts_eq]

theorem step_constNil (n : Nat) (pre suf : List Nat) (σ : State) (st : Array Val) :
    Step.step (coreState n (pre ++ Op.constNil.byte :: suf) σ pre.length st) =
      .running (coreState n (pre ++ Op.constNil.byte :: suf) σ (pre.length + 1)
        (st.push (.sym 0))) := by
  simp [Step.step, coreState, Op.instr, decodeAt_append n, Step.execInstr, Step.setHead,
    Frame.push, coreCode_consts_size, coreCode_consts_eq]

theorem step_constT (n : Nat) (pre suf : List Nat) (σ : State) (st : Array Val) :
    Step.step (coreState n (pre ++ Op.constT.byte :: suf) σ pre.length st) =
      .running (coreState n (pre ++ Op.constT.byte :: suf) σ (pre.length + 1)
        (st.push (.sym 1))) := by
  simp [Step.step, coreState, Op.instr, decodeAt_append n, Step.execInstr, Step.setHead,
    Frame.push, coreCode_consts_size, coreCode_consts_eq]

theorem step_add1 (n : Nat) (pre suf : List Nat) (σ : State) (st : Array Val) (x : Int) :
    Step.step (coreState n (pre ++ Op.add1.byte :: suf) σ pre.length (st.push (.int x))) =
      .running (coreState n (pre ++ Op.add1.byte :: suf) σ (pre.length + 1)
        (st.push (.int (x + 1)))) := by
  simp only [Step.step, coreState, Op.instr, decodeAt_append n, Step.execInstr, Step.execPrim1]
  simp only [popN_one_push]
  simp [Step.setHead, Step.applyPrimOutcome, Frame.push, Prim.primAdd1, Prim.value]

theorem step_sub1 (n : Nat) (pre suf : List Nat) (σ : State) (st : Array Val) (x : Int) :
    Step.step (coreState n (pre ++ Op.sub1.byte :: suf) σ pre.length (st.push (.int x))) =
      .running (coreState n (pre ++ Op.sub1.byte :: suf) σ (pre.length + 1)
        (st.push (.int (x - 1)))) := by
  simp only [Step.step, coreState, Op.instr, decodeAt_append n, Step.execInstr, Step.execPrim1]
  simp only [popN_one_push]
  simp [Step.setHead, Step.applyPrimOutcome, Frame.push, Prim.primSub1, Prim.value]

theorem step_negate (n : Nat) (pre suf : List Nat) (σ : State) (st : Array Val) (x : Int) :
    Step.step (coreState n (pre ++ Op.negate.byte :: suf) σ pre.length (st.push (.int x))) =
      .running (coreState n (pre ++ Op.negate.byte :: suf) σ (pre.length + 1)
        (st.push (.int (-x)))) := by
  simp only [Step.step, coreState, Op.instr, decodeAt_append n, Step.execInstr, Step.execPrim1]
  simp only [popN_one_push]
  simp [Step.setHead, Step.applyPrimOutcome, Frame.push, Prim.primNegate, Prim.value]

theorem step_plus (n : Nat) (pre suf : List Nat) (σ : State) (st : Array Val) (a b : Int) :
    Step.step (coreState n (pre ++ Op.plus.byte :: suf) σ pre.length
        ((st.push (.int a)).push (.int b))) =
      .running (coreState n (pre ++ Op.plus.byte :: suf) σ (pre.length + 1)
        (st.push (.int (a + b)))) := by
  simp only [Step.step, coreState, Op.instr, decodeAt_append n, Step.execInstr, Step.execPrim2]
  simp only [popN_two_push]
  simp [Step.setHead, Step.applyPrimOutcome, Frame.push, Prim.primPlus, Prim.primPlus.go, Prim.value]

theorem step_diff (n : Nat) (pre suf : List Nat) (σ : State) (st : Array Val) (a b : Int) :
    Step.step (coreState n (pre ++ Op.diff.byte :: suf) σ pre.length
        ((st.push (.int a)).push (.int b))) =
      .running (coreState n (pre ++ Op.diff.byte :: suf) σ (pre.length + 1)
        (st.push (.int (a - b)))) := by
  simp only [Step.step, coreState, Op.instr, decodeAt_append n, Step.execInstr, Step.execPrim2]
  simp only [popN_two_push]
  simp [Step.setHead, Step.applyPrimOutcome, Frame.push, Prim.primDiff, Prim.primDiff.go, Prim.value]

theorem step_mult (n : Nat) (pre suf : List Nat) (σ : State) (st : Array Val) (a b : Int) :
    Step.step (coreState n (pre ++ Op.mult.byte :: suf) σ pre.length
        ((st.push (.int a)).push (.int b))) =
      .running (coreState n (pre ++ Op.mult.byte :: suf) σ (pre.length + 1)
        (st.push (.int (a * b)))) := by
  simp only [Step.step, coreState, Op.instr, decodeAt_append n, Step.execInstr, Step.execPrim2]
  simp only [popN_two_push]
  simp [Step.setHead, Step.applyPrimOutcome, Frame.push, Prim.primMult, Prim.primMult.go, Prim.value]

theorem step_max (n : Nat) (pre suf : List Nat) (σ : State) (st : Array Val) (a b : Int) :
    Step.step (coreState n (pre ++ Op.max.byte :: suf) σ pre.length
        ((st.push (.int a)).push (.int b))) =
      .running (coreState n (pre ++ Op.max.byte :: suf) σ (pre.length + 1)
        (st.push (.int (if a ≥ b then a else b)))) := by
  simp only [Step.step, coreState, Op.instr, decodeAt_append n, Step.execInstr, Step.execPrim2]
  simp only [popN_two_push]
  simp [Step.setHead, Step.applyPrimOutcome, Frame.push, Prim.primMax, Prim.value]

theorem step_min (n : Nat) (pre suf : List Nat) (σ : State) (st : Array Val) (a b : Int) :
    Step.step (coreState n (pre ++ Op.min.byte :: suf) σ pre.length
        ((st.push (.int a)).push (.int b))) =
      .running (coreState n (pre ++ Op.min.byte :: suf) σ (pre.length + 1)
        (st.push (.int (if a ≤ b then a else b)))) := by
  simp only [Step.step, coreState, Op.instr, decodeAt_append n, Step.execInstr, Step.execPrim2]
  simp only [popN_two_push]
  simp [Step.setHead, Step.applyPrimOutcome, Frame.push, Prim.primMin, Prim.value]

theorem step_ret_val (n : Nat) (pre suf : List Nat) (σ : State) (st : Array Val) (v : Val) :
    Step.step (coreState n (pre ++ Op.ret.byte :: suf) σ pre.length (st.push v)) =
      .finished (.ret v (coreFinalState σ)) := by
  simp [Step.step, coreState, Op.instr, decodeAt_append n, Step.execInstr, Step.setHead,
    Frame.pop?, Array.back?_push, coreFinalState]

theorem step_ret (n : Nat) (pre suf : List Nat) (σ : State) (st : Array Val) (x : Int) :
    Step.step (coreState n (pre ++ Op.ret.byte :: suf) σ pre.length (st.push (.int x))) =
      .finished (.ret (.int x) (coreFinalState σ)) := by
  simpa using step_ret_val n pre suf σ st (.int x)


/-- Helpers for the variable-length instruction encodings. -/
def u16Bytes (n : Nat) : List Nat := [n % 256, n / 256]

theorem enc_u16 (n : Nat) (h : n < 65536) :
    n % 256 + (n / 256 % 256) * 256 = n := by
  have hdiv : n / 256 < 256 := Nat.div_lt_of_lt_mul (by omega)
  have hmod : n / 256 % 256 = n / 256 := Nat.mod_eq_of_lt hdiv
  rw [hmod, Nat.mul_comm, Nat.mod_add_div]

theorem decode_stackRef_u8 (n : Nat) (pre suf : List Nat) (d : Nat) (hd : d < 256) :
    Code.decodeAt (coreCode n (pre ++ (6 :: d :: suf))) pre.length =
      .ok (.stackRef d, pre.length + 2) := by
  unfold Code.decodeAt Code.readU8 Code.byte? coreCode passBytes
  simp [ByteArray.size, Nat.mod_eq_of_lt hd]

theorem decode_stackSet1 (n : Nat) (pre suf : List Nat) :
    Code.decodeAt (coreCode n (pre ++ (178 :: 1 :: suf))) pre.length =
      .ok (.stackSet 1, pre.length + 2) := by
  unfold Code.decodeAt Code.readU8 Code.byte? coreCode passBytes
  simp [ByteArray.size]

theorem decode_numEq (n : Nat) (pre suf : List Nat) :
    Code.decodeAt (coreCode n (pre ++ (85 :: suf))) pre.length =
      .ok (.numEq, pre.length + 1) := by
  unfold Code.decodeAt Code.readU8 Code.byte? coreCode passBytes
  simp [ByteArray.size]

theorem decode_gotoIfNil_u16 (n : Nat) (pre suf : List Nat) (target : Nat)
    (ht : target < 65536) :
    Code.decodeAt (coreCode n (pre ++ (131 :: target % 256 :: target / 256 :: suf))) pre.length =
      .ok (.gotoIfNil target, pre.length + 3) := by
  unfold Code.decodeAt Code.readU16 Code.byte? coreCode passBytes
  simp [ByteArray.size, Nat.add_assoc, enc_u16 target ht]

theorem decode_goto_u16 (n : Nat) (pre suf : List Nat) (target : Nat)
    (ht : target < 65536) :
    Code.decodeAt (coreCode n (pre ++ (130 :: target % 256 :: target / 256 :: suf))) pre.length =
      .ok (.goto target, pre.length + 3) := by
  unfold Code.decodeAt Code.readU16 Code.byte? coreCode passBytes
  simp [ByteArray.size, Nat.add_assoc, enc_u16 target ht]

theorem step_stackRef_u8 (n : Nat) (pre suf : List Nat) (σ : State)
    (st : Array Val) (d : Nat) (x : Val) (hd : d < 256) (hsize : d < st.size)
    (hget : st[st.size - 1 - d]! = x) :
    Step.step (coreState n (pre ++ (6 :: d :: suf)) σ pre.length st) =
      .running (coreState n (pre ++ (6 :: d :: suf)) σ (pre.length + 2) (st.push x)) := by
  simp [Step.step, decode_stackRef_u8 n pre suf d hd, Step.execInstr, coreState,
    Frame.ref?, hsize, hget, Step.setHead, Frame.push]

theorem stackSet1_pop_push (st : Array Val) (a b : Val) :
    (((st.push a).push b).setIfInBounds st.size b).pop = st.push b := by
  apply Array.toList_inj.mp
  simp [Array.toList_setIfInBounds, Array.toList_pop, Array.toList_push]

theorem step_stackSet1 (n : Nat) (pre suf : List Nat) (σ : State)
    (st : Array Val) (a b : Val) :
    Step.step (coreState n (pre ++ (178 :: 1 :: suf)) σ pre.length ((st.push a).push b)) =
      .running (coreState n (pre ++ (178 :: 1 :: suf)) σ (pre.length + 2) (st.push b)) := by
  simp [Step.step, decode_stackSet1 n pre suf, Step.execInstr, coreState,
    Step.setHead, stackSet1_pop_push]

theorem step_numEq (n : Nat) (pre suf : List Nat) (σ : State) (st : Array Val) (a b : Int) :
    Step.step (coreState n (pre ++ (85 :: suf)) σ pre.length
        ((st.push (.int a)).push (.int b))) =
      .running (coreState n (pre ++ (85 :: suf)) σ (pre.length + 1)
        (st.push (if a == b then Val.t else Val.nil))) := by
  simp only [Step.step, coreState, decode_numEq, Step.execInstr, Step.execPrim2]
  simp only [popN_two_push]
  simp [Step.setHead, Step.applyPrimOutcome, Frame.push, Prim.primNumEq, Prim.value]

theorem step_goto (n : Nat) (pre suf : List Nat) (σ : State) (st : Array Val)
    (target : Nat) (ht : target < 65536) :
    Step.step (coreState n (pre ++ (130 :: target % 256 :: target / 256 :: suf))
        σ pre.length st) =
      .running (coreState n (pre ++ (130 :: target % 256 :: target / 256 :: suf))
        σ target st) := by
  simp [Step.step, decode_goto_u16 n pre suf target ht, coreState,
    Step.execInstr, Step.setHead]

theorem step_gotoIfNil (n : Nat) (pre suf : List Nat) (σ : State) (st : Array Val)
    (x : Val) (target : Nat) (ht : target < 65536) :
    Step.step (coreState n (pre ++ (131 :: target % 256 :: target / 256 :: suf))
        σ pre.length (st.push x)) =
      if x.isNil then
        .running (coreState n (pre ++ (131 :: target % 256 :: target / 256 :: suf))
          σ target st)
      else
        .running (coreState n (pre ++ (131 :: target % 256 :: target / 256 :: suf))
          σ (pre.length + 3) st) := by
  cases h : x.isNil <;>
    simp [Step.step, decode_gotoIfNil_u16 n pre suf target ht, coreState,
      Step.execInstr, Frame.pop?, Array.back?_push, Array.pop_push,
      Step.setHead, h]

theorem getElem!_eq_of_getElem?_some {α : Type} [Inhabited α]
    (arr : Array α) (i : Nat) (x : α) (h : arr[i]? = some x) : arr[i]! = x := by
  by_cases hi : i < arr.size
  · rw [getElem!_pos arr i hi]
    have hsome := Array.getElem?_eq_getElem hi
    rw [hsome] at h
    exact Option.some.inj h
  · have hnone := Array.getElem?_eq_none (Nat.le_of_not_gt hi)
    rw [hnone] at h
    cases h

/-- Lexical stack environment: for each de Bruijn variable `i`, `locals[i]`
is its stack-ref offset from the current stack top. -/
def LocalsMatch (st : Array Val) (locals : List Nat) (env : List Int) : Prop :=
  locals.length = env.length ∧
    ∀ i (hi : i < env.length),
      ∃ d, locals[i]? = some d ∧ d < st.size ∧
        st[st.size - 1 - d]? = some (.int (env.getD i 0))

theorem LocalsMatch.push {st : Array Val} {locals : List Nat} {env : List Int}
    {x : Int} (h : LocalsMatch st locals env) :
    LocalsMatch (st.push (.int x)) (locals.map (fun d => d + 1)) env := by
  rcases h with ⟨hlen, hget⟩
  constructor
  · simp [hlen]
  · intro i hi
    obtain ⟨d, hlook, hdlt, hval⟩ := hget i hi
    have hlook' : (locals.map (fun d => d + 1))[i]? = some (d + 1) := by
      rw [List.getElem?_map, hlook]
      rfl
    refine ⟨d + 1, hlook', by simp [hdlt], ?_⟩
    have hidx : (st.push (.int x)).size - 1 - (d + 1) = st.size - 1 - d := by
      simp
      omega
    rw [hidx]
    rw [Array.getElem?_push]
    have hjne : st.size - 1 - d ≠ st.size := by omega
    simp [hjne, hval]

theorem LocalsMatch.bind {st : Array Val} {locals : List Nat} {env : List Int}
    {v : Int} (h : LocalsMatch st locals env) :
    LocalsMatch (st.push (.int v)) (0 :: locals.map (fun d => d + 1)) (v :: env) := by
  rcases h with ⟨hlen, hget⟩
  constructor
  · simp [hlen]
  · intro i hi
    cases i with
    | zero =>
        refine ⟨0, by simp, by simp, ?_⟩
        simp [Array.getElem?_push]
    | succ j =>
        have hj : j < env.length := by simpa using hi
        obtain ⟨d, hlook, hdlt, hval⟩ := hget j hj
        have hlook' : (0 :: locals.map (fun d => d + 1))[j + 1]? = some (d + 1) := by
          simp [List.getElem?_map, hlook]
        refine ⟨d + 1, hlook', by simp [hdlt], ?_⟩
        have hidx : (st.push (.int v)).size - 1 - (d + 1) = st.size - 1 - d := by
          simp
          omega
        rw [hidx]
        rw [Array.getElem?_push]
        have hjne : st.size - 1 - d ≠ st.size := by omega
        simp [hjne, hval]

theorem run_succ_running (fuel : Nat) (σ σ' : State)
    (h : Step.step σ = .running σ') : run (fuel + 1) σ = run fuel σ' := by
  show (match Step.step σ with | .finished o => o | .running σ'' => run fuel σ'') = run fuel σ'
  rw [h]

theorem run_succ_finished (fuel : Nat) (σ : State) (o : Outcome)
    (h : Step.step σ = .finished o) : run (fuel + 1) σ = o := by
  show (match Step.step σ with | .finished o' => o' | .running σ'' => run fuel σ'') = o
  rw [h]

/-- `Reaches n σ σ'` means that any fuel budget can be split after exactly
`n` machine transitions, ending in `σ'` with fuel to spare. -/
def Reaches (n : Nat) (σ σ' : State) : Prop :=
  ∀ k : Nat, run (n + k) σ = run k σ'

theorem reaches_refl (σ : State) : Reaches 0 σ σ := by
  intro k
  rw [Nat.zero_add]

theorem reaches_running_one {σ σ' : State} (h : Step.step σ = .running σ') :
    Reaches 1 σ σ' := by
  intro k
  rw [show 1 + k = k + 1 by omega]
  exact run_succ_running k σ σ' h

theorem reaches_trans {n m : Nat} {σ σ' σ'' : State}
    (h1 : Reaches n σ σ') (h2 : Reaches m σ' σ'') : Reaches (n + m) σ σ'' := by
  intro k
  rw [show n + m + k = n + (m + k) by omega, h1 (m + k), h2 k]

theorem run_of_reaches_finished {n : Nat} {σ σ' : State} {o : Outcome}
    (h : Reaches n σ σ') (hf : Step.step σ' = .finished o) : run (n + 1) σ = o := by
  have h1 := h 1
  rw [h1]
  simpa using run_succ_finished 0 σ' o hf


/-- Compile a Core expression to raw bytecode.  `base` is the absolute PC at
which the emitted bytes will start (needed for jump targets), and `locals`
maps de Bruijn indices to stack-ref offsets from the current stack top.
Returns `none` when a stack-ref operand exceeds u8 or a jump target exceeds
u16. -/
def compileExpr (base : Nat) (locals : List Nat) : Expr → Option (List Nat)
  | .zero => some [192]
  | .var i =>
      match locals[i]? with
      | some d => if d < 256 then some [6, d] else none
      | none => none
  | .add1 a =>
      match compileExpr base locals a with
      | some ca => some (ca ++ [84])
      | none => none
  | .sub1 a =>
      match compileExpr base locals a with
      | some ca => some (ca ++ [83])
      | none => none
  | .neg a =>
      match compileExpr base locals a with
      | some ca => some (ca ++ [91])
      | none => none
  | .plus a b =>
      match compileExpr base locals a with
      | none => none
      | some ca =>
          match compileExpr (base + ca.length) (locals.map (fun d => d + 1)) b with
          | none => none
          | some cb => some (ca ++ (cb ++ [92]))
  | .diff a b =>
      match compileExpr base locals a with
      | none => none
      | some ca =>
          match compileExpr (base + ca.length) (locals.map (fun d => d + 1)) b with
          | none => none
          | some cb => some (ca ++ (cb ++ [90]))
  | .mult a b =>
      match compileExpr base locals a with
      | none => none
      | some ca =>
          match compileExpr (base + ca.length) (locals.map (fun d => d + 1)) b with
          | none => none
          | some cb => some (ca ++ (cb ++ [95]))
  | .max a b =>
      match compileExpr base locals a with
      | none => none
      | some ca =>
          match compileExpr (base + ca.length) (locals.map (fun d => d + 1)) b with
          | none => none
          | some cb => some (ca ++ (cb ++ [93]))
  | .min a b =>
      match compileExpr base locals a with
      | none => none
      | some ca =>
          match compileExpr (base + ca.length) (locals.map (fun d => d + 1)) b with
          | none => none
          | some cb => some (ca ++ (cb ++ [94]))
  | .letBind a b =>
      match compileExpr base locals a with
      | none => none
      | some ca =>
          match compileExpr (base + ca.length)
              (0 :: locals.map (fun d => d + 1)) b with
          | none => none
          | some cb => some (ca ++ (cb ++ [178, 1]))
  | .ifZero c t e =>
      match compileExpr base locals c with
      | none => none
      | some cc =>
          let cond := cc ++ [192, 85]
          let ifPos := base + cond.length
          match compileExpr (ifPos + 3) locals t with
          | none => none
          | some tb =>
              let jumpPos := ifPos + 3 + tb.length
              match compileExpr (jumpPos + 3) locals e with
              | none => none
              | some eb =>
                  let elseTarget := jumpPos + 3
                  let endTarget := elseTarget + eb.length
                  if elseTarget < 65536 && endTarget < 65536 then
                    some (cond ++ (131 :: elseTarget % 256 :: elseTarget / 256 ::
                      tb ++ (130 :: endTarget % 256 :: endTarget / 256 :: eb)))
                  else none

/-- Compile a Core expression for `n` top-first environment values into a
complete bytecode object. -/
def compileProgram (n : Nat) (e : Expr) : Option Code :=
  match compileExpr 0 (List.range n) e with
  | some bytes => some (coreCode n (bytes ++ [135]))
  | none => none

theorem reaches_compile (e : Expr) :
    ∀ (n : Nat) (pre post : List Nat) (locals : List Nat) (env : List Int)
      (σ : State) (st : Array Val) (bytes : List Nat),
      LocalsMatch st locals env →
      compileExpr pre.length locals e = some bytes →
      ∃ steps, Reaches steps
        (coreState n (pre ++ (bytes ++ post)) σ pre.length st)
        (coreState n (pre ++ (bytes ++ post)) σ
          (pre.length + bytes.length) (st.push (.int (e.eval env)))) := by
  induction e with
  | zero =>
      intro n pre post locals env σ st bytes hlocals hcomp
      simp only [compileExpr, Option.some.injEq] at hcomp
      subst hcomp
      refine ⟨1, ?_⟩
      have hs := step_const0 n pre post σ st
      simpa [Expr.eval, Op.byte] using reaches_running_one hs
  | var i =>
      intro n pre post locals env σ st bytes hlocals hcomp
      unfold compileExpr at hcomp
      cases hlook : locals[i]? with
      | none => simp [hlook] at hcomp
      | some d =>
          by_cases hd : d < 256
          · simp only [hlook, hd, ite_true, Option.some.injEq] at hcomp
            subst hcomp
            have hiL : i < locals.length := by
              by_cases h : i < locals.length
              · exact h
              · rw [List.getElem?_eq_none (Nat.le_of_not_gt h)] at hlook
                cases hlook
            have hlen : locals.length = env.length := hlocals.1
            have hiE : i < env.length := by omega
            obtain ⟨d', hlook', hd'lt, hval'⟩ := hlocals.2 i hiE
            rw [hlook] at hlook'
            have hdd : d = d' := Option.some.inj hlook'
            subst hdd
            have hget := getElem!_eq_of_getElem?_some st (st.size - 1 - d)
              (.int (env.getD i 0)) hval'
            have hs := step_stackRef_u8 n pre post σ st d (.int (env.getD i 0))
              hd hd'lt hget
            refine ⟨1, ?_⟩
            simpa [Expr.eval] using reaches_running_one hs
          · simp [hlook, hd] at hcomp
  | add1 a ih =>
      intro n pre post locals env σ st bytes hlocals hcomp
      simp only [compileExpr] at hcomp
      cases hca : compileExpr pre.length locals a with
      | none => simp [hca] at hcomp
      | some ca =>
          simp only [hca, Option.some.injEq] at hcomp
          subst hcomp
          rcases ih n pre ([84] ++ post) locals env σ st ca hlocals hca with
            ⟨sA, hA⟩
          have hA' : Reaches sA
              (coreState n (pre ++ ((ca ++ [84]) ++ post)) σ pre.length st)
              (coreState n (pre ++ ((ca ++ [84]) ++ post)) σ
                (pre.length + ca.length) (st.push (.int (a.eval env)))) := by
            simpa [List.append_assoc] using hA
          have hs := step_add1 n (pre ++ ca) post σ st (a.eval env)
          have hs' : Step.step
              (coreState n (pre ++ ((ca ++ [84]) ++ post)) σ
                (pre.length + ca.length) (st.push (.int (a.eval env)))) =
              .running (coreState n (pre ++ ((ca ++ [84]) ++ post)) σ
                (pre.length + ca.length + 1)
                (st.push (.int (a.eval env + 1)))) := by
            simpa [List.append_assoc, List.length_append, Nat.add_assoc, Op.byte] using hs
          refine ⟨sA + 1, ?_⟩
          have ht := reaches_trans hA' (reaches_running_one hs')
          simpa [Expr.eval, List.append_assoc, List.length_append, Nat.add_assoc] using ht
  | sub1 a ih =>
      intro n pre post locals env σ st bytes hlocals hcomp
      simp only [compileExpr] at hcomp
      cases hca : compileExpr pre.length locals a with
      | none => simp [hca] at hcomp
      | some ca =>
          simp only [hca, Option.some.injEq] at hcomp
          subst hcomp
          rcases ih n pre ([83] ++ post) locals env σ st ca hlocals hca with
            ⟨sA, hA⟩
          have hA' : Reaches sA
              (coreState n (pre ++ ((ca ++ [83]) ++ post)) σ pre.length st)
              (coreState n (pre ++ ((ca ++ [83]) ++ post)) σ
                (pre.length + ca.length) (st.push (.int (a.eval env)))) := by
            simpa [List.append_assoc] using hA
          have hs := step_sub1 n (pre ++ ca) post σ st (a.eval env)
          have hs' : Step.step
              (coreState n (pre ++ ((ca ++ [83]) ++ post)) σ
                (pre.length + ca.length) (st.push (.int (a.eval env)))) =
              .running (coreState n (pre ++ ((ca ++ [83]) ++ post)) σ
                (pre.length + ca.length + 1)
                (st.push (.int (a.eval env - 1)))) := by
            simpa [List.append_assoc, List.length_append, Nat.add_assoc, Op.byte] using hs
          refine ⟨sA + 1, ?_⟩
          have ht := reaches_trans hA' (reaches_running_one hs')
          simpa [Expr.eval, List.append_assoc, List.length_append, Nat.add_assoc] using ht
  | neg a ih =>
      intro n pre post locals env σ st bytes hlocals hcomp
      simp only [compileExpr] at hcomp
      cases hca : compileExpr pre.length locals a with
      | none => simp [hca] at hcomp
      | some ca =>
          simp only [hca, Option.some.injEq] at hcomp
          subst hcomp
          rcases ih n pre ([91] ++ post) locals env σ st ca hlocals hca with
            ⟨sA, hA⟩
          have hA' : Reaches sA
              (coreState n (pre ++ ((ca ++ [91]) ++ post)) σ pre.length st)
              (coreState n (pre ++ ((ca ++ [91]) ++ post)) σ
                (pre.length + ca.length) (st.push (.int (a.eval env)))) := by
            simpa [List.append_assoc] using hA
          have hs := step_negate n (pre ++ ca) post σ st (a.eval env)
          have hs' : Step.step
              (coreState n (pre ++ ((ca ++ [91]) ++ post)) σ
                (pre.length + ca.length) (st.push (.int (a.eval env)))) =
              .running (coreState n (pre ++ ((ca ++ [91]) ++ post)) σ
                (pre.length + ca.length + 1)
                (st.push (.int (-a.eval env)))) := by
            simpa [List.append_assoc, List.length_append, Nat.add_assoc, Op.byte] using hs
          refine ⟨sA + 1, ?_⟩
          have ht := reaches_trans hA' (reaches_running_one hs')
          simpa [Expr.eval, List.append_assoc, List.length_append, Nat.add_assoc] using ht

  | plus a b ihA ihB =>
      intro n pre post locals env σ st bytes hlocals hcomp
      simp only [compileExpr] at hcomp
      cases hca : compileExpr pre.length locals a with
      | none => simp [hca] at hcomp
      | some ca =>
          cases hcb : compileExpr (pre.length + ca.length) (locals.map (fun d => d + 1)) b with
          | none => simp [hca, hcb] at hcomp
          | some cb =>
              simp only [hca, hcb, Option.some.injEq] at hcomp
              subst hcomp
              rcases ihA n pre ((cb ++ [92]) ++ post) locals env σ st ca hlocals hca with
                ⟨sA, hA⟩
              have hA' : Reaches sA
                  (coreState n (pre ++ ((ca ++ (cb ++ [92])) ++ post)) σ pre.length st)
                  (coreState n (pre ++ ((ca ++ (cb ++ [92])) ++ post)) σ
                    (pre.length + ca.length) (st.push (.int (a.eval env)))) := by
                simpa [List.append_assoc] using hA
              have hcb' : compileExpr (pre ++ ca).length
                  (locals.map (fun d => d + 1)) b = some cb := by
                simpa [List.length_append] using hcb
              rcases ihB n (pre ++ ca) ([92] ++ post)
                  (locals.map (fun d => d + 1)) env σ
                  (st.push (.int (a.eval env))) cb (LocalsMatch.push hlocals) hcb' with
                ⟨sB, hB⟩
              have hB' : Reaches sB
                  (coreState n (pre ++ ((ca ++ (cb ++ [92])) ++ post)) σ
                    (pre.length + ca.length) (st.push (.int (a.eval env))))
                  (coreState n (pre ++ ((ca ++ (cb ++ [92])) ++ post)) σ
                    (pre.length + ca.length + cb.length)
                    ((st.push (.int (a.eval env))).push (.int (b.eval env)))) := by
                simpa [List.append_assoc, List.length_append, Nat.add_assoc] using hB
              have hAB : Reaches (sA + sB)
                  (coreState n (pre ++ ((ca ++ (cb ++ [92])) ++ post)) σ pre.length st)
                  (coreState n (pre ++ ((ca ++ (cb ++ [92])) ++ post)) σ
                    (pre.length + ca.length + cb.length)
                    ((st.push (.int (a.eval env))).push (.int (b.eval env)))) :=
                reaches_trans hA' hB'
              have hs := step_plus n (pre ++ (ca ++ cb)) post σ st
                (a.eval env) (b.eval env)
              have hs' : Step.step
                  (coreState n (pre ++ ((ca ++ (cb ++ [92])) ++ post)) σ
                    (pre.length + ca.length + cb.length)
                    ((st.push (.int (a.eval env))).push (.int (b.eval env)))) =
                  .running (coreState n (pre ++ ((ca ++ (cb ++ [92])) ++ post)) σ
                    (pre.length + ca.length + cb.length + 1)
                    (st.push (.int (a.eval env + b.eval env)))) := by
                simpa [List.append_assoc, List.length_append, Nat.add_assoc, Op.byte] using hs
              refine ⟨sA + sB + 1, ?_⟩
              have htot := reaches_trans hAB (reaches_running_one hs')
              simpa [Expr.eval, List.append_assoc, List.length_append, Nat.add_assoc] using htot

  | diff a b ihA ihB =>
      intro n pre post locals env σ st bytes hlocals hcomp
      simp only [compileExpr] at hcomp
      cases hca : compileExpr pre.length locals a with
      | none => simp [hca] at hcomp
      | some ca =>
          cases hcb : compileExpr (pre.length + ca.length) (locals.map (fun d => d + 1)) b with
          | none => simp [hca, hcb] at hcomp
          | some cb =>
              simp only [hca, hcb, Option.some.injEq] at hcomp
              subst hcomp
              rcases ihA n pre ((cb ++ [90]) ++ post) locals env σ st ca hlocals hca with
                ⟨sA, hA⟩
              have hA' : Reaches sA
                  (coreState n (pre ++ ((ca ++ (cb ++ [90])) ++ post)) σ pre.length st)
                  (coreState n (pre ++ ((ca ++ (cb ++ [90])) ++ post)) σ
                    (pre.length + ca.length) (st.push (.int (a.eval env)))) := by
                simpa [List.append_assoc] using hA
              have hcb' : compileExpr (pre ++ ca).length
                  (locals.map (fun d => d + 1)) b = some cb := by
                simpa [List.length_append] using hcb
              rcases ihB n (pre ++ ca) ([90] ++ post)
                  (locals.map (fun d => d + 1)) env σ
                  (st.push (.int (a.eval env))) cb (LocalsMatch.push hlocals) hcb' with
                ⟨sB, hB⟩
              have hB' : Reaches sB
                  (coreState n (pre ++ ((ca ++ (cb ++ [90])) ++ post)) σ
                    (pre.length + ca.length) (st.push (.int (a.eval env))))
                  (coreState n (pre ++ ((ca ++ (cb ++ [90])) ++ post)) σ
                    (pre.length + ca.length + cb.length)
                    ((st.push (.int (a.eval env))).push (.int (b.eval env)))) := by
                simpa [List.append_assoc, List.length_append, Nat.add_assoc] using hB
              have hAB : Reaches (sA + sB)
                  (coreState n (pre ++ ((ca ++ (cb ++ [90])) ++ post)) σ pre.length st)
                  (coreState n (pre ++ ((ca ++ (cb ++ [90])) ++ post)) σ
                    (pre.length + ca.length + cb.length)
                    ((st.push (.int (a.eval env))).push (.int (b.eval env)))) :=
                reaches_trans hA' hB'
              have hs := step_diff n (pre ++ (ca ++ cb)) post σ st
                (a.eval env) (b.eval env)
              have hs' : Step.step
                  (coreState n (pre ++ ((ca ++ (cb ++ [90])) ++ post)) σ
                    (pre.length + ca.length + cb.length)
                    ((st.push (.int (a.eval env))).push (.int (b.eval env)))) =
                  .running (coreState n (pre ++ ((ca ++ (cb ++ [90])) ++ post)) σ
                    (pre.length + ca.length + cb.length + 1)
                    (st.push (.int (a.eval env - b.eval env)))) := by
                simpa [List.append_assoc, List.length_append, Nat.add_assoc, Op.byte] using hs
              refine ⟨sA + sB + 1, ?_⟩
              have htot := reaches_trans hAB (reaches_running_one hs')
              simpa [Expr.eval, List.append_assoc, List.length_append, Nat.add_assoc] using htot

  | mult a b ihA ihB =>
      intro n pre post locals env σ st bytes hlocals hcomp
      simp only [compileExpr] at hcomp
      cases hca : compileExpr pre.length locals a with
      | none => simp [hca] at hcomp
      | some ca =>
          cases hcb : compileExpr (pre.length + ca.length) (locals.map (fun d => d + 1)) b with
          | none => simp [hca, hcb] at hcomp
          | some cb =>
              simp only [hca, hcb, Option.some.injEq] at hcomp
              subst hcomp
              rcases ihA n pre ((cb ++ [95]) ++ post) locals env σ st ca hlocals hca with
                ⟨sA, hA⟩
              have hA' : Reaches sA
                  (coreState n (pre ++ ((ca ++ (cb ++ [95])) ++ post)) σ pre.length st)
                  (coreState n (pre ++ ((ca ++ (cb ++ [95])) ++ post)) σ
                    (pre.length + ca.length) (st.push (.int (a.eval env)))) := by
                simpa [List.append_assoc] using hA
              have hcb' : compileExpr (pre ++ ca).length
                  (locals.map (fun d => d + 1)) b = some cb := by
                simpa [List.length_append] using hcb
              rcases ihB n (pre ++ ca) ([95] ++ post)
                  (locals.map (fun d => d + 1)) env σ
                  (st.push (.int (a.eval env))) cb (LocalsMatch.push hlocals) hcb' with
                ⟨sB, hB⟩
              have hB' : Reaches sB
                  (coreState n (pre ++ ((ca ++ (cb ++ [95])) ++ post)) σ
                    (pre.length + ca.length) (st.push (.int (a.eval env))))
                  (coreState n (pre ++ ((ca ++ (cb ++ [95])) ++ post)) σ
                    (pre.length + ca.length + cb.length)
                    ((st.push (.int (a.eval env))).push (.int (b.eval env)))) := by
                simpa [List.append_assoc, List.length_append, Nat.add_assoc] using hB
              have hAB : Reaches (sA + sB)
                  (coreState n (pre ++ ((ca ++ (cb ++ [95])) ++ post)) σ pre.length st)
                  (coreState n (pre ++ ((ca ++ (cb ++ [95])) ++ post)) σ
                    (pre.length + ca.length + cb.length)
                    ((st.push (.int (a.eval env))).push (.int (b.eval env)))) :=
                reaches_trans hA' hB'
              have hs := step_mult n (pre ++ (ca ++ cb)) post σ st
                (a.eval env) (b.eval env)
              have hs' : Step.step
                  (coreState n (pre ++ ((ca ++ (cb ++ [95])) ++ post)) σ
                    (pre.length + ca.length + cb.length)
                    ((st.push (.int (a.eval env))).push (.int (b.eval env)))) =
                  .running (coreState n (pre ++ ((ca ++ (cb ++ [95])) ++ post)) σ
                    (pre.length + ca.length + cb.length + 1)
                    (st.push (.int (a.eval env * b.eval env)))) := by
                simpa [List.append_assoc, List.length_append, Nat.add_assoc, Op.byte] using hs
              refine ⟨sA + sB + 1, ?_⟩
              have htot := reaches_trans hAB (reaches_running_one hs')
              simpa [Expr.eval, List.append_assoc, List.length_append, Nat.add_assoc] using htot

  | max a b ihA ihB =>
      intro n pre post locals env σ st bytes hlocals hcomp
      simp only [compileExpr] at hcomp
      cases hca : compileExpr pre.length locals a with
      | none => simp [hca] at hcomp
      | some ca =>
          cases hcb : compileExpr (pre.length + ca.length) (locals.map (fun d => d + 1)) b with
          | none => simp [hca, hcb] at hcomp
          | some cb =>
              simp only [hca, hcb, Option.some.injEq] at hcomp
              subst hcomp
              rcases ihA n pre ((cb ++ [93]) ++ post) locals env σ st ca hlocals hca with
                ⟨sA, hA⟩
              have hA' : Reaches sA
                  (coreState n (pre ++ ((ca ++ (cb ++ [93])) ++ post)) σ pre.length st)
                  (coreState n (pre ++ ((ca ++ (cb ++ [93])) ++ post)) σ
                    (pre.length + ca.length) (st.push (.int (a.eval env)))) := by
                simpa [List.append_assoc] using hA
              have hcb' : compileExpr (pre ++ ca).length
                  (locals.map (fun d => d + 1)) b = some cb := by
                simpa [List.length_append] using hcb
              rcases ihB n (pre ++ ca) ([93] ++ post)
                  (locals.map (fun d => d + 1)) env σ
                  (st.push (.int (a.eval env))) cb (LocalsMatch.push hlocals) hcb' with
                ⟨sB, hB⟩
              have hB' : Reaches sB
                  (coreState n (pre ++ ((ca ++ (cb ++ [93])) ++ post)) σ
                    (pre.length + ca.length) (st.push (.int (a.eval env))))
                  (coreState n (pre ++ ((ca ++ (cb ++ [93])) ++ post)) σ
                    (pre.length + ca.length + cb.length)
                    ((st.push (.int (a.eval env))).push (.int (b.eval env)))) := by
                simpa [List.append_assoc, List.length_append, Nat.add_assoc] using hB
              have hAB : Reaches (sA + sB)
                  (coreState n (pre ++ ((ca ++ (cb ++ [93])) ++ post)) σ pre.length st)
                  (coreState n (pre ++ ((ca ++ (cb ++ [93])) ++ post)) σ
                    (pre.length + ca.length + cb.length)
                    ((st.push (.int (a.eval env))).push (.int (b.eval env)))) :=
                reaches_trans hA' hB'
              have hs := step_max n (pre ++ (ca ++ cb)) post σ st
                (a.eval env) (b.eval env)
              have hs' : Step.step
                  (coreState n (pre ++ ((ca ++ (cb ++ [93])) ++ post)) σ
                    (pre.length + ca.length + cb.length)
                    ((st.push (.int (a.eval env))).push (.int (b.eval env)))) =
                  .running (coreState n (pre ++ ((ca ++ (cb ++ [93])) ++ post)) σ
                    (pre.length + ca.length + cb.length + 1)
                    (st.push (.int (if a.eval env ≥ b.eval env then a.eval env else b.eval env)))) := by
                simpa [List.append_assoc, List.length_append, Nat.add_assoc, Op.byte] using hs
              refine ⟨sA + sB + 1, ?_⟩
              have htot := reaches_trans hAB (reaches_running_one hs')
              simpa [Expr.eval, List.append_assoc, List.length_append, Nat.add_assoc] using htot

  | min a b ihA ihB =>
      intro n pre post locals env σ st bytes hlocals hcomp
      simp only [compileExpr] at hcomp
      cases hca : compileExpr pre.length locals a with
      | none => simp [hca] at hcomp
      | some ca =>
          cases hcb : compileExpr (pre.length + ca.length) (locals.map (fun d => d + 1)) b with
          | none => simp [hca, hcb] at hcomp
          | some cb =>
              simp only [hca, hcb, Option.some.injEq] at hcomp
              subst hcomp
              rcases ihA n pre ((cb ++ [94]) ++ post) locals env σ st ca hlocals hca with
                ⟨sA, hA⟩
              have hA' : Reaches sA
                  (coreState n (pre ++ ((ca ++ (cb ++ [94])) ++ post)) σ pre.length st)
                  (coreState n (pre ++ ((ca ++ (cb ++ [94])) ++ post)) σ
                    (pre.length + ca.length) (st.push (.int (a.eval env)))) := by
                simpa [List.append_assoc] using hA
              have hcb' : compileExpr (pre ++ ca).length
                  (locals.map (fun d => d + 1)) b = some cb := by
                simpa [List.length_append] using hcb
              rcases ihB n (pre ++ ca) ([94] ++ post)
                  (locals.map (fun d => d + 1)) env σ
                  (st.push (.int (a.eval env))) cb (LocalsMatch.push hlocals) hcb' with
                ⟨sB, hB⟩
              have hB' : Reaches sB
                  (coreState n (pre ++ ((ca ++ (cb ++ [94])) ++ post)) σ
                    (pre.length + ca.length) (st.push (.int (a.eval env))))
                  (coreState n (pre ++ ((ca ++ (cb ++ [94])) ++ post)) σ
                    (pre.length + ca.length + cb.length)
                    ((st.push (.int (a.eval env))).push (.int (b.eval env)))) := by
                simpa [List.append_assoc, List.length_append, Nat.add_assoc] using hB
              have hAB : Reaches (sA + sB)
                  (coreState n (pre ++ ((ca ++ (cb ++ [94])) ++ post)) σ pre.length st)
                  (coreState n (pre ++ ((ca ++ (cb ++ [94])) ++ post)) σ
                    (pre.length + ca.length + cb.length)
                    ((st.push (.int (a.eval env))).push (.int (b.eval env)))) :=
                reaches_trans hA' hB'
              have hs := step_min n (pre ++ (ca ++ cb)) post σ st
                (a.eval env) (b.eval env)
              have hs' : Step.step
                  (coreState n (pre ++ ((ca ++ (cb ++ [94])) ++ post)) σ
                    (pre.length + ca.length + cb.length)
                    ((st.push (.int (a.eval env))).push (.int (b.eval env)))) =
                  .running (coreState n (pre ++ ((ca ++ (cb ++ [94])) ++ post)) σ
                    (pre.length + ca.length + cb.length + 1)
                    (st.push (.int (if a.eval env ≤ b.eval env then a.eval env else b.eval env)))) := by
                simpa [List.append_assoc, List.length_append, Nat.add_assoc, Op.byte] using hs
              refine ⟨sA + sB + 1, ?_⟩
              have htot := reaches_trans hAB (reaches_running_one hs')
              simpa [Expr.eval, List.append_assoc, List.length_append, Nat.add_assoc] using htot

  | letBind a b ihA ihB =>
      intro n pre post locals env σ st bytes hlocals hcomp
      simp only [compileExpr] at hcomp
      cases hca : compileExpr pre.length locals a with
      | none => simp [hca] at hcomp
      | some ca =>
          cases hcb : compileExpr (pre.length + ca.length)
              (0 :: locals.map (fun d => d + 1)) b with
          | none => simp [hca, hcb] at hcomp
          | some cb =>
              simp only [hca, hcb, Option.some.injEq] at hcomp
              subst hcomp
              rcases ihA n pre ((cb ++ [178, 1]) ++ post) locals env σ st ca
                  hlocals hca with ⟨sA, hA⟩
              have hA' : Reaches sA
                  (coreState n (pre ++ ((ca ++ (cb ++ [178, 1])) ++ post))
                    σ pre.length st)
                  (coreState n (pre ++ ((ca ++ (cb ++ [178, 1])) ++ post))
                    σ (pre.length + ca.length) (st.push (.int (a.eval env)))) := by
                simpa [List.append_assoc] using hA
              have hcb' : compileExpr (pre ++ ca).length
                  (0 :: locals.map (fun d => d + 1)) b = some cb := by
                simpa [List.length_append] using hcb
              have hlocalsB : LocalsMatch (st.push (.int (a.eval env)))
                  (0 :: locals.map (fun d => d + 1)) (a.eval env :: env) :=
                LocalsMatch.bind hlocals
              rcases ihB n (pre ++ ca) ([178, 1] ++ post)
                  (0 :: locals.map (fun d => d + 1)) (a.eval env :: env) σ
                  (st.push (.int (a.eval env))) cb hlocalsB hcb' with ⟨sB, hB⟩
              have hB' : Reaches sB
                  (coreState n (pre ++ ((ca ++ (cb ++ [178, 1])) ++ post))
                    σ (pre.length + ca.length) (st.push (.int (a.eval env))))
                  (coreState n (pre ++ ((ca ++ (cb ++ [178, 1])) ++ post))
                    σ (pre.length + ca.length + cb.length)
                    ((st.push (.int (a.eval env))).push
                      (.int (b.eval (a.eval env :: env))))) := by
                simpa [List.append_assoc, List.length_append, Nat.add_assoc] using hB
              have hAB : Reaches (sA + sB)
                  (coreState n (pre ++ ((ca ++ (cb ++ [178, 1])) ++ post))
                    σ pre.length st)
                  (coreState n (pre ++ ((ca ++ (cb ++ [178, 1])) ++ post))
                    σ (pre.length + ca.length + cb.length)
                    ((st.push (.int (a.eval env))).push
                      (.int (b.eval (a.eval env :: env))))) :=
                reaches_trans hA' hB'
              have hs := step_stackSet1 n (pre ++ (ca ++ cb)) post σ st
                (.int (a.eval env)) (.int (b.eval (a.eval env :: env)))
              have hs' : Step.step
                  (coreState n (pre ++ ((ca ++ (cb ++ [178, 1])) ++ post)) σ
                    (pre.length + ca.length + cb.length)
                    ((st.push (.int (a.eval env))).push
                      (.int (b.eval (a.eval env :: env))))) =
                  .running (coreState n (pre ++ ((ca ++ (cb ++ [178, 1])) ++ post)) σ
                    (pre.length + ca.length + cb.length + 2)
                    (st.push (.int (b.eval (a.eval env :: env))))) := by
                simpa [List.append_assoc, List.length_append, Nat.add_assoc] using hs
              refine ⟨sA + sB + 1, ?_⟩
              have htot := reaches_trans hAB (reaches_running_one hs')
              simpa [Expr.eval, List.append_assoc, List.length_append,
                Nat.add_assoc] using htot

  | ifZero c t e ihC ihT ihE =>
      intro n pre post locals env σ st bytes hlocals hcomp
      simp only [compileExpr] at hcomp
      cases hcc : compileExpr pre.length locals c with
      | none => simp [hcc] at hcomp
      | some cc =>
          simp only [hcc] at hcomp
          generalize hcond : cc ++ [192, 85] = condBytes at hcomp
          generalize hthenpos : pre.length + condBytes.length + 3 = thenPos at hcomp
          cases hct : compileExpr thenPos locals t with
          | none => simp [hct] at hcomp
          | some tb =>
              simp only [hct] at hcomp
              generalize helsepos : thenPos + tb.length + 3 = elsePos at hcomp
              cases hce : compileExpr elsePos locals e with
              | none => simp [hce] at hcomp
              | some eb =>
                  simp only [hce] at hcomp
                  generalize hendpos : elsePos + eb.length = endPos at hcomp
                  by_cases hbounds :
                      (decide (elsePos < 65536) && decide (endPos < 65536)) = true
                  · simp only [hbounds, ite_true, Option.some.injEq] at hcomp
                    subst hcomp
                    have hElseLt : elsePos < 65536 := by
                      have h := hbounds
                      simp [Bool.and_eq_true, decide_eq_true_eq] at h
                      exact h.1
                    have hEndLt : endPos < 65536 := by
                      have h := hbounds
                      simp [Bool.and_eq_true, decide_eq_true_eq] at h
                      exact h.2
                    have hcondR : condBytes = cc ++ [192, 85] := hcond.symm
                    have hthenR : thenPos = pre.length + condBytes.length + 3 := hthenpos.symm
                    have helseR : elsePos = thenPos + tb.length + 3 := helsepos.symm
                    have hendR : endPos = elsePos + eb.length := hendpos.symm
                    let gotoNilB : List Nat :=
                      131 :: elsePos % 256 :: elsePos / 256 :: []
                    let gotoEndB : List Nat :=
                      130 :: endPos % 256 :: endPos / 256 :: []
                    let branchTail : List Nat :=
                      gotoNilB ++ (tb ++ (gotoEndB ++ eb))
                    let bodyBytes : List Nat := condBytes ++ branchTail
                    change ∃ steps,
                      Reaches steps
                        (coreState n (pre ++ (bodyBytes ++ post)) σ pre.length st)
                        (coreState n (pre ++ (bodyBytes ++ post)) σ
                          (pre.length + bodyBytes.length)
                          (st.push (.int (Expr.eval env (c.ifZero t e)))))
                    -- Run c.
                    have hCraw := ihC n pre
                      ([192, 85] ++ (branchTail ++ post)) locals env σ st cc
                      hlocals hcc
                    rcases hCraw with ⟨sC, hC⟩
                    have hC' : Reaches sC
                        (coreState n (pre ++ (bodyBytes ++ post)) σ pre.length st)
                        (coreState n (pre ++ (bodyBytes ++ post)) σ
                          (pre.length + cc.length)
                          (st.push (.int (c.eval env)))) := by
                      simpa [bodyBytes, branchTail, gotoNilB, gotoEndB,
                        List.append_assoc, hcondR, hthenR, helseR, hendR] using hC
                    -- Push 0 and compare.
                    have hs0 := step_const0 n (pre ++ cc)
                      (85 :: ((gotoNilB ++ (tb ++ (gotoEndB ++ eb))) ++ post))
                      σ (st.push (.int (c.eval env)))
                    have hs0' : Step.step
                        (coreState n (pre ++ (bodyBytes ++ post)) σ
                          (pre.length + cc.length) (st.push (.int (c.eval env)))) =
                        .running (coreState n (pre ++ (bodyBytes ++ post)) σ
                          (pre.length + (cc.length + 1))
                          ((st.push (.int (c.eval env))).push (.int 0))) := by
                      simpa [bodyBytes, branchTail, gotoNilB, gotoEndB, Op.byte,
                        List.append_assoc, hcondR, hthenR, helseR, hendR,
                        List.length_append, Nat.add_assoc] using hs0
                    have hsEq := step_numEq n
                      ((pre ++ cc) ++ [192])
                      ((gotoNilB ++ (tb ++ (gotoEndB ++ eb))) ++ post)
                      σ st (c.eval env) 0
                    have hsEq' : Step.step
                        (coreState n (pre ++ (bodyBytes ++ post)) σ
                          (pre.length + cc.length + 1)
                          ((st.push (.int (c.eval env))).push (.int 0))) =
                        .running (coreState n (pre ++ (bodyBytes ++ post)) σ
                          (pre.length + (cc.length + 2))
                          (st.push (if c.eval env == 0 then Val.t else Val.nil))) := by
                      simpa [bodyBytes, branchTail, gotoNilB, gotoEndB, Op.byte,
                        List.append_assoc, hcondR, hthenR, helseR, hendR,
                        List.length_append, Nat.add_assoc] using hsEq
                    have hsGoto := step_gotoIfNil n (pre ++ condBytes)
                      ((tb ++ (gotoEndB ++ eb)) ++ post) σ st
                      (if c.eval env == 0 then Val.t else Val.nil) elsePos hElseLt
                    have hsGoto' : Step.step
                        (coreState n (pre ++ (bodyBytes ++ post)) σ
                          (pre.length + (cc.length + 2))
                          (st.push (if c.eval env == 0 then Val.t else Val.nil))) =
                        if (if c.eval env == 0 then Val.t else Val.nil).isNil then
                          .running (coreState n (pre ++ (bodyBytes ++ post)) σ
                            elsePos st)
                        else
                          .running (coreState n (pre ++ (bodyBytes ++ post)) σ
                            ((pre.length + (cc.length + 2)) + 3) st) := by
                      -- Need align prefix length with pre.length + condBytes.length = +cc+2
                      have hcondlen : (pre ++ condBytes).length =
                          pre.length + cc.length + 2 := by
                        rw [List.length_append]
                        have hcl : condBytes.length = cc.length + 2 := by
                          rw [← hcond]; simp
                        omega
                      simpa [bodyBytes, branchTail, gotoNilB, gotoEndB,
                        List.append_assoc, hcondR, hthenR, helseR, hendR, hcondlen] using hsGoto
                    -- Combine c, push/compare, and branch.
                    have hpreBranch : Reaches (sC + 1 + 1)
                        (coreState n (pre ++ (bodyBytes ++ post)) σ pre.length st)
                        (coreState n (pre ++ (bodyBytes ++ post)) σ
                          (pre.length + (cc.length + 2))
                          (st.push (if c.eval env == 0 then Val.t else Val.nil))) := by
                      have h1 := reaches_trans hC' (reaches_running_one hs0')
                      have h2 := reaches_trans h1 (reaches_running_one hsEq')
                      -- steps sC + (1 + 1)? Need reassociate count.
                      have h2' : Reaches (sC + 1 + 1)
                          (coreState n (pre ++ (bodyBytes ++ post)) σ pre.length st)
                          (coreState n (pre ++ (bodyBytes ++ post)) σ
                            (pre.length + (cc.length + 2))
                            (st.push (if c.eval env == 0 then Val.t else Val.nil))) := by
                        simpa [Nat.add_assoc] using h2
                      exact h2'
                    -- Arithmetic equality between endPos and the total body length.
                    have hendLen : endPos = pre.length + bodyBytes.length := by
                      simp only [hendR, helseR, hthenR, hcondR, bodyBytes, branchTail,
                        gotoNilB, gotoEndB, List.length_append, List.length_cons,
                        List.length_nil]
                      omega
                    by_cases hc0 : c.eval env == 0
                    · -- condition is zero: `.t` falls through into then branch
                      have hThenState : Step.step
                          (coreState n (pre ++ (bodyBytes ++ post)) σ
                            (pre.length + (cc.length + 2))
                            (st.push (if c.eval env == 0 then Val.t else Val.nil))) =
                          .running (coreState n (pre ++ (bodyBytes ++ post)) σ
                            thenPos st) := by
                        rw [hsGoto']
                        simp [hc0, Val.isNil, Val.t, Val.nil, hthenR, hcondR]
                      let thenPrefix : List Nat := pre ++ condBytes ++ gotoNilB
                      let postT : List Nat := gotoEndB ++ (eb ++ post)
                      have hThenLen : thenPrefix.length = thenPos := by
                        simp only [thenPrefix, gotoNilB, hthenR, hcondR,
                          List.length_append, List.length_cons, List.length_nil]
                      have hct' : compileExpr thenPrefix.length locals t = some tb := by
                        rw [hThenLen]
                        exact hct
                      have hTraw := ihT n thenPrefix postT locals env σ st tb
                        hlocals hct'
                      rcases hTraw with ⟨sT, hT⟩
                      have hT' : Reaches sT
                          (coreState n (pre ++ (bodyBytes ++ post)) σ thenPos st)
                          (coreState n (pre ++ (bodyBytes ++ post)) σ
                            (thenPos + tb.length) (st.push (.int (t.eval env)))) := by
                        simpa [thenPrefix, postT, bodyBytes, branchTail, gotoNilB,
                          gotoEndB, List.append_assoc, hcondR, hthenR, helseR,
                          hendR, Nat.add_assoc] using hT
                      let jumpPrefix : List Nat := thenPrefix ++ tb
                      have hGo := step_goto n jumpPrefix (eb ++ post) σ
                        (st.push (.int (t.eval env))) endPos hEndLt
                      have hpc : pre.length + (cc.length + (tb.length + 5)) =
                          thenPos + tb.length := by
                        rw [hthenR, hcondR]
                        simp [List.length_append]
                        omega
                      have hGo' : Step.step
                          (coreState n (pre ++ (bodyBytes ++ post)) σ
                            (thenPos + tb.length) (st.push (.int (t.eval env)))) =
                          .running (coreState n (pre ++ (bodyBytes ++ post)) σ
                            endPos (st.push (.int (t.eval env)))) := by
                        simpa [jumpPrefix, thenPrefix, bodyBytes, branchTail,
                          gotoNilB, gotoEndB, List.append_assoc, List.length_append,
                          hcondR, hthenR, helseR, hendR, Nat.add_assoc, hpc] using hGo
                      have hBranchRun : Reaches (1 + (sT + 1))
                          (coreState n (pre ++ (bodyBytes ++ post)) σ
                            (pre.length + (cc.length + 2))
                            (st.push (if c.eval env == 0 then Val.t else Val.nil)))
                          (coreState n (pre ++ (bodyBytes ++ post)) σ
                            endPos (st.push (.int (t.eval env)))) := by
                        have h1 := reaches_trans (reaches_running_one hThenState) hT'
                        exact reaches_trans (n := 1 + sT) (m := 1) h1 (reaches_running_one hGo')
                      have hAll := reaches_trans hpreBranch hBranchRun
                      refine ⟨(sC + 1 + 1) + (1 + (sT + 1)), ?_⟩
                      have hAll' : Reaches ((sC + 1 + 1) + (1 + (sT + 1)))
                          (coreState n (pre ++ (bodyBytes ++ post)) σ pre.length st)
                          (coreState n (pre ++ (bodyBytes ++ post)) σ
                            endPos (st.push (.int (t.eval env)))) := hAll
                      rw [hendLen] at hAll'
                      simpa [Expr.eval, hc0] using hAll'
                    · -- condition is nonzero: `.nil` jumps to else branch
                      have hElseState : Step.step
                          (coreState n (pre ++ (bodyBytes ++ post)) σ
                            (pre.length + (cc.length + 2))
                            (st.push (if c.eval env == 0 then Val.t else Val.nil))) =
                          .running (coreState n (pre ++ (bodyBytes ++ post)) σ
                            elsePos st) := by
                        rw [hsGoto']
                        simp [hc0, Val.isNil, Val.nil]
                      let elsePrefix : List Nat :=
                        pre ++ condBytes ++ gotoNilB ++ tb ++ gotoEndB
                      have hElseLen : elsePrefix.length = elsePos := by
                        simp only [elsePrefix, gotoNilB, gotoEndB, helseR, hthenR,
                          hcondR, List.length_append, List.length_cons, List.length_nil]
                      have hce' : compileExpr elsePrefix.length locals e = some eb := by
                        rw [hElseLen]
                        exact hce
                      have hEraw := ihE n elsePrefix post locals env σ st eb
                        hlocals hce'
                      rcases hEraw with ⟨sE, hE⟩
                      have hElseRaw : pre.length + (cc.length + (tb.length + 8)) = elsePos := by
                        rw [helseR, hthenR, hcondR]
                        simp [List.length_append]
                        omega
                      have hE' : Reaches sE
                          (coreState n (pre ++ (bodyBytes ++ post)) σ elsePos st)
                          (coreState n (pre ++ (bodyBytes ++ post)) σ
                            (elsePos + eb.length)
                            (st.push (.int (e.eval env)))) := by
                        simpa [elsePrefix, bodyBytes, branchTail, gotoNilB, gotoEndB,
                          List.append_assoc, List.length_append, hcondR, hthenR,
                          helseR, hendR, Nat.add_assoc, hElseRaw] using hE
                      have hBranchRun : Reaches (1 + sE)
                          (coreState n (pre ++ (bodyBytes ++ post)) σ
                            (pre.length + (cc.length + 2))
                            (st.push (if c.eval env == 0 then Val.t else Val.nil)))
                          (coreState n (pre ++ (bodyBytes ++ post)) σ
                            (elsePos + eb.length)
                            (st.push (.int (e.eval env)))) :=
                        reaches_trans (reaches_running_one hElseState) hE'
                      have hAll := reaches_trans hpreBranch hBranchRun
                      refine ⟨(sC + 1 + 1) + (1 + sE), ?_⟩
                      rw [← hendR] at hAll
                      rw [← hendLen]
                      simpa [Expr.eval, hc0] using hAll
                  · simp [hbounds] at hcomp

theorem fixedVals_env (env : List Int) :
    ((List.range env.length).map
        (fun i => ((env.reverse.map Val.int)[i]?).getD Val.nil)) =
      env.reverse.map Val.int := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    have hi' : i < (env.reverse.map Val.int).length := by simpa using h2
    have hiE : i < env.length := by simpa using hi'
    simp only [List.getElem_map, List.getElem_range]
    rw [List.getElem?_map]
    rw [List.getElem?_reverse hiE, List.getElem?_eq_getElem (by omega)]
    simp only [Option.map_some, Option.getD_some]
    rw [List.getElem_reverse (l := env) (i := i) (by simpa using hiE)]

theorem initialLocalsMatch (env : List Int) :
    LocalsMatch (env.reverse.map Val.int).toArray (List.range env.length) env := by
  constructor
  · simp
  · intro i hi
    refine ⟨i, ?_, ?_, ?_⟩
    · rw [List.getElem?_range hi]
    · simp [hi]
    · have hsize : (env.reverse.map Val.int).toArray.size = env.length := by simp
      have hidx : (env.reverse.map Val.int).toArray.size - 1 - i =
          env.length - 1 - i := by omega
      have hlt : env.length - 1 - i < (env.reverse.map Val.int).toArray.size := by
        rw [hsize]; omega
      rw [hidx, Array.getElem?_eq_getElem hlt]
      congr 1
      have hbound : env.length - 1 - i < (env.reverse.map Val.int).length := by
        simp; omega
      rw [List.getElem_toArray (by simpa using hbound)]
      rw [List.getElem_map]
      have hrevidx : env.length - 1 - i < env.reverse.length := by simp; omega
      rw [List.getElem_reverse hrevidx]
      congr 1
      have hgetEq : env[env.length - 1 - (env.length - 1 - i)] = env[i] := by
        congr 1
        omega
      rw [hgetEq]
      have hiGetter : env[i]? = some env[i] := List.getElem?_eq_getElem hi
      rw [List.getD_eq_getElem?_getD, hiGetter, Option.getD_some]

theorem startState_compile (bytes : List Nat) (env : List Int) (σ : State)
    (hD : σ.evalDepth + 1 ≤ defaultMaxEvalDepth) :
    Step.startState σ (coreCode env.length (bytes ++ [135]))
        (env.reverse.map Val.int) =
      .ok (coreState env.length (bytes ++ [135]) σ 0
        (env.reverse.map Val.int).toArray) := by
  have hArgsLen : (env.reverse.map Val.int).length = env.length := by simp
  have hacc2 : ({ mandatory := env.length, rest := false, nonrest := env.length } : ArgDesc).accepts env.length = true := by
    simp [ArgDesc.accepts]
  unfold Step.startState Step.calleeStack
  simp only [hacc2, hArgsLen, fixedVals_env, Bool.not_true,
    Bool.false_eq_true, ite_false,
    show ¬ (σ.evalDepth + 1 > defaultMaxEvalDepth) from by omega,
    coreCode, coreState, passBytes]

/-- Main M6 correctness theorem: any Core expression accepted by the
compiler (including variables, let-bindings and conditionals within operand
bounds) runs on its compiled bytecode to its big-step value. -/
theorem compile_correct_run (e : Expr) (env : List Int) (σ : State) (code : Code)
    (hcomp : compileProgram env.length e = some code)
    (hD : σ.evalDepth + 1 ≤ defaultMaxEvalDepth) :
    ∃ fuel, run_bc fuel code (env.reverse.map Val.int) σ =
      .ret (.int (e.eval env)) (coreFinalState σ) := by
  unfold compileProgram at hcomp
  cases hce : compileExpr 0 (List.range env.length) e with
  | none => simp [hce] at hcomp
  | some bytes =>
      simp only [hce, Option.some.injEq] at hcomp
      subst hcomp
      rcases reaches_compile e env.length [] [135] (List.range env.length) env σ
          (env.reverse.map Val.int).toArray bytes (initialLocalsMatch env) hce with
        ⟨n, hreach⟩
      have hreach' : Reaches n
          (coreState env.length (bytes ++ [135]) σ 0
            (env.reverse.map Val.int).toArray)
          (coreState env.length (bytes ++ [135]) σ bytes.length
            ((env.reverse.map Val.int).toArray.push (.int (e.eval env)))) := by
        simpa using hreach
      have hfin : Step.step
          (coreState env.length (bytes ++ [135]) σ bytes.length
            ((env.reverse.map Val.int).toArray.push (.int (e.eval env)))) =
          .finished (.ret (.int (e.eval env)) (coreFinalState σ)) := by
        simpa [Op.byte] using step_ret env.length bytes [] σ
          (env.reverse.map Val.int).toArray (e.eval env)
      have hrun := run_of_reaches_finished hreach' hfin
      refine ⟨n + 1, ?_⟩
      unfold run_bc
      rw [startState_compile bytes env σ hD]
      simp only
      simpa [coreCode, coreState] using hrun
theorem decode_gotoIfNotNil_u16 (n : Nat) (pre suf : List Nat) (target : Nat)
    (ht : target < 65536) :
    Code.decodeAt (coreCode n (pre ++ (132 :: target % 256 :: target / 256 :: suf))) pre.length =
      .ok (.gotoIfNotNil target, pre.length + 3) := by
  unfold Code.decodeAt Code.readU16 Code.byte? coreCode passBytes
  simp [ByteArray.size, Nat.add_assoc, enc_u16 target ht]

theorem step_gotoIfNotNil (n : Nat) (pre suf : List Nat) (σ : State) (st : Array Val)
    (x : Val) (target : Nat) (ht : target < 65536) :
    Step.step (coreState n (pre ++ (132 :: target % 256 :: target / 256 :: suf))
        σ pre.length (st.push x)) =
      if x.isTruthy then
        .running (coreState n (pre ++ (132 :: target % 256 :: target / 256 :: suf))
          σ target st)
      else
        .running (coreState n (pre ++ (132 :: target % 256 :: target / 256 :: suf))
          σ (pre.length + 3) st) := by
  cases h : x.isTruthy <;>
    simp [Step.step, decode_gotoIfNotNil_u16 n pre suf target ht, coreState,
      Step.execInstr, Frame.pop?, Array.back?_push, Array.pop_push,
      Step.setHead, h]

def whileIter (env : List Int) (cond body : Expr) : Nat → Int → Option Int
  | 0, _ => none
  | fuel + 1, cur =>
      if cond.eval (cur :: env) == 0 then some cur
      else whileIter env cond body fuel (body.eval (cur :: env))

def whileEval (env : List Int) (init cond body : Expr) (fuel : Nat) : Option Int :=
  whileIter env cond body fuel (init.eval env)

def compileWhileExpr (base : Nat) (locals : List Nat)
    (init cond body : Expr) : Option (List Nat) :=
  match compileExpr base locals init with
  | none => none
  | some ib =>
      let header := base + ib.length
      let loopLocals := 0 :: locals.map (fun d => d + 1)
      match compileExpr header loopLocals cond with
      | none => none
      | some cb =>
          let condTail := cb ++ [192, 85]
          let branchPos := header + condTail.length
          let bodyPos := branchPos + 3
          match compileExpr bodyPos loopLocals body with
          | none => none
          | some bb =>
              let cleanupPos := bodyPos + bb.length
              let gotoBackPos := cleanupPos + 2
              let exitTarget := gotoBackPos + 3
              if header < 65536 && exitTarget < 65536 then
                let gotoExit := 132 :: exitTarget % 256 :: exitTarget / 256 :: []
                let gotoBack := 130 :: header % 256 :: header / 256 :: []
                some (ib ++ (condTail ++ (gotoExit ++ (bb ++ ([178, 1] ++ gotoBack)))))
              else none

def compileWhileProgram (n : Nat) (init cond body : Expr) : Option Code :=
  match compileWhileExpr 0 (List.range n) init cond body with
  | some bytes => some (coreCode n (bytes ++ [135]))
  | none => none

def whileLoopBytes (ib cb bb : List Nat) (exitTarget : Nat) : List Nat :=
  ib ++ ((cb ++ [192, 85]) ++
    ((132 :: exitTarget % 256 :: exitTarget / 256 :: []) ++
      (bb ++ ([178, 1] ++ (130 :: ib.length % 256 :: ib.length / 256 :: [])))))

theorem coreState_congr (n : Nat) {b1 b2 : List Nat} {σ : State} {pc1 pc2 : Nat}
    {st1 st2 : Array Val} (hb : b1 = b2) (hp : pc1 = pc2) (hs : st1 = st2) :
    coreState n b1 σ pc1 st1 = coreState n b2 σ pc2 st2 := by
  rw [hb, hp, hs]

theorem whileLoop_reaches
    (n : Nat) (env : List Int) (cond body : Expr) (locals : List Nat)
    (st : Array Val) (σ : State) (ib cb bb : List Nat)
    (branchPos bodyPos exitTarget : Nat)
    (hcb : compileExpr ib.length (0 :: locals.map (fun d => d + 1)) cond = some cb)
    (hbb : compileExpr bodyPos (0 :: locals.map (fun d => d + 1)) body = some bb)
    (hbranch : branchPos = ib.length + (cb ++ [192, 85]).length)
    (hbody : bodyPos = branchPos + 3)
    (hexit : exitTarget = bodyPos + bb.length + 2 + 3)
    (hHlt : ib.length < 65536) (hElt : exitTarget < 65536)
    (hlocals : LocalsMatch st locals env) :
    ∀ (fuel : Nat) (cur v : Int),
      whileIter env cond body fuel cur = some v →
      ∃ steps, Reaches steps
        (coreState n (whileLoopBytes ib cb bb exitTarget ++ [135])
          σ ib.length (st.push (.int cur)))
        (coreState n (whileLoopBytes ib cb bb exitTarget ++ [135])
          σ exitTarget (st.push (.int v))) := by
  intro fuel
  induction fuel with
  | zero =>
      intro cur v hsem
      simp [whileIter] at hsem
  | succ fuel ih =>
      intro cur v hsem
      simp only [whileIter] at hsem
      let loopLocals : List Nat := 0 :: locals.map (fun d => d + 1)
      let gotoExitB : List Nat := 132 :: exitTarget % 256 :: exitTarget / 256 :: []
      let gotoBackB : List Nat :=
        130 :: ib.length % 256 :: ib.length / 256 :: []
      let restC : List Nat := gotoExitB ++ (bb ++ ([178, 1] ++ (gotoBackB ++ [135])))
      let postC : List Nat := [192, 85] ++ restC
      let fullB : List Nat := whileLoopBytes ib cb bb exitTarget ++ [135]
      have hfullC : fullB = ib ++ (cb ++ postC) := by
        simp [fullB, whileLoopBytes, postC, restC, gotoExitB, gotoBackB,
          List.append_assoc]
      have hlocalsLoop : LocalsMatch (st.push (.int cur)) loopLocals (cur :: env) :=
        LocalsMatch.bind hlocals
      have hfullC' : fullB = ib ++ (cb ++ postC) := hfullC
      -- run condition expression
      have hCraw := reaches_compile cond n ib postC loopLocals (cur :: env) σ
        (st.push (.int cur)) cb hlocalsLoop hcb
      rcases hCraw with ⟨sC, hC⟩
      have hC' : Reaches sC
          (coreState n fullB σ ib.length (st.push (.int cur)))
          (coreState n fullB σ (ib.length + cb.length)
            ((st.push (.int cur)).push (.int (cond.eval (cur :: env))))) := by
        rw [hfullC]
        simpa [List.append_assoc] using hC
      -- push 0
      have hfullRaw0 : fullB = (ib ++ cb) ++ (192 :: 85 :: restC) := by
        simp [fullB, whileLoopBytes, postC, restC, gotoExitB, gotoBackB,
          List.append_assoc]
      have hs0raw := step_const0 n (ib ++ cb) (85 :: restC) σ
        ((st.push (.int cur)).push (.int (cond.eval (cur :: env))))
      have hs0' : Step.step
          (coreState n fullB σ (ib.length + cb.length)
            ((st.push (.int cur)).push (.int (cond.eval (cur :: env))))) =
          .running (coreState n fullB σ (ib.length + (cb.length + 1))
            (((st.push (.int cur)).push (.int (cond.eval (cur :: env)))).push (.int 0))) := by
        let raw0 : List Nat := (ib ++ cb) ++ (192 :: 85 :: restC)
        have hL : coreState n fullB σ (ib.length + cb.length)
              ((st.push (.int cur)).push (.int (cond.eval (cur :: env)))) =
            coreState n raw0 σ (ib ++ cb).length
              ((st.push (.int cur)).push (.int (cond.eval (cur :: env)))) :=
          coreState_congr (n := n) (b1 := fullB) (b2 := raw0)
            (pc1 := ib.length + cb.length) (pc2 := (ib ++ cb).length)
            hfullRaw0 (by simp [List.length_append]) rfl
        have hR : coreState n fullB σ (ib.length + (cb.length + 1))
              (((st.push (.int cur)).push (.int (cond.eval (cur :: env)))).push (.int 0)) =
            coreState n raw0 σ ((ib ++ cb).length + 1)
              (((st.push (.int cur)).push (.int (cond.eval (cur :: env)))).push (.int 0)) :=
          coreState_congr (n := n) (b1 := fullB) (b2 := raw0)
            (pc1 := ib.length + (cb.length + 1)) (pc2 := (ib ++ cb).length + 1)
            hfullRaw0 (by simp [List.length_append, Nat.add_assoc]) rfl
        rw [hL, hR]
        exact hs0raw
      -- numEq
      have hfullRaw1 : fullB = ((ib ++ cb) ++ [192]) ++ (85 :: restC) := by
        simp [fullB, whileLoopBytes, postC, restC, gotoExitB, gotoBackB,
          List.append_assoc]
      have hsEqRaw := step_numEq n ((ib ++ cb) ++ [192]) restC σ
        (st.push (.int cur)) (cond.eval (cur :: env)) 0
      have hsEq' : Step.step
          (coreState n fullB σ (ib.length + (cb.length + 1))
            (((st.push (.int cur)).push (.int (cond.eval (cur :: env)))).push (.int 0))) =
          .running (coreState n fullB σ (ib.length + (cb.length + 2))
            ((st.push (.int cur)).push
              (if cond.eval (cur :: env) == 0 then Val.t else Val.nil))) := by
        let raw1 : List Nat := ((ib ++ cb) ++ [192]) ++ (85 :: restC)
        have hL : coreState n fullB σ (ib.length + (cb.length + 1))
              (((st.push (.int cur)).push (.int (cond.eval (cur :: env)))).push (.int 0)) =
            coreState n raw1 σ (((ib ++ cb) ++ [192])).length
              (((st.push (.int cur)).push (.int (cond.eval (cur :: env)))).push (.int 0)) :=
          coreState_congr (n := n) (b1 := fullB) (b2 := raw1)
            (pc1 := ib.length + (cb.length + 1))
            (pc2 := ((ib ++ cb) ++ [192]).length)
            hfullRaw1 (by simp [List.length_append, Nat.add_assoc]) rfl
        have hR : coreState n fullB σ (ib.length + (cb.length + 2))
              ((st.push (.int cur)).push
                (if cond.eval (cur :: env) == 0 then Val.t else Val.nil)) =
            coreState n raw1 σ (((ib ++ cb) ++ [192]).length + 1)
              ((st.push (.int cur)).push
                (if cond.eval (cur :: env) == 0 then Val.t else Val.nil)) :=
          coreState_congr (n := n) (b1 := fullB) (b2 := raw1)
            (pc1 := ib.length + (cb.length + 2))
            (pc2 := ((ib ++ cb) ++ [192]).length + 1)
            hfullRaw1 (by simp [List.length_append, Nat.add_assoc]) rfl
        rw [hL, hR]
        exact hsEqRaw
      -- branch
      let preGoto : List Nat := ib ++ (cb ++ [192, 85])
      let sufGoto : List Nat := bb ++ ([178, 1] ++ (gotoBackB ++ [135]))
      let raw2 : List Nat := preGoto ++ (132 :: exitTarget % 256 :: exitTarget / 256 :: sufGoto)
      have hfullRaw2 : fullB = raw2 := by
        simp [fullB, raw2, preGoto, sufGoto, whileLoopBytes, gotoExitB, gotoBackB,
          List.append_assoc]
      have hsGotoRaw := step_gotoIfNotNil n preGoto sufGoto σ (st.push (.int cur))
        (if cond.eval (cur :: env) == 0 then Val.t else Val.nil) exitTarget hElt
      have hsGoto' : Step.step
          (coreState n fullB σ (ib.length + (cb.length + 2))
            ((st.push (.int cur)).push
              (if cond.eval (cur :: env) == 0 then Val.t else Val.nil))) =
          if (if cond.eval (cur :: env) == 0 then Val.t else Val.nil).isTruthy then
            .running (coreState n fullB σ exitTarget (st.push (.int cur)))
          else
            .running (coreState n fullB σ (preGoto.length + 3)
              (st.push (.int cur))) := by
        have hpcInput : ib.length + (cb.length + 2) = preGoto.length := by
          simp [preGoto, List.length_append]
        have hL : coreState n fullB σ (ib.length + (cb.length + 2))
              ((st.push (.int cur)).push
                (if cond.eval (cur :: env) == 0 then Val.t else Val.nil)) =
            coreState n raw2 σ preGoto.length
              ((st.push (.int cur)).push
                (if cond.eval (cur :: env) == 0 then Val.t else Val.nil)) :=
          coreState_congr (n := n) (b1 := fullB) (b2 := raw2)
            (pc1 := ib.length + (cb.length + 2)) (pc2 := preGoto.length)
            hfullRaw2 hpcInput rfl
        have hT : coreState n fullB σ exitTarget (st.push (.int cur)) =
            coreState n raw2 σ exitTarget (st.push (.int cur)) :=
          coreState_congr (n := n) (b1 := fullB) (b2 := raw2)
            (pc1 := exitTarget) (pc2 := exitTarget) hfullRaw2 rfl rfl
        have hF : coreState n fullB σ (preGoto.length + 3) (st.push (.int cur)) =
            coreState n raw2 σ (preGoto.length + 3) (st.push (.int cur)) :=
          coreState_congr (n := n) (b1 := fullB) (b2 := raw2)
            (pc1 := preGoto.length + 3) (pc2 := preGoto.length + 3)
            hfullRaw2 rfl rfl
        rw [hL, hT, hF]
        exact hsGotoRaw
      by_cases hcz : cond.eval (cur :: env) == 0
      · simp only [hcz, ite_true, Option.some.injEq] at hsem
        subst hsem
        have hJump : Step.step
            (coreState n fullB σ (ib.length + (cb.length + 2))
              ((st.push (.int cur)).push
                (if cond.eval (cur :: env) == 0 then Val.t else Val.nil))) =
            .running (coreState n fullB σ exitTarget (st.push (.int cur))) := by
          rw [hsGoto']
          simp [hcz, Val.isTruthy, Val.isNil, Val.t, Val.nil]
        have h1 := reaches_trans hC' (reaches_running_one hs0')
        have h2 := reaches_trans h1 (reaches_running_one hsEq')
        have h3 := reaches_trans h2 (reaches_running_one hJump)
        refine ⟨sC + 1 + 1 + 1, ?_⟩
        simpa [Nat.add_assoc] using h3
      · simp only [hcz, ite_false] at hsem
        -- fallthrough reaches bodyPos
        have hbodyPc : preGoto.length + 3 = bodyPos := by
          simp only [preGoto, hbody, hbranch, List.length_append, List.length_cons,
            List.length_nil]
        have hFall : Step.step
            (coreState n fullB σ (ib.length + (cb.length + 2))
              ((st.push (.int cur)).push
                (if cond.eval (cur :: env) == 0 then Val.t else Val.nil))) =
            .running (coreState n fullB σ bodyPos (st.push (.int cur))) := by
          rw [hsGoto']
          rw [hbodyPc]
          simp [hcz, Val.isTruthy, Val.isNil, Val.t, Val.nil]
        -- body compiled suffix
        let postBody : List Nat := [178, 1] ++ (gotoBackB ++ [135])
        let preBody2 : List Nat := preGoto ++ (132 :: exitTarget % 256 :: exitTarget / 256 :: [])
        let sufBody : List Nat := bb ++ postBody
        have hpreLen : preBody2.length = bodyPos := by
          simp only [preBody2, preGoto, hbody, hbranch, List.length_append,
            List.length_cons, List.length_nil]
        have hbb' : compileExpr preBody2.length loopLocals body = some bb := by
          rw [hpreLen]; exact hbb
        have hfullBody : fullB = preBody2 ++ sufBody := by
          simp [fullB, preBody2, sufBody, postBody, preGoto, raw2, sufGoto,
            whileLoopBytes, gotoExitB, gotoBackB, List.append_assoc]
        have hBraw := reaches_compile body n preBody2 postBody loopLocals (cur :: env) σ
          (st.push (.int cur)) bb hlocalsLoop hbb'
        rcases hBraw with ⟨sB, hB⟩
        have hB' : Reaches sB
            (coreState n fullB σ bodyPos (st.push (.int cur)))
            (coreState n fullB σ (bodyPos + bb.length)
              ((st.push (.int cur)).push (.int (body.eval (cur :: env))))) := by
          have hL : coreState n fullB σ bodyPos (st.push (.int cur)) =
              coreState n (preBody2 ++ sufBody) σ preBody2.length (st.push (.int cur)) :=
            coreState_congr (n := n) (b1 := fullB) (b2 := preBody2 ++ sufBody)
              (pc1 := bodyPos) (pc2 := preBody2.length) hfullBody hpreLen.symm rfl
          have hEnd : preBody2.length + bb.length = bodyPos + bb.length := by omega
          have hR : coreState n fullB σ (bodyPos + bb.length)
                ((st.push (.int cur)).push (.int (body.eval (cur :: env)))) =
              coreState n (preBody2 ++ sufBody) σ (preBody2.length + bb.length)
                ((st.push (.int cur)).push (.int (body.eval (cur :: env)))) :=
            coreState_congr (n := n) (b1 := fullB) (b2 := preBody2 ++ sufBody)
              (pc1 := bodyPos + bb.length) (pc2 := preBody2.length + bb.length)
              hfullBody hEnd.symm rfl
          rw [hL, hR]
          exact hB
        -- cleanup stackSet 1
        let next : Int := body.eval (cur :: env)
        have hfullClean : fullB =
            (preBody2 ++ bb) ++ (178 :: 1 :: (gotoBackB ++ [135])) := by
          simp [fullB, preBody2, postBody, preGoto, raw2, sufGoto, sufBody,
            whileLoopBytes, gotoExitB, gotoBackB, List.append_assoc]
        have hsCleanRaw := step_stackSet1 n (preBody2 ++ bb) (gotoBackB ++ [135]) σ st
          (.int cur) (.int next)
        have hsClean' : Step.step
            (coreState n fullB σ (bodyPos + bb.length)
              ((st.push (.int cur)).push (.int (body.eval (cur :: env))))) =
            .running (coreState n fullB σ (bodyPos + bb.length + 2)
              (st.push (.int (body.eval (cur :: env))))) := by
          let rawC : List Nat := (preBody2 ++ bb) ++ (178 :: 1 :: (gotoBackB ++ [135]))
          have hL : coreState n fullB σ (bodyPos + bb.length)
                ((st.push (.int cur)).push (.int (body.eval (cur :: env)))) =
              coreState n rawC σ ((preBody2 ++ bb)).length
                ((st.push (.int cur)).push (.int (body.eval (cur :: env)))) :=
            coreState_congr (n := n) (b1 := fullB) (b2 := rawC)
              (pc1 := bodyPos + bb.length) (pc2 := (preBody2 ++ bb).length)
              hfullClean (by simp [List.length_append, hpreLen]) rfl
          have hR : coreState n fullB σ (bodyPos + bb.length + 2)
                (st.push (.int (body.eval (cur :: env)))) =
              coreState n rawC σ (((preBody2 ++ bb)).length + 2)
                (st.push (.int (body.eval (cur :: env)))) :=
            coreState_congr (n := n) (b1 := fullB) (b2 := rawC)
              (pc1 := bodyPos + bb.length + 2)
              (pc2 := (preBody2 ++ bb).length + 2)
              hfullClean (by simp [List.length_append, hpreLen]) rfl
          rw [hL, hR]
          exact hsCleanRaw
        -- goto loop header
        let gotoBackBytes : List Nat := 130 :: ib.length % 256 :: ib.length / 256 :: []
        let rawB : List Nat := ((preBody2 ++ bb) ++ [178, 1]) ++
          (130 :: ib.length % 256 :: ib.length / 256 :: [135])
        have hfullBack : fullB = rawB := by
          simp [fullB, rawB, gotoBackBytes, gotoBackB, preBody2, postBody, preGoto,
            raw2, sufGoto, whileLoopBytes, gotoExitB, List.append_assoc]
        have hsBackRaw := step_goto n ((preBody2 ++ bb) ++ [178, 1]) [135] σ
          (st.push (.int (body.eval (cur :: env)))) ib.length hHlt
        have hsBack' : Step.step
            (coreState n fullB σ (bodyPos + bb.length + 2)
              (st.push (.int (body.eval (cur :: env))))) =
            .running (coreState n fullB σ ib.length
              (st.push (.int (body.eval (cur :: env))))) := by
          have hpcIn : bodyPos + bb.length + 2 = ((preBody2 ++ bb) ++ [178, 1]).length := by
            simp [List.length_append, hpreLen, Nat.add_assoc]
          have hL : coreState n fullB σ (bodyPos + bb.length + 2)
                (st.push (.int (body.eval (cur :: env)))) =
              coreState n rawB σ (((preBody2 ++ bb) ++ [178, 1])).length
                (st.push (.int (body.eval (cur :: env)))) :=
            coreState_congr (n := n) (b1 := fullB) (b2 := rawB)
              (pc1 := bodyPos + bb.length + 2)
              (pc2 := ((preBody2 ++ bb) ++ [178, 1]).length)
              hfullBack hpcIn rfl
          have hR : coreState n fullB σ ib.length
                (st.push (.int (body.eval (cur :: env)))) =
              coreState n rawB σ ib.length
                (st.push (.int (body.eval (cur :: env)))) :=
            coreState_congr (n := n) (b1 := fullB) (b2 := rawB)
              (pc1 := ib.length) (pc2 := ib.length) hfullBack rfl rfl
          rw [hL, hR]
          exact hsBackRaw
        rcases ih (body.eval (cur :: env)) v hsem with ⟨sTail, hTail⟩
        have hpre := reaches_trans hC' (reaches_running_one hs0')
        have hpre2 := reaches_trans hpre (reaches_running_one hsEq')
        have hpre3 := reaches_trans hpre2 (reaches_running_one hFall)
        have hBodyRun := reaches_trans hpre3 hB'
        have hCleanRun := reaches_trans hBodyRun (reaches_running_one hsClean')
        have hBackRun := reaches_trans hCleanRun (reaches_running_one hsBack')
        have hAll := reaches_trans hBackRun hTail
        refine ⟨((sC + 1 + 1 + 1) + sB + 1 + 1) + sTail, ?_⟩
        simpa [Nat.add_assoc] using hAll

theorem compileWhile_correct_run
    (env : List Int) (init cond body : Expr) (fuel : Nat) (v : Int)
    (σ : State) (code : Code)
    (hcomp : compileWhileProgram env.length init cond body = some code)
    (hsem : whileEval env init cond body fuel = some v)
    (hD : σ.evalDepth + 1 ≤ defaultMaxEvalDepth) :
    ∃ steps, run_bc steps code (env.reverse.map Val.int) σ =
      .ret (.int v) (coreFinalState σ) := by
  unfold compileWhileProgram at hcomp
  cases hce : compileWhileExpr 0 (List.range env.length) init cond body with
  | none => simp [hce] at hcomp
  | some bytes =>
      simp only [hce, Option.some.injEq] at hcomp
      subst hcomp
      unfold compileWhileExpr at hce
      cases hib : compileExpr 0 (List.range env.length) init with
      | none => simp [hib] at hce
      | some ib =>
          simp only [hib, Nat.zero_add] at hce
          cases hcb : compileExpr ib.length
              (0 :: (List.range env.length).map (fun d => d + 1)) cond with
          | none => simp [hcb] at hce
          | some cb =>
              simp only [hcb, List.length_append, List.length_cons, List.length_nil] at hce
              cases hbb : compileExpr (ib.length + (cb.length + 2) + 3)
                  (0 :: (List.range env.length).map (fun d => d + 1)) body with
              | none => simp [hbb] at hce
              | some bb =>
                  simp only [hbb] at hce
                  split at hce
                  · rename_i hbounds
                    simp only [Option.some.injEq] at hce
                    have hb := hbounds
                    simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
                    have hHlt : ib.length < 65536 := hb.1
                    have hElt : ib.length + (cb ++ [192, 85]).length + 3 +
                        bb.length + 2 + 3 < 65536 := by
                      simpa [List.length_append, Nat.add_assoc] using hb.2
                    let loopLocals : List Nat :=
                      0 :: (List.range env.length).map (fun d => d + 1)
                    let exitTarget : Nat :=
                      ib.length + (cb ++ [192, 85]).length + 3 + bb.length + 2 + 3
                    let restB : List Nat :=
                      (cb ++ [192, 85]) ++
                        ((132 :: exitTarget % 256 :: exitTarget / 256 :: []) ++
                          (bb ++ ([178, 1] ++
                            (130 :: ib.length % 256 :: ib.length / 256 :: []))))
                    let fullB : List Nat := whileLoopBytes ib cb bb exitTarget ++ [135]
                    let stack0 : Array Val := (env.reverse.map Val.int).toArray
                    have hbytes : bytes = whileLoopBytes ib cb bb exitTarget := by
                      rw [← hce]
                      simp [whileLoopBytes, exitTarget, List.append_assoc]
                    have hfullEq : fullB = ib ++ (restB ++ [135]) := by
                      simp [fullB, whileLoopBytes, restB, exitTarget, List.append_assoc]
                    -- run initial expression
                    have hInitRaw := reaches_compile init env.length [] (restB ++ [135])
                      (List.range env.length) env σ stack0 ib
                      (initialLocalsMatch env) hib
                    rcases hInitRaw with ⟨sI, hI⟩
                    have hI' : Reaches sI
                        (coreState env.length fullB σ 0 stack0)
                        (coreState env.length fullB σ ib.length
                          (stack0.push (.int (init.eval env)))) := by
                      rw [hfullEq]
                      simpa [List.length_append] using hI
                    -- run loop
                    unfold whileEval at hsem
                    have hW := whileLoop_reaches env.length env cond body
                      (List.range env.length) stack0 σ ib cb bb
                      (ib.length + (cb ++ [192, 85]).length)
                      (ib.length + (cb ++ [192, 85]).length + 3)
                      exitTarget hcb (by simpa [List.length_append, Nat.add_assoc] using hbb) rfl rfl rfl hHlt hElt
                      (initialLocalsMatch env) fuel (init.eval env) v hsem
                    rcases hW with ⟨sW, hW'⟩
                    have hAll := reaches_trans hI' hW'
                    -- final ret
                    have hexitLen : exitTarget =
                        (whileLoopBytes ib cb bb exitTarget).length := by
                      simp [exitTarget, whileLoopBytes, List.length_append]
                      omega
                    have hfin : Step.step
                        (coreState env.length fullB σ exitTarget
                          (stack0.push (.int v))) =
                        .finished (.ret (.int v) (coreFinalState σ)) := by
                      have hstep := step_ret env.length
                        (whileLoopBytes ib cb bb exitTarget) [] σ stack0 v
                      have hL : coreState env.length fullB σ exitTarget
                            (stack0.push (.int v)) =
                          coreState env.length
                            (whileLoopBytes ib cb bb exitTarget ++
                              (Op.ret.byte :: [])) σ
                            (whileLoopBytes ib cb bb exitTarget).length
                            (stack0.push (.int v)) := by
                        apply coreState_congr
                        · simp [fullB, Op.byte]
                        · exact hexitLen
                        · rfl
                      rw [hL]
                      exact hstep
                    have hrun := run_of_reaches_finished hAll hfin
                    refine ⟨sI + sW + 1, ?_⟩
                    unfold run_bc
                    rw [hbytes]
                    rw [startState_compile (whileLoopBytes ib cb bb exitTarget)
                      env σ hD]
                    simp only
                    simpa [fullB, coreCode, coreState, stack0, List.map_reverse]
                      using hrun
                  · simp at hce


inductive LispExpr where
  | intExpr (e : Expr)
  | nilLit
  | tLit
  | ifTruthy (c t e : LispExpr)
deriving Repr, DecidableEq

namespace LispExpr

def eval (env : List Int) : LispExpr → Val
  | .intExpr e => .int (e.eval env)
  | .nilLit => .sym 0
  | .tLit => .sym 1
  | .ifTruthy c t e =>
      if (eval env c).isTruthy then eval env t else eval env e

end LispExpr

def compileLispExpr (base : Nat) (locals : List Nat) : LispExpr → Option (List Nat)
  | .intExpr e => compileExpr base locals e
  | .nilLit => some [193]
  | .tLit => some [194]
  | .ifTruthy c t e =>
      match compileLispExpr base locals c with
      | none => none
      | some cc =>
          let thenPos := base + cc.length + 3
          match compileLispExpr thenPos locals t with
          | none => none
          | some tb =>
              let jumpPos := thenPos + tb.length
              match compileLispExpr (jumpPos + 3) locals e with
              | none => none
              | some eb =>
                  let elseTarget := jumpPos + 3
                  let endTarget := elseTarget + eb.length
                  if elseTarget < 65536 && endTarget < 65536 then
                    some (cc ++ (131 :: elseTarget % 256 :: elseTarget / 256 ::
                      tb ++ (130 :: endTarget % 256 :: endTarget / 256 :: eb)))
                  else none

def compileLispProgram (n : Nat) (e : LispExpr) : Option Code :=
  match compileLispExpr 0 (List.range n) e with
  | some bytes => some (coreCode n (bytes ++ [135]))
  | none => none

theorem reaches_compileLisp (e : LispExpr) :
    ∀ (n : Nat) (pre post : List Nat) (locals : List Nat) (env : List Int)
      (σ : State) (st : Array Val) (bytes : List Nat),
      LocalsMatch st locals env →
      compileLispExpr pre.length locals e = some bytes →
      ∃ steps, Reaches steps
        (coreState n (pre ++ (bytes ++ post)) σ pre.length st)
        (coreState n (pre ++ (bytes ++ post)) σ
          (pre.length + bytes.length) (st.push (LispExpr.eval env e))) := by
  induction e with
  | intExpr e =>
      intro n pre post locals env σ st bytes hlocals hcomp
      simp only [compileLispExpr] at hcomp
      simpa [LispExpr.eval] using
        reaches_compile e n pre post locals env σ st bytes hlocals hcomp
  | nilLit =>
      intro n pre post locals env σ st bytes hlocals hcomp
      simp only [compileLispExpr, Option.some.injEq] at hcomp
      subst hcomp
      refine ⟨1, ?_⟩
      have hs := step_constNil n pre post σ st
      simpa [LispExpr.eval, Op.byte] using reaches_running_one hs
  | tLit =>
      intro n pre post locals env σ st bytes hlocals hcomp
      simp only [compileLispExpr, Option.some.injEq] at hcomp
      subst hcomp
      refine ⟨1, ?_⟩
      have hs := step_constT n pre post σ st
      simpa [LispExpr.eval, Op.byte] using reaches_running_one hs
  | ifTruthy c t e ihC ihT ihE =>
      intro n pre post locals env σ st bytes hlocals hcomp
      simp only [compileLispExpr] at hcomp
      cases hcc : compileLispExpr pre.length locals c with
      | none => simp [hcc] at hcomp
      | some cc =>
          simp only [hcc] at hcomp
          generalize hthenpos : pre.length + cc.length + 3 = thenPos at hcomp
          cases hct : compileLispExpr thenPos locals t with
          | none => simp [hct] at hcomp
          | some tb =>
              simp only [hct] at hcomp
              generalize helsepos : thenPos + tb.length + 3 = elseTarget at hcomp
              cases hce : compileLispExpr elseTarget locals e with
              | none => simp [hce] at hcomp
              | some eb =>
                  simp only [hce] at hcomp
                  generalize hendpos : elseTarget + eb.length = endTarget at hcomp
                  by_cases hbounds :
                      (decide (elseTarget < 65536) && decide (endTarget < 65536)) = true
                  · simp only [hbounds, ite_true, Option.some.injEq] at hcomp
                    subst hcomp
                    have hElseLt : elseTarget < 65536 := by
                      have h := hbounds
                      simp [Bool.and_eq_true, decide_eq_true_eq] at h
                      exact h.1
                    have hEndLt : endTarget < 65536 := by
                      have h := hbounds
                      simp [Bool.and_eq_true, decide_eq_true_eq] at h
                      exact h.2
                    have hThenR : thenPos = pre.length + cc.length + 3 := hthenpos.symm
                    have hElseR : elseTarget = thenPos + tb.length + 3 := helsepos.symm
                    have hEndR : endTarget = elseTarget + eb.length := hendpos.symm
                    let gotoNilB : List Nat :=
                      131 :: elseTarget % 256 :: elseTarget / 256 :: []
                    let gotoEndB : List Nat :=
                      130 :: endTarget % 256 :: endTarget / 256 :: []
                    let bodyBytes : List Nat :=
                      cc ++ (gotoNilB ++ (tb ++ (gotoEndB ++ eb)))
                    change ∃ steps,
                      Reaches steps
                        (coreState n (pre ++ (bodyBytes ++ post)) σ pre.length st)
                        (coreState n (pre ++ (bodyBytes ++ post)) σ
                          (pre.length + bodyBytes.length)
                          (st.push (LispExpr.eval env (.ifTruthy c t e))))
                    -- Run the condition expression.
                    have hCraw := ihC n pre
                      ((gotoNilB ++ (tb ++ (gotoEndB ++ eb))) ++ post)
                      locals env σ st cc hlocals hcc
                    rcases hCraw with ⟨sC, hC⟩
                    have hC' : Reaches sC
                        (coreState n (pre ++ (bodyBytes ++ post)) σ pre.length st)
                        (coreState n (pre ++ (bodyBytes ++ post)) σ
                          (pre.length + cc.length)
                          (st.push (LispExpr.eval env c))) := by
                      simpa [bodyBytes, gotoNilB, gotoEndB, List.append_assoc,
                        hThenR, hElseR, hEndR] using hC
                    -- goto-if-nil tests the Lisp truthiness of the condition.
                    have hsGoto := step_gotoIfNil n (pre ++ cc)
                      (tb ++ (gotoEndB ++ eb ++ post)) σ st
                      (LispExpr.eval env c) elseTarget hElseLt
                    have hsGoto' : Step.step
                        (coreState n (pre ++ (bodyBytes ++ post)) σ
                          (pre.length + cc.length)
                          (st.push (LispExpr.eval env c))) =
                        if (LispExpr.eval env c).isNil then
                          .running (coreState n (pre ++ (bodyBytes ++ post)) σ
                            elseTarget st)
                        else
                          .running (coreState n (pre ++ (bodyBytes ++ post)) σ
                            (pre.length + cc.length + 3) st) := by
                      simpa [bodyBytes, gotoNilB, gotoEndB, List.append_assoc,
                        List.length_append, Nat.add_assoc, hThenR, hElseR, hEndR]
                        using hsGoto
                    have hendLen : endTarget = pre.length + bodyBytes.length := by
                      simp only [hEndR, hElseR, hThenR, bodyBytes, gotoNilB, gotoEndB,
                        List.length_append, List.length_cons, List.length_nil]
                      omega
                    by_cases hnil : (LispExpr.eval env c).isNil = true
                    · -- nil: condition is false, so jump to the else branch
                      have hElseState : Step.step
                          (coreState n (pre ++ (bodyBytes ++ post)) σ
                            (pre.length + cc.length)
                            (st.push (LispExpr.eval env c))) =
                          .running (coreState n (pre ++ (bodyBytes ++ post)) σ
                            elseTarget st) := by
                        rw [hsGoto']
                        simp [hnil]
                      let elsePrefix : List Nat :=
                        pre ++ cc ++ gotoNilB ++ tb ++ gotoEndB
                      have hElseLen : elsePrefix.length = elseTarget := by
                        simp only [elsePrefix, gotoNilB, gotoEndB, hElseR, hThenR,
                          List.length_append, List.length_cons, List.length_nil]
                      have hce' : compileLispExpr elsePrefix.length locals e = some eb := by
                        rw [hElseLen]
                        exact hce
                      have hEraw := ihE n elsePrefix post locals env σ st eb
                        hlocals hce'
                      rcases hEraw with ⟨sE, hE⟩
                      have hE' : Reaches sE
                          (coreState n (pre ++ (bodyBytes ++ post)) σ elseTarget st)
                          (coreState n (pre ++ (bodyBytes ++ post)) σ
                            (elseTarget + eb.length)
                            (st.push (LispExpr.eval env e))) := by
                        simpa [elsePrefix, bodyBytes, gotoNilB, gotoEndB,
                          List.append_assoc, List.length_append, hThenR, hElseR,
                          hEndR, hElseLen, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hE
                      have hBranchRun : Reaches (1 + sE)
                          (coreState n (pre ++ (bodyBytes ++ post)) σ
                            (pre.length + cc.length)
                            (st.push (LispExpr.eval env c)))
                          (coreState n (pre ++ (bodyBytes ++ post)) σ
                            (elseTarget + eb.length)
                            (st.push (LispExpr.eval env e))) :=
                        reaches_trans (reaches_running_one hElseState) hE'
                      have hAll := reaches_trans hC' hBranchRun
                      refine ⟨sC + (1 + sE), ?_⟩
                      rw [← hEndR] at hAll
                      rw [← hendLen]
                      simpa [LispExpr.eval, Val.isTruthy, hnil] using hAll
                    · -- non-nil: condition is truthy, so fall through to then
                      have hnilF : (LispExpr.eval env c).isNil = false := by
                        cases h : (LispExpr.eval env c).isNil <;> simp_all
                      have hThenState : Step.step
                          (coreState n (pre ++ (bodyBytes ++ post)) σ
                            (pre.length + cc.length)
                            (st.push (LispExpr.eval env c))) =
                          .running (coreState n (pre ++ (bodyBytes ++ post)) σ
                            thenPos st) := by
                        rw [hsGoto']
                        simp [hnilF, hThenR]
                      let thenPrefix : List Nat := pre ++ cc ++ gotoNilB
                      let postT : List Nat := gotoEndB ++ (eb ++ post)
                      have hThenLen : thenPrefix.length = thenPos := by
                        simp only [thenPrefix, gotoNilB, hThenR,
                          List.length_append, List.length_cons, List.length_nil]
                      have hct' : compileLispExpr thenPrefix.length locals t = some tb := by
                        rw [hThenLen]
                        exact hct
                      have hTraw := ihT n thenPrefix postT locals env σ st tb
                        hlocals hct'
                      rcases hTraw with ⟨sT, hT⟩
                      have hT' : Reaches sT
                          (coreState n (pre ++ (bodyBytes ++ post)) σ thenPos st)
                          (coreState n (pre ++ (bodyBytes ++ post)) σ
                            (thenPos + tb.length)
                            (st.push (LispExpr.eval env t))) := by
                        simpa [thenPrefix, postT, bodyBytes, gotoNilB, gotoEndB,
                          List.append_assoc, hThenR, hElseR, hEndR, hThenLen,
                          Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hT
                      let jumpPrefix : List Nat := thenPrefix ++ tb
                      have hGo := step_goto n jumpPrefix (eb ++ post) σ
                        (st.push (LispExpr.eval env t)) endTarget hEndLt
                      have hpc : jumpPrefix.length = thenPos + tb.length := by
                        simp only [jumpPrefix, List.length_append]
                        rw [hThenLen]
                      have hGo' : Step.step
                          (coreState n (pre ++ (bodyBytes ++ post)) σ
                            (thenPos + tb.length)
                            (st.push (LispExpr.eval env t))) =
                          .running (coreState n (pre ++ (bodyBytes ++ post)) σ
                            endTarget (st.push (LispExpr.eval env t))) := by
                        simpa [jumpPrefix, thenPrefix, bodyBytes, gotoNilB, gotoEndB,
                          List.append_assoc, List.length_append, hThenR, hElseR,
                          hEndR, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, hpc] using hGo
                      have hBranchRun : Reaches (1 + (sT + 1))
                          (coreState n (pre ++ (bodyBytes ++ post)) σ
                            (pre.length + cc.length)
                            (st.push (LispExpr.eval env c)))
                          (coreState n (pre ++ (bodyBytes ++ post)) σ
                            endTarget (st.push (LispExpr.eval env t))) := by
                        have h1 := reaches_trans (reaches_running_one hThenState) hT'
                        exact reaches_trans (n := 1 + sT) (m := 1) h1 (reaches_running_one hGo')
                      have hAll := reaches_trans hC' hBranchRun
                      refine ⟨sC + (1 + (sT + 1)), ?_⟩
                      rw [← hendLen]
                      simpa [LispExpr.eval, Val.isTruthy, hnilF] using hAll

                  · simp [hbounds] at hcomp

/-- End-to-end correctness for the Lisp truthiness/symbol-condition layer:
a successfully compiled program returns its Lisp value (nil, t, or int),
with conditionals branching on actual nil-ness / truthiness. -/
theorem compileLisp_correct_run (e : LispExpr) (env : List Int) (σ : State)
    (code : Code)
    (hcomp : compileLispProgram env.length e = some code)
    (hD : σ.evalDepth + 1 ≤ defaultMaxEvalDepth) :
    ∃ fuel, run_bc fuel code (env.reverse.map Val.int) σ =
      .ret (LispExpr.eval env e) (coreFinalState σ) := by
  unfold compileLispProgram at hcomp
  cases hce : compileLispExpr 0 (List.range env.length) e with
  | none => simp [hce] at hcomp
  | some bytes =>
      simp only [hce, Option.some.injEq] at hcomp
      subst hcomp
      rcases reaches_compileLisp e env.length [] [135] (List.range env.length)
          env σ (env.reverse.map Val.int).toArray bytes
          (initialLocalsMatch env) hce with
        ⟨n, hreach⟩
      have hreach' : Reaches n
          (coreState env.length (bytes ++ [135]) σ 0
            (env.reverse.map Val.int).toArray)
          (coreState env.length (bytes ++ [135]) σ bytes.length
            ((env.reverse.map Val.int).toArray.push (LispExpr.eval env e))) := by
        simpa using hreach
      have hfin : Step.step
          (coreState env.length (bytes ++ [135]) σ bytes.length
            ((env.reverse.map Val.int).toArray.push (LispExpr.eval env e))) =
          .finished (.ret (LispExpr.eval env e) (coreFinalState σ)) := by
        simpa [Op.byte] using step_ret_val env.length bytes [] σ
          (env.reverse.map Val.int).toArray (LispExpr.eval env e)
      have hrun := run_of_reaches_finished hreach' hfin
      refine ⟨n + 1, ?_⟩
      unfold run_bc
      rw [startState_compile bytes env σ hD]
      simp only
      simpa [coreCode, coreState] using hrun

end Core

end LeanElc
