import LeanElc.Semantics.Run

namespace LeanElc

/-- A minimal source-level Core expression: closed integer arithmetic with
unary/binary operations.  Variables and control forms can be added without
changing the compiler/semantics interface below. -/
inductive Core.Expr where
  | zero
  | add1 (a : Core.Expr)
  | sub1 (a : Core.Expr)
  | neg (a : Core.Expr)
  | plus (a b : Core.Expr)
  | diff (a b : Core.Expr)
  | mult (a b : Core.Expr)
  | max (a b : Core.Expr)
  | min (a b : Core.Expr)
deriving Repr, DecidableEq

namespace Core

/-- Big-step semantics of the minimal Core expression language. -/
def Expr.eval : Expr → Int
  | .zero => 0
  | .add1 a => a.eval + 1
  | .sub1 a => a.eval - 1
  | .neg a => -(a.eval)
  | .plus a b => a.eval + b.eval
  | .diff a b => a.eval - b.eval
  | .mult a b => a.eval * b.eval
  | .max a b => if a.eval ≥ b.eval then a.eval else b.eval
  | .min a b => if a.eval ≤ b.eval then a.eval else b.eval

/-- Target stack-machine instruction subset used by the Core compiler. -/
inductive Op where
  | const0 | add1 | sub1 | negate | plus | diff | mult | max | min | ret
deriving Repr, DecidableEq

namespace Op

def byte : Op → Nat
  | .const0 => 192 | .add1 => 84 | .sub1 => 83 | .negate => 91
  | .plus => 92 | .diff => 90 | .mult => 95 | .max => 93 | .min => 94
  | .ret => 135

def instr : Op → Instr
  | .const0 => .constant 0 | .add1 => .add1 | .sub1 => .sub1 | .negate => .negate
  | .plus => .plus | .diff => .diff | .mult => .mult | .max => .max | .min => .min
  | .ret => .ret

end Op

def passBytes (xs : List Nat) : ByteArray :=
  ByteArray.mk (xs.map UInt8.ofNat).toArray

/-- A code object with the single constant `0` used by the Core subset. -/
def coreCode (bytes : List Nat) : Code :=
  { args := ArgDesc.ofBits 0
  , bytes := passBytes bytes
  , consts := #[.int 0]
  , maxdepth := 1024 }

/-- One-frame machine state for running a Core code body. -/
def coreState (bytes : List Nat) (σ : State) (pc : Nat) (st : Array Val) : State :=
  { heap := σ.heap, syms := σ.syms,
    frames := [{ code := coreCode bytes, pc := pc, stack := st,
                 frameId := σ.nextFrameId, specBase := σ.specpdl.length }],
    specpdl := σ.specpdl, evalDepth := σ.evalDepth + 1,
    mode := .run, nextFrameId := σ.nextFrameId + 1 }

/-- Final state after returning from the single frame. -/
def coreFinalState (σ : State) : State :=
  { heap := σ.heap, syms := σ.syms, frames := [],
    specpdl := σ.specpdl, evalDepth := σ.evalDepth, mode := .run,
    nextFrameId := σ.nextFrameId + 1 }

/-- Compile a Core expression to the one-byte instruction subset. -/
def compileBytes : Expr → List Nat
  | .zero => [Op.const0.byte]
  | .add1 a => compileBytes a ++ [Op.add1.byte]
  | .sub1 a => compileBytes a ++ [Op.sub1.byte]
  | .neg a => compileBytes a ++ [Op.negate.byte]
  | .plus a b => compileBytes a ++ (compileBytes b ++ [Op.plus.byte])
  | .diff a b => compileBytes a ++ (compileBytes b ++ [Op.diff.byte])
  | .mult a b => compileBytes a ++ (compileBytes b ++ [Op.mult.byte])
  | .max a b => compileBytes a ++ (compileBytes b ++ [Op.max.byte])
  | .min a b => compileBytes a ++ (compileBytes b ++ [Op.min.byte])

def compileSteps (e : Expr) : Nat := (compileBytes e).length

/-- Compile a Core expression into a complete zero-argument bytecode object. -/
def compileCode (e : Expr) : Code := coreCode (compileBytes e ++ [Op.ret.byte])

/-- Decoding one generated Core instruction after an arbitrary byte prefix. -/
theorem decodeAt_append (pre suf : List Nat) (op : Op) :
    Code.decodeAt (coreCode (pre ++ op.byte :: suf)) pre.length =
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

theorem coreCode_consts_size (bytes : List Nat) : (coreCode bytes).consts.size = 1 := rfl
theorem coreCode_consts_eq (bytes : List Nat) : (coreCode bytes).consts = #[.int 0] := rfl

theorem step_const0 (pre suf : List Nat) (σ : State) (st : Array Val) :
    Step.step (coreState (pre ++ Op.const0.byte :: suf) σ pre.length st) =
      .running (coreState (pre ++ Op.const0.byte :: suf) σ (pre.length + 1)
        (st.push (.int 0))) := by
  simp [Step.step, coreState, Op.instr, decodeAt_append, Step.execInstr, Step.setHead,
    Frame.push, coreCode_consts_size, coreCode_consts_eq]

theorem step_add1 (pre suf : List Nat) (σ : State) (st : Array Val) (x : Int) :
    Step.step (coreState (pre ++ Op.add1.byte :: suf) σ pre.length (st.push (.int x))) =
      .running (coreState (pre ++ Op.add1.byte :: suf) σ (pre.length + 1)
        (st.push (.int (x + 1)))) := by
  simp only [Step.step, coreState, Op.instr, decodeAt_append, Step.execInstr, Step.execPrim1]
  simp only [popN_one_push]
  simp [Step.setHead, Step.applyPrimOutcome, Frame.push, Prim.primAdd1, Prim.value]

theorem step_sub1 (pre suf : List Nat) (σ : State) (st : Array Val) (x : Int) :
    Step.step (coreState (pre ++ Op.sub1.byte :: suf) σ pre.length (st.push (.int x))) =
      .running (coreState (pre ++ Op.sub1.byte :: suf) σ (pre.length + 1)
        (st.push (.int (x - 1)))) := by
  simp only [Step.step, coreState, Op.instr, decodeAt_append, Step.execInstr, Step.execPrim1]
  simp only [popN_one_push]
  simp [Step.setHead, Step.applyPrimOutcome, Frame.push, Prim.primSub1, Prim.value]

theorem step_negate (pre suf : List Nat) (σ : State) (st : Array Val) (x : Int) :
    Step.step (coreState (pre ++ Op.negate.byte :: suf) σ pre.length (st.push (.int x))) =
      .running (coreState (pre ++ Op.negate.byte :: suf) σ (pre.length + 1)
        (st.push (.int (-x)))) := by
  simp only [Step.step, coreState, Op.instr, decodeAt_append, Step.execInstr, Step.execPrim1]
  simp only [popN_one_push]
  simp [Step.setHead, Step.applyPrimOutcome, Frame.push, Prim.primNegate, Prim.value]

theorem step_plus (pre suf : List Nat) (σ : State) (st : Array Val) (a b : Int) :
    Step.step (coreState (pre ++ Op.plus.byte :: suf) σ pre.length
        ((st.push (.int a)).push (.int b))) =
      .running (coreState (pre ++ Op.plus.byte :: suf) σ (pre.length + 1)
        (st.push (.int (a + b)))) := by
  simp only [Step.step, coreState, Op.instr, decodeAt_append, Step.execInstr, Step.execPrim2]
  simp only [popN_two_push]
  simp [Step.setHead, Step.applyPrimOutcome, Frame.push, Prim.primPlus, Prim.primPlus.go, Prim.value]

theorem step_diff (pre suf : List Nat) (σ : State) (st : Array Val) (a b : Int) :
    Step.step (coreState (pre ++ Op.diff.byte :: suf) σ pre.length
        ((st.push (.int a)).push (.int b))) =
      .running (coreState (pre ++ Op.diff.byte :: suf) σ (pre.length + 1)
        (st.push (.int (a - b)))) := by
  simp only [Step.step, coreState, Op.instr, decodeAt_append, Step.execInstr, Step.execPrim2]
  simp only [popN_two_push]
  simp [Step.setHead, Step.applyPrimOutcome, Frame.push, Prim.primDiff, Prim.primDiff.go, Prim.value]

theorem step_mult (pre suf : List Nat) (σ : State) (st : Array Val) (a b : Int) :
    Step.step (coreState (pre ++ Op.mult.byte :: suf) σ pre.length
        ((st.push (.int a)).push (.int b))) =
      .running (coreState (pre ++ Op.mult.byte :: suf) σ (pre.length + 1)
        (st.push (.int (a * b)))) := by
  simp only [Step.step, coreState, Op.instr, decodeAt_append, Step.execInstr, Step.execPrim2]
  simp only [popN_two_push]
  simp [Step.setHead, Step.applyPrimOutcome, Frame.push, Prim.primMult, Prim.primMult.go, Prim.value]

theorem step_max (pre suf : List Nat) (σ : State) (st : Array Val) (a b : Int) :
    Step.step (coreState (pre ++ Op.max.byte :: suf) σ pre.length
        ((st.push (.int a)).push (.int b))) =
      .running (coreState (pre ++ Op.max.byte :: suf) σ (pre.length + 1)
        (st.push (.int (if a ≥ b then a else b)))) := by
  simp only [Step.step, coreState, Op.instr, decodeAt_append, Step.execInstr, Step.execPrim2]
  simp only [popN_two_push]
  simp [Step.setHead, Step.applyPrimOutcome, Frame.push, Prim.primMax, Prim.value]

theorem step_min (pre suf : List Nat) (σ : State) (st : Array Val) (a b : Int) :
    Step.step (coreState (pre ++ Op.min.byte :: suf) σ pre.length
        ((st.push (.int a)).push (.int b))) =
      .running (coreState (pre ++ Op.min.byte :: suf) σ (pre.length + 1)
        (st.push (.int (if a ≤ b then a else b)))) := by
  simp only [Step.step, coreState, Op.instr, decodeAt_append, Step.execInstr, Step.execPrim2]
  simp only [popN_two_push]
  simp [Step.setHead, Step.applyPrimOutcome, Frame.push, Prim.primMin, Prim.value]

theorem step_ret (pre suf : List Nat) (σ : State) (st : Array Val) (x : Int) :
    Step.step (coreState (pre ++ Op.ret.byte :: suf) σ pre.length (st.push (.int x))) =
      .finished (.ret (.int x) (coreFinalState σ)) := by
  simp [Step.step, coreState, Op.instr, decodeAt_append, Step.execInstr, Step.setHead,
    Frame.pop?, Array.back?_push, coreFinalState]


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

/-- The compiler is compositional over every surrounding byte prefix and
suffix: executing the compiled expression from an arbitrary stack leaves its
value on top and advances by exactly `compileSteps e` instructions. -/
theorem reaches_compile (e : Expr) :
    ∀ (pre post : List Nat) (σ : State) (st : Array Val),
      Reaches (compileSteps e)
        (coreState (pre ++ (compileBytes e ++ post)) σ pre.length st)
        (coreState (pre ++ (compileBytes e ++ post)) σ
          (pre.length + compileSteps e) (st.push (.int (e.eval)))) := by
  induction e with
  | zero =>
      intro pre post σ st
      have hs := step_const0 pre post σ st
      simpa [compileSteps, compileBytes, Expr.eval] using reaches_running_one hs
  | add1 a ih =>
      intro pre post σ st
      have hA := ih pre ([Op.add1.byte] ++ post) σ st
      have hA' : Reaches (compileSteps a)
          (coreState (pre ++ (compileBytes (.add1 a) ++ post)) σ pre.length st)
          (coreState (pre ++ (compileBytes (.add1 a) ++ post)) σ
            (pre.length + compileSteps a) (st.push (.int a.eval))) := by
        simpa [compileBytes, List.append_assoc] using hA
      have hstep := step_add1 (pre ++ compileBytes a) post σ st a.eval
      have hstep' : Step.step
          (coreState (pre ++ (compileBytes (.add1 a) ++ post)) σ
            (pre.length + compileSteps a) (st.push (.int a.eval))) =
          .running (coreState (pre ++ (compileBytes (.add1 a) ++ post)) σ
            (pre.length + compileSteps a + 1) (st.push (.int (a.eval + 1)))) := by
        simpa [compileBytes, List.append_assoc, List.length_append, compileSteps, Nat.add_assoc] using hstep
      have htot := reaches_trans hA' (reaches_running_one hstep')
      simpa [compileSteps, compileBytes, List.length_append, Expr.eval, Nat.add_assoc] using htot
  | sub1 a ih =>
      intro pre post σ st
      have hA := ih pre ([Op.sub1.byte] ++ post) σ st
      have hA' : Reaches (compileSteps a)
          (coreState (pre ++ (compileBytes (.sub1 a) ++ post)) σ pre.length st)
          (coreState (pre ++ (compileBytes (.sub1 a) ++ post)) σ
            (pre.length + compileSteps a) (st.push (.int a.eval))) := by
        simpa [compileBytes, List.append_assoc] using hA
      have hstep := step_sub1 (pre ++ compileBytes a) post σ st a.eval
      have hstep' : Step.step
          (coreState (pre ++ (compileBytes (.sub1 a) ++ post)) σ
            (pre.length + compileSteps a) (st.push (.int a.eval))) =
          .running (coreState (pre ++ (compileBytes (.sub1 a) ++ post)) σ
            (pre.length + compileSteps a + 1) (st.push (.int (a.eval - 1)))) := by
        simpa [compileBytes, List.append_assoc, List.length_append, compileSteps, Nat.add_assoc] using hstep
      have htot := reaches_trans hA' (reaches_running_one hstep')
      simpa [compileSteps, compileBytes, List.length_append, Expr.eval, Nat.add_assoc] using htot
  | neg a ih =>
      intro pre post σ st
      have hA := ih pre ([Op.negate.byte] ++ post) σ st
      have hA' : Reaches (compileSteps a)
          (coreState (pre ++ (compileBytes (.neg a) ++ post)) σ pre.length st)
          (coreState (pre ++ (compileBytes (.neg a) ++ post)) σ
            (pre.length + compileSteps a) (st.push (.int a.eval))) := by
        simpa [compileBytes, List.append_assoc] using hA
      have hstep := step_negate (pre ++ compileBytes a) post σ st a.eval
      have hstep' : Step.step
          (coreState (pre ++ (compileBytes (.neg a) ++ post)) σ
            (pre.length + compileSteps a) (st.push (.int a.eval))) =
          .running (coreState (pre ++ (compileBytes (.neg a) ++ post)) σ
            (pre.length + compileSteps a + 1) (st.push (.int (-a.eval)))) := by
        simpa [compileBytes, List.append_assoc, List.length_append, compileSteps, Nat.add_assoc] using hstep
      have htot := reaches_trans hA' (reaches_running_one hstep')
      simpa [compileSteps, compileBytes, List.length_append, Expr.eval, Nat.add_assoc] using htot
  | plus a b ihA ihB =>
      intro pre post σ st
      have hA := ihA pre ((compileBytes b ++ [Op.plus.byte]) ++ post) σ st
      have hA' : Reaches (compileSteps a)
          (coreState (pre ++ (compileBytes (.plus a b) ++ post)) σ pre.length st)
          (coreState (pre ++ (compileBytes (.plus a b) ++ post)) σ
            (pre.length + compileSteps a) (st.push (.int a.eval))) := by
        simpa [compileBytes, List.append_assoc] using hA
      have hB := ihB (pre ++ compileBytes a) ([Op.plus.byte] ++ post) σ
        (st.push (.int a.eval))
      have hB' : Reaches (compileSteps b)
          (coreState (pre ++ (compileBytes (.plus a b) ++ post)) σ
            (pre.length + compileSteps a) (st.push (.int a.eval)))
          (coreState (pre ++ (compileBytes (.plus a b) ++ post)) σ
            (pre.length + compileSteps a + compileSteps b)
            ((st.push (.int a.eval)).push (.int b.eval))) := by
        simpa [compileBytes, List.append_assoc, List.length_append, compileSteps, Nat.add_assoc] using hB
      have hAB := reaches_trans hA' hB'
      have hstep := step_plus (pre ++ compileBytes a ++ compileBytes b) post σ st a.eval b.eval
      have hstep' : Step.step
          (coreState (pre ++ (compileBytes (.plus a b) ++ post)) σ
            (pre.length + compileSteps a + compileSteps b)
            ((st.push (.int a.eval)).push (.int b.eval))) =
          .running (coreState (pre ++ (compileBytes (.plus a b) ++ post)) σ
            (pre.length + compileSteps a + compileSteps b + 1)
            (st.push (.int (a.eval + b.eval)))) := by
        simpa [compileBytes, List.append_assoc, List.length_append, compileSteps, Nat.add_assoc] using hstep
      have htot := reaches_trans hAB (reaches_running_one hstep')
      simpa [compileSteps, compileBytes, List.length_append, Expr.eval, Nat.add_assoc] using htot
  | diff a b ihA ihB =>
      intro pre post σ st
      have hA := ihA pre ((compileBytes b ++ [Op.diff.byte]) ++ post) σ st
      have hA' : Reaches (compileSteps a)
          (coreState (pre ++ (compileBytes (.diff a b) ++ post)) σ pre.length st)
          (coreState (pre ++ (compileBytes (.diff a b) ++ post)) σ
            (pre.length + compileSteps a) (st.push (.int a.eval))) := by
        simpa [compileBytes, List.append_assoc] using hA
      have hB := ihB (pre ++ compileBytes a) ([Op.diff.byte] ++ post) σ
        (st.push (.int a.eval))
      have hB' : Reaches (compileSteps b)
          (coreState (pre ++ (compileBytes (.diff a b) ++ post)) σ
            (pre.length + compileSteps a) (st.push (.int a.eval)))
          (coreState (pre ++ (compileBytes (.diff a b) ++ post)) σ
            (pre.length + compileSteps a + compileSteps b)
            ((st.push (.int a.eval)).push (.int b.eval))) := by
        simpa [compileBytes, List.append_assoc, List.length_append, compileSteps, Nat.add_assoc] using hB
      have hAB := reaches_trans hA' hB'
      have hstep := step_diff (pre ++ compileBytes a ++ compileBytes b) post σ st a.eval b.eval
      have hstep' : Step.step
          (coreState (pre ++ (compileBytes (.diff a b) ++ post)) σ
            (pre.length + compileSteps a + compileSteps b)
            ((st.push (.int a.eval)).push (.int b.eval))) =
          .running (coreState (pre ++ (compileBytes (.diff a b) ++ post)) σ
            (pre.length + compileSteps a + compileSteps b + 1)
            (st.push (.int (a.eval - b.eval)))) := by
        simpa [compileBytes, List.append_assoc, List.length_append, compileSteps, Nat.add_assoc] using hstep
      have htot := reaches_trans hAB (reaches_running_one hstep')
      simpa [compileSteps, compileBytes, List.length_append, Expr.eval, Nat.add_assoc] using htot
  | mult a b ihA ihB =>
      intro pre post σ st
      have hA := ihA pre ((compileBytes b ++ [Op.mult.byte]) ++ post) σ st
      have hA' : Reaches (compileSteps a)
          (coreState (pre ++ (compileBytes (.mult a b) ++ post)) σ pre.length st)
          (coreState (pre ++ (compileBytes (.mult a b) ++ post)) σ
            (pre.length + compileSteps a) (st.push (.int a.eval))) := by
        simpa [compileBytes, List.append_assoc] using hA
      have hB := ihB (pre ++ compileBytes a) ([Op.mult.byte] ++ post) σ
        (st.push (.int a.eval))
      have hB' : Reaches (compileSteps b)
          (coreState (pre ++ (compileBytes (.mult a b) ++ post)) σ
            (pre.length + compileSteps a) (st.push (.int a.eval)))
          (coreState (pre ++ (compileBytes (.mult a b) ++ post)) σ
            (pre.length + compileSteps a + compileSteps b)
            ((st.push (.int a.eval)).push (.int b.eval))) := by
        simpa [compileBytes, List.append_assoc, List.length_append, compileSteps, Nat.add_assoc] using hB
      have hAB := reaches_trans hA' hB'
      have hstep := step_mult (pre ++ compileBytes a ++ compileBytes b) post σ st a.eval b.eval
      have hstep' : Step.step
          (coreState (pre ++ (compileBytes (.mult a b) ++ post)) σ
            (pre.length + compileSteps a + compileSteps b)
            ((st.push (.int a.eval)).push (.int b.eval))) =
          .running (coreState (pre ++ (compileBytes (.mult a b) ++ post)) σ
            (pre.length + compileSteps a + compileSteps b + 1)
            (st.push (.int (a.eval * b.eval)))) := by
        simpa [compileBytes, List.append_assoc, List.length_append, compileSteps, Nat.add_assoc] using hstep
      have htot := reaches_trans hAB (reaches_running_one hstep')
      simpa [compileSteps, compileBytes, List.length_append, Expr.eval, Nat.add_assoc] using htot
  | max a b ihA ihB =>
      intro pre post σ st
      have hA := ihA pre ((compileBytes b ++ [Op.max.byte]) ++ post) σ st
      have hA' : Reaches (compileSteps a)
          (coreState (pre ++ (compileBytes (.max a b) ++ post)) σ pre.length st)
          (coreState (pre ++ (compileBytes (.max a b) ++ post)) σ
            (pre.length + compileSteps a) (st.push (.int a.eval))) := by
        simpa [compileBytes, List.append_assoc] using hA
      have hB := ihB (pre ++ compileBytes a) ([Op.max.byte] ++ post) σ
        (st.push (.int a.eval))
      have hB' : Reaches (compileSteps b)
          (coreState (pre ++ (compileBytes (.max a b) ++ post)) σ
            (pre.length + compileSteps a) (st.push (.int a.eval)))
          (coreState (pre ++ (compileBytes (.max a b) ++ post)) σ
            (pre.length + compileSteps a + compileSteps b)
            ((st.push (.int a.eval)).push (.int b.eval))) := by
        simpa [compileBytes, List.append_assoc, List.length_append, compileSteps, Nat.add_assoc] using hB
      have hAB := reaches_trans hA' hB'
      have hstep := step_max (pre ++ compileBytes a ++ compileBytes b) post σ st a.eval b.eval
      have hstep' : Step.step
          (coreState (pre ++ (compileBytes (.max a b) ++ post)) σ
            (pre.length + compileSteps a + compileSteps b)
            ((st.push (.int a.eval)).push (.int b.eval))) =
          .running (coreState (pre ++ (compileBytes (.max a b) ++ post)) σ
            (pre.length + compileSteps a + compileSteps b + 1)
            (st.push (.int (if a.eval ≥ b.eval then a.eval else b.eval)))) := by
        simpa [compileBytes, List.append_assoc, List.length_append, compileSteps, Nat.add_assoc] using hstep
      have htot := reaches_trans hAB (reaches_running_one hstep')
      simpa [compileSteps, compileBytes, List.length_append, Expr.eval, Nat.add_assoc] using htot
  | min a b ihA ihB =>
      intro pre post σ st
      have hA := ihA pre ((compileBytes b ++ [Op.min.byte]) ++ post) σ st
      have hA' : Reaches (compileSteps a)
          (coreState (pre ++ (compileBytes (.min a b) ++ post)) σ pre.length st)
          (coreState (pre ++ (compileBytes (.min a b) ++ post)) σ
            (pre.length + compileSteps a) (st.push (.int a.eval))) := by
        simpa [compileBytes, List.append_assoc] using hA
      have hB := ihB (pre ++ compileBytes a) ([Op.min.byte] ++ post) σ
        (st.push (.int a.eval))
      have hB' : Reaches (compileSteps b)
          (coreState (pre ++ (compileBytes (.min a b) ++ post)) σ
            (pre.length + compileSteps a) (st.push (.int a.eval)))
          (coreState (pre ++ (compileBytes (.min a b) ++ post)) σ
            (pre.length + compileSteps a + compileSteps b)
            ((st.push (.int a.eval)).push (.int b.eval))) := by
        simpa [compileBytes, List.append_assoc, List.length_append, compileSteps, Nat.add_assoc] using hB
      have hAB := reaches_trans hA' hB'
      have hstep := step_min (pre ++ compileBytes a ++ compileBytes b) post σ st a.eval b.eval
      have hstep' : Step.step
          (coreState (pre ++ (compileBytes (.min a b) ++ post)) σ
            (pre.length + compileSteps a + compileSteps b)
            ((st.push (.int a.eval)).push (.int b.eval))) =
          .running (coreState (pre ++ (compileBytes (.min a b) ++ post)) σ
            (pre.length + compileSteps a + compileSteps b + 1)
            (st.push (.int (if a.eval ≤ b.eval then a.eval else b.eval)))) := by
        simpa [compileBytes, List.append_assoc, List.length_append, compileSteps, Nat.add_assoc] using hstep
      have htot := reaches_trans hAB (reaches_running_one hstep')
      simpa [compileSteps, compileBytes, List.length_append, Expr.eval, Nat.add_assoc] using htot

theorem startState_compile (e : Expr) (σ : State)
    (hD : σ.evalDepth + 1 ≤ defaultMaxEvalDepth) :
    Step.startState σ (compileCode e) [] =
      .ok (coreState (compileBytes e ++ [Op.ret.byte]) σ 0 #[]) := by
  have hofbits : ArgDesc.ofBits 0 =
      { mandatory := 0, rest := false, nonrest := 0 } := rfl
  have hacc : ({ mandatory := 0, rest := false, nonrest := 0 } : ArgDesc).accepts
      ([] : List Val).length = true := rfl
  unfold Step.startState Step.calleeStack
  simp only [compileCode, coreCode, hofbits, hacc, Bool.not_true,
    Bool.false_eq_true, ite_false, List.length_nil, List.range_zero,
    List.map_nil, Array.toArray_toList,
    show ¬ (σ.evalDepth + 1 > defaultMaxEvalDepth) from by omega,
    coreState, coreCode, passBytes]
  rfl

/-- Main M6 correctness theorem for the minimal Core view: compiling a Core
expression to bytecode and running it with `run_bc` returns exactly its
big-step value. -/
theorem compile_correct_run (e : Expr) (σ : State)
    (hD : σ.evalDepth + 1 ≤ defaultMaxEvalDepth) :
    run_bc (compileSteps e + 1) (compileCode e) [] σ =
      .ret (.int e.eval) (coreFinalState σ) := by
  unfold run_bc
  rw [startState_compile e σ hD]
  simp only
  have hreach := reaches_compile e [] [Op.ret.byte] σ (#[] : Array Val)
  have hreach' : Reaches (compileSteps e)
      (coreState (compileBytes e ++ [Op.ret.byte]) σ 0 (#[] : Array Val))
      (coreState (compileBytes e ++ [Op.ret.byte]) σ (compileSteps e)
        ((#[] : Array Val).push (.int e.eval))) := by
    simpa [List.append_nil] using hreach
  have hfin : Step.step
      (coreState (compileBytes e ++ [Op.ret.byte]) σ (compileSteps e)
        ((#[] : Array Val).push (.int e.eval))) =
      .finished (.ret (.int e.eval) (coreFinalState σ)) := by
    simpa [compileSteps] using step_ret (compileBytes e) [] σ (#[] : Array Val) e.eval
  exact run_of_reaches_finished hreach' hfin

end Core

end LeanElc
