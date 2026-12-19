import LeanElc.Lift.LResult
import LeanElc.Semantics.Run

namespace LeanElc

/-- Symbolic integer expression used by the straight-line lifter. -/
inductive IExp where
  | arg  (i : Nat)
  | cst  (n : Int)
  | add1 (a : IExp)
  | sub1 (a : IExp)
  | neg  (a : IExp)
  | add  (a b : IExp)
  | sub  (a b : IExp)
  | mul  (a b : IExp)
  | max  (a b : IExp)
  | min  (a b : IExp)
deriving Repr, DecidableEq, Inhabited

namespace IExp

def eval (env : List Int) : IExp → Int
  | .arg i => env.getD i 0
  | .cst n => n
  | .add1 a => a.eval env + 1
  | .sub1 a => a.eval env - 1
  | .neg a => -(a.eval env)
  | .add a b => a.eval env + b.eval env
  | .sub a b => a.eval env - b.eval env
  | .mul a b => a.eval env * b.eval env
  | .max a b => if a.eval env ≥ b.eval env then a.eval env else b.eval env
  | .min a b => if a.eval env ≤ b.eval env then a.eval env else b.eval env

end IExp

/-- Boolean conditions over integer expressions, used for comparison
opcodes and conditional branches. -/
inductive BExp where
  | numEq (a b : IExp)
  | lt    (a b : IExp)
  | le    (a b : IExp)
  | gt    (a b : IExp)
  | ge    (a b : IExp)
  | not   (c : BExp)
deriving Repr, DecidableEq, Inhabited

namespace BExp

def eval (env : List Int) : BExp → Bool
  | .numEq a b => a.eval env == b.eval env
  | .lt a b => decide (a.eval env < b.eval env)
  | .le a b => decide (a.eval env ≤ b.eval env)
  | .gt a b => decide (a.eval env > b.eval env)
  | .ge a b => decide (a.eval env ≥ b.eval env)
  | .not c => !c.eval env

end BExp

/-- A symbolic stack value: either an integer expression or a symbolic
boolean produced by a comparison opcode. -/
inductive SExp where
  | int  (e : IExp)
  | bool (b : BExp)
deriving Repr, DecidableEq, Inhabited

namespace SExp

def eval (env : List Int) : SExp → Val
  | .int e => .int (e.eval env)
  | .bool b => if b.eval env then .t else .nil

end SExp

/-- Final lifted integer expression.  Branch merges become `ite` nodes. -/
inductive FExp where
  | int (e : IExp)
  | ite (c : BExp) (thenExp elseExp : FExp)
deriving Repr, DecidableEq, Inhabited

namespace FExp

def eval (env : List Int) : FExp → Int
  | .int e => e.eval env
  | .ite c t f => if c.eval env then t.eval env else f.eval env

end FExp

/-- Evaluate a symbolic stack pointwise to machine values. -/
def evalStack (env : List Int) (st : Array SExp) : Array Val :=
  st.map (SExp.eval env)

/-- Initial symbolic stack for `n` integer arguments. -/
def initSymStack (env : List Int) : Array SExp :=
  (List.range env.length).map (fun i => .int (.arg i)) |>.toArray

/-- Merge the results of the taken and fallthrough branches under a
symbolic condition. -/
def mergeCond (c : BExp) : Option FExp → Option FExp → Option FExp
  | some t, some f => some (.ite c t f)
  | _, _ => none

/-- One symbolic instruction step for the supported total integer subset.
`none` means the instruction is outside the lifted subset or would signal. -/
def symStep (c : Code) (instr : Instr) (st : Array SExp) : Option (Array SExp) :=
  match instr with
  | .stackRef n =>
      if n < st.size then some (st.push (st[st.size - 1 - n]!)) else none
  | .stackSet n =>
      if n < st.size then
        match st.back? with
        | some a => some ((st.set! (st.size - 1 - n) a).pop)
        | none => none
      else none
  | .dup =>
      match st.back? with
      | some v => some (st.push v)
      | none => none
  | .discard =>
      match st.back? with
      | some _ => some st.pop
      | none => none
  | .constant idx =>
      match c.consts[idx]? with
      | some (.int n) => some (st.push (.int (.cst n)))
      | _ => none
  | .add1 =>
      match st.back? with
      | some (.int a) => some (st.pop.push (.int (.add1 a)))
      | _ => none
  | .sub1 =>
      match st.back? with
      | some (.int a) => some (st.pop.push (.int (.sub1 a)))
      | _ => none
  | .negate =>
      match st.back? with
      | some (.int a) => some (st.pop.push (.int (.neg a)))
      | _ => none
  | .plus | .diff | .mult | .max | .min =>
      match st.back?, st.pop.back? with
      | some (.int b), some (.int a) =>
          let e := match instr with
            | .plus => IExp.add a b
            | .diff => IExp.sub a b
            | .mult => IExp.mul a b
            | .max => IExp.max a b
            | _ => IExp.min a b
          some (st.pop.pop.push (.int e))
      | _, _ => none
  | .numEq | .gtr | .lss | .leq | .geq =>
      match st.back?, st.pop.back? with
      | some (.int b), some (.int a) =>
          let cond := match instr with
            | .numEq => BExp.numEq a b
            | .gtr => BExp.gt a b
            | .lss => BExp.lt a b
            | .leq => BExp.le a b
            | _ => BExp.ge a b
          some (st.pop.pop.push (.bool cond))
      | _, _ => none
  | _ => none

/-- Straight-line symbolic execution from `(pc, st)` with path merging for
conditional jumps.  It follows instructions, unconditional gotos and returns
until `ret`. -/
def symExecStraight (c : Code) : Nat → Nat → Array SExp → Option FExp
  | 0, _, _ => none
  | fuel + 1, pc, st =>
      match c.decodeAt pc with
      | .error _ => none
      | .ok (instr, nextPc) =>
          match instr with
          | .ret =>
              match st.back? with
              | some (.int e) => some (.int e)
              | _ => none
          | .goto target => symExecStraight c fuel target st
          | .gotoIfNil target =>
              match st.back? with
              | none => none
              | some (.int _) => symExecStraight c fuel nextPc st.pop
              | some (.bool cond) =>
                  mergeCond (.not cond)
                    (symExecStraight c fuel target st.pop)
                    (symExecStraight c fuel nextPc st.pop)
          | .gotoIfNotNil target =>
              match st.back? with
              | none => none
              | some (.int _) => symExecStraight c fuel target st.pop
              | some (.bool cond) =>
                  mergeCond cond
                    (symExecStraight c fuel target st.pop)
                    (symExecStraight c fuel nextPc st.pop)
          | .gotoIfNilElsePop target =>
              match st.back? with
              | none => none
              | some (.int _) => symExecStraight c fuel nextPc st.pop
              | some (.bool cond) =>
                  mergeCond (.not cond)
                    (symExecStraight c fuel target st)
                    (symExecStraight c fuel nextPc st.pop)
          | .gotoIfNotNilElsePop target =>
              match st.back? with
              | none => none
              | some (.int _) => symExecStraight c fuel target st
              | some (.bool cond) =>
                  mergeCond cond
                    (symExecStraight c fuel target st)
                    (symExecStraight c fuel nextPc st.pop)
          | _ =>
              match symStep c instr st with
              | some st' => symExecStraight c fuel nextPc st'
              | none => none

/-- Pure lifted evaluation of an `FExp` on integer-valued arguments. -/
def evalArgs (e : FExp) (env : List Int) : LResult Val :=
  .ok (.int (e.eval env))


@[simp] theorem evalStack_push (env : List Int) (st : Array SExp) (e : SExp) :
    evalStack env (st.push e) = (evalStack env st).push (e.eval env) := by
  simp [evalStack, Array.map_push]

@[simp] theorem evalStack_pop (env : List Int) (st : Array SExp) :
    evalStack env st.pop = (evalStack env st).pop := by
  simp [evalStack, Array.map_pop]

@[simp] theorem evalStack_size (env : List Int) (st : Array SExp) :
    (evalStack env st).size = st.size := by
  simp [evalStack]

@[simp] theorem evalStack_set! (env : List Int) (st : Array SExp) (i : Nat) (e : SExp) :
    evalStack env (st.set! i e) = (evalStack env st).set! i (e.eval env) := by
  simp only [evalStack, Array.set!_eq_setIfInBounds, Array.map_setIfInBounds]

theorem evalStack_getElem! (env : List Int) (st : Array SExp) (i : Nat) (h : i < st.size) :
    (evalStack env st)[i]! = (st[i]!).eval env := by
  have h' : i < (evalStack env st).size := by simpa using h
  rw [getElem!_pos (evalStack env st) i h', getElem!_pos st i h]
  simp [evalStack]


theorem primPlus_pair (σ : State) (a b : Int) :
    Prim.primPlus σ [.int a, .int b] = .value (.int (a + b)) σ := by
  simp [Prim.primPlus, Prim.primPlus.go, Prim.value]

theorem primDiff_pair (σ : State) (a b : Int) :
    Prim.primDiff σ [.int a, .int b] = .value (.int (a - b)) σ := by
  simp [Prim.primDiff, Prim.primDiff.go, Prim.value]

theorem primMult_pair (σ : State) (a b : Int) :
    Prim.primMult σ [.int a, .int b] = .value (.int (a * b)) σ := by
  simp [Prim.primMult, Prim.primMult.go, Prim.value]

theorem primMax_pair (σ : State) (a b : Int) :
    Prim.primMax σ [.int a, .int b] = .value (.int (if a ≥ b then a else b)) σ := by
  simp [Prim.primMax, Prim.value]

theorem primMin_pair (σ : State) (a b : Int) :
    Prim.primMin σ [.int a, .int b] = .value (.int (if a ≤ b then a else b)) σ := by
  simp [Prim.primMin, Prim.value]

theorem primAdd1_val (σ : State) (a : Int) :
    Prim.primAdd1 σ [.int a] = .value (.int (a + 1)) σ := by
  simp [Prim.primAdd1, Prim.value]

theorem primSub1_val (σ : State) (a : Int) :
    Prim.primSub1 σ [.int a] = .value (.int (a - 1)) σ := by
  simp [Prim.primSub1, Prim.value]

theorem primNegate_val (σ : State) (a : Int) :
    Prim.primNegate σ [.int a] = .value (.int (-a)) σ := by
  simp [Prim.primNegate, Prim.value]

theorem primNumEq_pair (σ : State) (a b : Int) :
    Prim.primNumEq σ [.int a, .int b] = .value (if a == b then .t else .nil) σ := by
  simp [Prim.primNumEq, Prim.value]

theorem primGt_pair (σ : State) (a b : Int) :
    Prim.primGt σ [.int a, .int b] = .value (if a > b then .t else .nil) σ := by
  simp [Prim.primGt, Prim.value]

theorem primLt_pair (σ : State) (a b : Int) :
    Prim.primLt σ [.int a, .int b] = .value (if a < b then .t else .nil) σ := by
  simp [Prim.primLt, Prim.value]

theorem primLe_pair (σ : State) (a b : Int) :
    Prim.primLe σ [.int a, .int b] = .value (if a ≤ b then .t else .nil) σ := by
  simp [Prim.primLe, Prim.value]

theorem primGe_pair (σ : State) (a b : Int) :
    Prim.primGe σ [.int a, .int b] = .value (if a ≥ b then .t else .nil) σ := by
  simp [Prim.primGe, Prim.value]


/-- Single-frame machine state corresponding to a symbolic straight-line
configuration. -/
def singleFrameState (σ : State) (c : Code) (pc : Nat) (st : Array Val) : State :=
  { heap := σ.heap, syms := σ.syms,
    frames := [{ code := c, pc := pc, stack := st,
                 frameId := σ.nextFrameId, specBase := σ.specpdl.length }],
    specpdl := σ.specpdl, evalDepth := σ.evalDepth + 1,
    mode := .run, nextFrameId := σ.nextFrameId + 1 }

theorem popN_two_eval (env : List Int) (zs : Array SExp) (a b : SExp) :
    ∀ (f : Frame), f.stack = evalStack env ((zs.push a).push b) →
    Step.popN f 2 = some ([a.eval env, b.eval env],
        { f with stack := evalStack env zs }) := by
  intro f hstack
  unfold Step.popN
  rw [hstack]
  simp [evalStack, Array.map_push, Array.toList_extract]
  have h : zs.size + 1 + 1 - zs.size = 2 := by omega
  rw [h]
  rfl

theorem execInstr_symStep (σ : State) (pc : Nat) (f : Frame) (rest : List Frame)
    (c : Code) (instr : Instr) (env : List Int) (st st' : Array SExp)
    (hframes : σ.frames = f :: rest) (hstack : f.stack = evalStack env st)
    (hcode : f.code.consts = c.consts)
    (hsym : symStep c instr st = some st') :
    Step.execInstr σ pc f instr =
      .running { σ with frames := { f with stack := evalStack env st' } :: rest } := by
  cases instr with
  | stackRef n =>
    simp only [symStep] at hsym
    by_cases hn : n < st.size
    · simp only [hn, ite_true] at hsym
      simp only [Option.some.injEq] at hsym
      subst hsym
      have hsz : f.stack.size = st.size := by simp [hstack, evalStack]
      have hlt : n < f.stack.size := by omega
      simp only [Step.execInstr, Frame.ref?, hlt, ite_true, Frame.push]
      rw [hstack]
      simp [Step.setHead, evalStack_push,
        evalStack_getElem! env st (st.size - 1 - n) (by omega), hframes, Frame.push]
    · simp only [hn, ite_false] at hsym
      cases hsym
  | stackSet n =>
    simp only [symStep] at hsym
    by_cases hn : n < st.size
    · simp only [hn, ite_true] at hsym
      cases hb : st.back? with
      | none => simp [hb] at hsym
      | some a =>
          rcases Array.back?_eq_some_iff.mp hb with ⟨zs, rfl⟩
          simp only [Array.back?_push] at hsym
          simp only [Option.some.injEq] at hsym
          subst hsym
          have hsz : f.stack.size = (zs.push a).size := by simp [hstack, evalStack]
          have hlt : n < f.stack.size := by omega
          have hback : f.stack.back? = some (a.eval env) := by
            rw [hstack]
            simp [evalStack_push]
          have hstackSet : (f.stack.set! (f.stack.size - 1 - n) (a.eval env)).pop =
              evalStack env ((zs.push a).set! ((zs.push a).size - 1 - n) a).pop := by
            rw [hstack]
            simp only [evalStack_size, evalStack_set!, evalStack_pop]
          simp only [Step.execInstr, hlt, ite_true, hback, hstackSet, hframes, Step.setHead]
    · simp only [hn, ite_false] at hsym
      cases hsym
  | discard =>
    cases hb : st.back? with
    | none => simp [symStep, hb] at hsym
    | some a =>
        rcases Array.back?_eq_some_iff.mp hb with ⟨zs, rfl⟩
        simp only [symStep, Array.back?_push] at hsym
        simp only [Option.some.injEq] at hsym
        subst hsym
        simp only [Step.execInstr, Frame.pop?]
        rw [hstack]
        simp [evalStack, Array.map_push, Array.back?_map, Array.back?_push, hframes, Step.setHead]
  | discardN n preserveTos =>
    simp [symStep] at hsym
  | dup =>
    cases hb : st.back? with
    | none => simp [symStep, hb] at hsym
    | some a =>
        rcases Array.back?_eq_some_iff.mp hb with ⟨zs, rfl⟩
        simp only [symStep, Array.back?_push] at hsym
        simp only [Option.some.injEq] at hsym
        subst hsym
        simp only [Step.execInstr, Frame.push]
        rw [hstack]
        simp [evalStack, Array.map_push, hframes, Step.setHead, SExp.eval]
  | constant idx =>
    simp only [symStep] at hsym
    cases hc : c.consts[idx]? with
    | none => simp [hc] at hsym
    | some v =>
        cases v with
        | int n =>
            simp only [hc, Option.some.injEq] at hsym
            subst hsym
            have hidx : idx < c.consts.size := by
              by_cases h : idx < c.consts.size
              · exact h
              · exfalso
                have hn : c.consts.size ≤ idx := by omega
                rw [Array.getElem?_eq_none hn] at hc
                cases hc
            have hval : c.consts[idx]! = .int n := by
              have hcget : c.consts[idx]? = some c.consts[idx] := Array.getElem?_eq_getElem hidx
              rw [hcget] at hc
              injection hc with hEq
              rw [getElem!_pos c.consts idx hidx, hEq]
            have hfidx : idx < f.code.consts.size := by rw [hcode]; exact hidx
            have hfval : f.code.consts[idx]! = .int n := by rw [hcode]; exact hval
            simp only [Step.execInstr, hfidx, ite_true, hfval, Frame.push]
            rw [hstack]
            simp [evalStack, Array.map_push, hframes, Step.setHead, SExp.eval, IExp.eval]
        | float _ | sym _ | ref _ => simp [hc] at hsym
  | goto target =>
    simp [symStep] at hsym
  | gotoIfNil target =>
    simp [symStep] at hsym
  | gotoIfNotNil target =>
    simp [symStep] at hsym
  | gotoIfNilElsePop target =>
    simp [symStep] at hsym
  | gotoIfNotNilElsePop target =>
    simp [symStep] at hsym
  | ret =>
    simp [symStep] at hsym
  | call nargs =>
    simp [symStep] at hsym
  | switch =>
    simp [symStep] at hsym
  | car =>
    simp [symStep] at hsym
  | cdr =>
    simp [symStep] at hsym
  | cons =>
    simp [symStep] at hsym
  | list1 =>
    simp [symStep] at hsym
  | list2 =>
    simp [symStep] at hsym
  | list3 =>
    simp [symStep] at hsym
  | list4 =>
    simp [symStep] at hsym
  | listN n =>
    simp [symStep] at hsym
  | nth =>
    simp [symStep] at hsym
  | nthcdr =>
    simp [symStep] at hsym
  | eq =>
    simp [symStep] at hsym
  | memq =>
    simp [symStep] at hsym
  | isNot =>
    simp [symStep] at hsym
  | consp =>
    simp [symStep] at hsym
  | symbolp =>
    simp [symStep] at hsym
  | listp =>
    simp [symStep] at hsym
  | stringp =>
    simp [symStep] at hsym
  | integerp =>
    simp [symStep] at hsym
  | numberp =>
    simp [symStep] at hsym
  | sub1 =>
    cases hb : st.back? with
    | none => simp [symStep, hb] at hsym
    | some v =>
        cases v with
        | bool _ => simp [symStep, hb] at hsym
        | int a =>
            rcases Array.back?_eq_some_iff.mp hb with ⟨zs, rfl⟩
            simp only [symStep, Array.back?_push] at hsym
            simp only [Array.pop_push, Option.some.injEq] at hsym
            rw [← hsym]
            simp only [Step.execInstr, Step.execPrim1, Step.popN]
            rw [hstack]
            simp [evalStack, Array.map_push, Array.toList_extract, primSub1_val, Prim.value,
              Step.applyPrimOutcome, Step.setHead, Frame.push, hframes, SExp.eval, IExp.eval]
  | add1 =>
    cases hb : st.back? with
    | none => simp [symStep, hb] at hsym
    | some v =>
        cases v with
        | bool _ => simp [symStep, hb] at hsym
        | int a =>
            rcases Array.back?_eq_some_iff.mp hb with ⟨zs, rfl⟩
            simp only [symStep, Array.back?_push] at hsym
            simp only [Array.pop_push, Option.some.injEq] at hsym
            rw [← hsym]
            simp only [Step.execInstr, Step.execPrim1, Step.popN]
            rw [hstack]
            simp [evalStack, Array.map_push, Array.toList_extract, primAdd1_val, Prim.value,
              Step.applyPrimOutcome, Step.setHead, Frame.push, hframes, SExp.eval, IExp.eval]
  | numEq =>
    cases hb : st.back? with
    | none => simp [symStep, hb] at hsym
    | some vb =>
        cases vb with
        | bool _ => simp [symStep, hb] at hsym
        | int b =>
            cases ha : st.pop.back? with
            | none => simp [symStep, hb, ha] at hsym
            | some va =>
                cases va with
                | bool _ => simp [symStep, hb, ha] at hsym
                | int a =>
                    rcases Array.back?_eq_some_iff.mp hb with ⟨ys, rfl⟩
                    simp only [Array.pop_push] at ha
                    rcases Array.back?_eq_some_iff.mp ha with ⟨zs, rfl⟩
                    simp only [symStep, Array.back?_push, Array.pop_push] at hsym
                    simp only [Option.some.injEq] at hsym
                    rw [← hsym]
                    simp only [Step.execInstr, Step.execPrim2]
                    rw [popN_two_eval env zs (.int a) (.int b) f hstack]
                    simp [primNumEq_pair, Prim.value, Step.applyPrimOutcome, Step.setHead, Frame.push,
                      evalStack, Array.map_push, hframes, SExp.eval, IExp.eval, BExp.eval]
  | gtr =>
    cases hb : st.back? with
    | none => simp [symStep, hb] at hsym
    | some vb =>
        cases vb with
        | bool _ => simp [symStep, hb] at hsym
        | int b =>
            cases ha : st.pop.back? with
            | none => simp [symStep, hb, ha] at hsym
            | some va =>
                cases va with
                | bool _ => simp [symStep, hb, ha] at hsym
                | int a =>
                    rcases Array.back?_eq_some_iff.mp hb with ⟨ys, rfl⟩
                    simp only [Array.pop_push] at ha
                    rcases Array.back?_eq_some_iff.mp ha with ⟨zs, rfl⟩
                    simp only [symStep, Array.back?_push, Array.pop_push] at hsym
                    simp only [Option.some.injEq] at hsym
                    rw [← hsym]
                    simp only [Step.execInstr, Step.execPrim2]
                    rw [popN_two_eval env zs (.int a) (.int b) f hstack]
                    simp [primGt_pair, Prim.value, Step.applyPrimOutcome, Step.setHead, Frame.push,
                      evalStack, Array.map_push, hframes, SExp.eval, IExp.eval, BExp.eval]
  | lss =>
    cases hb : st.back? with
    | none => simp [symStep, hb] at hsym
    | some vb =>
        cases vb with
        | bool _ => simp [symStep, hb] at hsym
        | int b =>
            cases ha : st.pop.back? with
            | none => simp [symStep, hb, ha] at hsym
            | some va =>
                cases va with
                | bool _ => simp [symStep, hb, ha] at hsym
                | int a =>
                    rcases Array.back?_eq_some_iff.mp hb with ⟨ys, rfl⟩
                    simp only [Array.pop_push] at ha
                    rcases Array.back?_eq_some_iff.mp ha with ⟨zs, rfl⟩
                    simp only [symStep, Array.back?_push, Array.pop_push] at hsym
                    simp only [Option.some.injEq] at hsym
                    rw [← hsym]
                    simp only [Step.execInstr, Step.execPrim2]
                    rw [popN_two_eval env zs (.int a) (.int b) f hstack]
                    simp [primLt_pair, Prim.value, Step.applyPrimOutcome, Step.setHead, Frame.push,
                      evalStack, Array.map_push, hframes, SExp.eval, IExp.eval, BExp.eval]
  | leq =>
    cases hb : st.back? with
    | none => simp [symStep, hb] at hsym
    | some vb =>
        cases vb with
        | bool _ => simp [symStep, hb] at hsym
        | int b =>
            cases ha : st.pop.back? with
            | none => simp [symStep, hb, ha] at hsym
            | some va =>
                cases va with
                | bool _ => simp [symStep, hb, ha] at hsym
                | int a =>
                    rcases Array.back?_eq_some_iff.mp hb with ⟨ys, rfl⟩
                    simp only [Array.pop_push] at ha
                    rcases Array.back?_eq_some_iff.mp ha with ⟨zs, rfl⟩
                    simp only [symStep, Array.back?_push, Array.pop_push] at hsym
                    simp only [Option.some.injEq] at hsym
                    rw [← hsym]
                    simp only [Step.execInstr, Step.execPrim2]
                    rw [popN_two_eval env zs (.int a) (.int b) f hstack]
                    simp [primLe_pair, Prim.value, Step.applyPrimOutcome, Step.setHead, Frame.push,
                      evalStack, Array.map_push, hframes, SExp.eval, IExp.eval, BExp.eval]
  | geq =>
    cases hb : st.back? with
    | none => simp [symStep, hb] at hsym
    | some vb =>
        cases vb with
        | bool _ => simp [symStep, hb] at hsym
        | int b =>
            cases ha : st.pop.back? with
            | none => simp [symStep, hb, ha] at hsym
            | some va =>
                cases va with
                | bool _ => simp [symStep, hb, ha] at hsym
                | int a =>
                    rcases Array.back?_eq_some_iff.mp hb with ⟨ys, rfl⟩
                    simp only [Array.pop_push] at ha
                    rcases Array.back?_eq_some_iff.mp ha with ⟨zs, rfl⟩
                    simp only [symStep, Array.back?_push, Array.pop_push] at hsym
                    simp only [Option.some.injEq] at hsym
                    rw [← hsym]
                    simp only [Step.execInstr, Step.execPrim2]
                    rw [popN_two_eval env zs (.int a) (.int b) f hstack]
                    simp [primGe_pair, Prim.value, Step.applyPrimOutcome, Step.setHead, Frame.push,
                      evalStack, Array.map_push, hframes, SExp.eval, IExp.eval, BExp.eval]
  | diff =>
    cases hb : st.back? with
    | none => simp [symStep, hb] at hsym
    | some vb =>
        cases vb with
        | bool _ => simp [symStep, hb] at hsym
        | int b =>
            cases ha : st.pop.back? with
            | none => simp [symStep, hb, ha] at hsym
            | some va =>
                cases va with
                | bool _ => simp [symStep, hb, ha] at hsym
                | int a =>
                    rcases Array.back?_eq_some_iff.mp hb with ⟨ys, rfl⟩
                    simp only [Array.pop_push] at ha
                    rcases Array.back?_eq_some_iff.mp ha with ⟨zs, rfl⟩
                    simp only [symStep, Array.back?_push, Array.pop_push] at hsym
                    simp only [Option.some.injEq] at hsym
                    rw [← hsym]
                    simp only [Step.execInstr, Step.execPrim2]
                    rw [popN_two_eval env zs (.int a) (.int b) f hstack]
                    simp [primDiff_pair, Prim.value, Step.applyPrimOutcome, Step.setHead, Frame.push,
                      evalStack, Array.map_push, hframes, SExp.eval, IExp.eval, BExp.eval]
  | negate =>
    cases hb : st.back? with
    | none => simp [symStep, hb] at hsym
    | some v =>
        cases v with
        | bool _ => simp [symStep, hb] at hsym
        | int a =>
            rcases Array.back?_eq_some_iff.mp hb with ⟨zs, rfl⟩
            simp only [symStep, Array.back?_push] at hsym
            simp only [Array.pop_push, Option.some.injEq] at hsym
            rw [← hsym]
            simp only [Step.execInstr, Step.execPrim1, Step.popN]
            rw [hstack]
            simp [evalStack, Array.map_push, Array.toList_extract, primNegate_val, Prim.value,
              Step.applyPrimOutcome, Step.setHead, Frame.push, hframes, SExp.eval, IExp.eval]
  | plus =>
    cases hb : st.back? with
    | none => simp [symStep, hb] at hsym
    | some vb =>
        cases vb with
        | bool _ => simp [symStep, hb] at hsym
        | int b =>
            cases ha : st.pop.back? with
            | none => simp [symStep, hb, ha] at hsym
            | some va =>
                cases va with
                | bool _ => simp [symStep, hb, ha] at hsym
                | int a =>
                    rcases Array.back?_eq_some_iff.mp hb with ⟨ys, rfl⟩
                    simp only [Array.pop_push] at ha
                    rcases Array.back?_eq_some_iff.mp ha with ⟨zs, rfl⟩
                    simp only [symStep, Array.back?_push, Array.pop_push] at hsym
                    simp only [Option.some.injEq] at hsym
                    rw [← hsym]
                    simp only [Step.execInstr, Step.execPrim2]
                    rw [popN_two_eval env zs (.int a) (.int b) f hstack]
                    simp [primPlus_pair, Prim.value, Step.applyPrimOutcome, Step.setHead, Frame.push,
                      evalStack, Array.map_push, hframes, SExp.eval, IExp.eval, BExp.eval]
  | max =>
    cases hb : st.back? with
    | none => simp [symStep, hb] at hsym
    | some vb =>
        cases vb with
        | bool _ => simp [symStep, hb] at hsym
        | int b =>
            cases ha : st.pop.back? with
            | none => simp [symStep, hb, ha] at hsym
            | some va =>
                cases va with
                | bool _ => simp [symStep, hb, ha] at hsym
                | int a =>
                    rcases Array.back?_eq_some_iff.mp hb with ⟨ys, rfl⟩
                    simp only [Array.pop_push] at ha
                    rcases Array.back?_eq_some_iff.mp ha with ⟨zs, rfl⟩
                    simp only [symStep, Array.back?_push, Array.pop_push] at hsym
                    simp only [Option.some.injEq] at hsym
                    rw [← hsym]
                    simp only [Step.execInstr, Step.execPrim2]
                    rw [popN_two_eval env zs (.int a) (.int b) f hstack]
                    simp [primMax_pair, Prim.value, Step.applyPrimOutcome, Step.setHead, Frame.push,
                      evalStack, Array.map_push, hframes, SExp.eval, IExp.eval, BExp.eval]
  | min =>
    cases hb : st.back? with
    | none => simp [symStep, hb] at hsym
    | some vb =>
        cases vb with
        | bool _ => simp [symStep, hb] at hsym
        | int b =>
            cases ha : st.pop.back? with
            | none => simp [symStep, hb, ha] at hsym
            | some va =>
                cases va with
                | bool _ => simp [symStep, hb, ha] at hsym
                | int a =>
                    rcases Array.back?_eq_some_iff.mp hb with ⟨ys, rfl⟩
                    simp only [Array.pop_push] at ha
                    rcases Array.back?_eq_some_iff.mp ha with ⟨zs, rfl⟩
                    simp only [symStep, Array.back?_push, Array.pop_push] at hsym
                    simp only [Option.some.injEq] at hsym
                    rw [← hsym]
                    simp only [Step.execInstr, Step.execPrim2]
                    rw [popN_two_eval env zs (.int a) (.int b) f hstack]
                    simp [primMin_pair, Prim.value, Step.applyPrimOutcome, Step.setHead, Frame.push,
                      evalStack, Array.map_push, hframes, SExp.eval, IExp.eval, BExp.eval]
  | mult =>
    cases hb : st.back? with
    | none => simp [symStep, hb] at hsym
    | some vb =>
        cases vb with
        | bool _ => simp [symStep, hb] at hsym
        | int b =>
            cases ha : st.pop.back? with
            | none => simp [symStep, hb, ha] at hsym
            | some va =>
                cases va with
                | bool _ => simp [symStep, hb, ha] at hsym
                | int a =>
                    rcases Array.back?_eq_some_iff.mp hb with ⟨ys, rfl⟩
                    simp only [Array.pop_push] at ha
                    rcases Array.back?_eq_some_iff.mp ha with ⟨zs, rfl⟩
                    simp only [symStep, Array.back?_push, Array.pop_push] at hsym
                    simp only [Option.some.injEq] at hsym
                    rw [← hsym]
                    simp only [Step.execInstr, Step.execPrim2]
                    rw [popN_two_eval env zs (.int a) (.int b) f hstack]
                    simp [primMult_pair, Prim.value, Step.applyPrimOutcome, Step.setHead, Frame.push,
                      evalStack, Array.map_push, hframes, SExp.eval, IExp.eval, BExp.eval]
  | length =>
    simp [symStep] at hsym
  | aref =>
    simp [symStep] at hsym
  | aset =>
    simp [symStep] at hsym
  | elt =>
    simp [symStep] at hsym
  | substring =>
    simp [symStep] at hsym
  | concat2 =>
    simp [symStep] at hsym
  | concat3 =>
    simp [symStep] at hsym
  | concat4 =>
    simp [symStep] at hsym
  | concatN n =>
    simp [symStep] at hsym
  | equal =>
    simp [symStep] at hsym
  | assq =>
    simp [symStep] at hsym
  | member =>
    simp [symStep] at hsym
  | nreverse =>
    simp [symStep] at hsym
  | stringEq =>
    simp [symStep] at hsym
  | stringLt =>
    simp [symStep] at hsym
  | carSafe =>
    simp [symStep] at hsym
  | cdrSafe =>
    simp [symStep] at hsym
  | setcar =>
    simp [symStep] at hsym
  | setcdr =>
    simp [symStep] at hsym
  | nconc =>
    simp [symStep] at hsym
  | quo =>
    simp [symStep] at hsym
  | rem =>
    simp [symStep] at hsym
  | varref idx =>
    simp [symStep] at hsym
  | varset idx =>
    simp [symStep] at hsym
  | varbind idx =>
    simp [symStep] at hsym
  | unbind n =>
    simp [symStep] at hsym
  | pophandler =>
    simp [symStep] at hsym
  | pushconditioncase target =>
    simp [symStep] at hsym
  | pushcatch target =>
    simp [symStep] at hsym
  | unwindProtect =>
    simp [symStep] at hsym
  | symbolValue =>
    simp [symStep] at hsym
  | symbolFunction =>
    simp [symStep] at hsym
  | set =>
    simp [symStep] at hsym
  | fset =>
    simp [symStep] at hsym
  | get =>
    simp [symStep] at hsym
  | raw op name =>
    simp [symStep] at hsym


theorem sym_run_succ_running (fuel : Nat) (σ σ' : State)
    (h : Step.step σ = .running σ') : run (fuel + 1) σ = run fuel σ' := by
  show (match Step.step σ with | .finished o => o | .running σ'' => run fuel σ'') = run fuel σ'
  rw [h]

theorem sym_run_succ_finished (fuel : Nat) (σ : State) (o : Outcome)
    (h : Step.step σ = .finished o) : run (fuel + 1) σ = o := by
  show (match Step.step σ with | .finished o' => o' | .running σ'' => run fuel σ'') = o
  rw [h]

theorem step_decode_eq (σ : State) (c : Code) (pc : Nat) (env : List Int)
    (st : Array SExp) (instr : Instr) (nextPc : Nat)
    (hdec : c.decodeAt pc = .ok (instr, nextPc)) :
    Step.step (singleFrameState σ c pc (evalStack env st)) =
      Step.execInstr
        { singleFrameState σ c pc (evalStack env st) with
          frames := [{ code := c, pc := nextPc, stack := evalStack env st,
                       frameId := σ.nextFrameId, specBase := σ.specpdl.length }] }
        pc
        { code := c, pc := nextPc, stack := evalStack env st,
          frameId := σ.nextFrameId, specBase := σ.specpdl.length } instr := by
  unfold Step.step singleFrameState
  simp only [hdec]

theorem step_ret_sym (σ : State) (c : Code) (pc nextPc : Nat) (env : List Int)
    (st : Array SExp) (e : IExp)
    (hdec : c.decodeAt pc = .ok (.ret, nextPc)) (hb : st.back? = some (.int e)) :
    ∃ σ', Step.step (singleFrameState σ c pc (evalStack env st)) =
      .finished (.ret (.int (e.eval env)) σ') := by
  rcases Array.back?_eq_some_iff.mp hb with ⟨zs, rfl⟩
  rw [step_decode_eq σ c pc env (zs.push (.int e)) .ret nextPc hdec]
  refine ⟨{ heap := σ.heap, syms := σ.syms, frames := [],
            specpdl := σ.specpdl, evalDepth := σ.evalDepth, mode := .run,
            nextFrameId := σ.nextFrameId + 1 }, ?_⟩
  simp only [singleFrameState, Step.execInstr, Frame.pop?, evalStack, Array.map_push, SExp.eval]
  simp

theorem step_goto_sym (σ : State) (c : Code) (pc nextPc target : Nat) (env : List Int)
    (st : Array SExp) (hdec : c.decodeAt pc = .ok (.goto target, nextPc)) :
    Step.step (singleFrameState σ c pc (evalStack env st)) =
      .running (singleFrameState σ c target (evalStack env st)) := by
  rw [step_decode_eq σ c pc env st (.goto target) nextPc hdec]
  simp [Step.execInstr, Step.setHead, singleFrameState]

theorem step_supported_sym (σ : State) (c : Code) (pc nextPc : Nat) (env : List Int)
    (st st' : Array SExp) (instr : Instr)
    (hdec : c.decodeAt pc = .ok (instr, nextPc))
    (hsym : symStep c instr st = some st') :
    Step.step (singleFrameState σ c pc (evalStack env st)) =
      .running (singleFrameState σ c nextPc (evalStack env st')) := by
  rw [step_decode_eq σ c pc env st instr nextPc hdec]
  have h := execInstr_symStep
    { singleFrameState σ c pc (evalStack env st) with
      frames := [{ code := c, pc := nextPc, stack := evalStack env st,
                   frameId := σ.nextFrameId, specBase := σ.specpdl.length }] }
    pc
    { code := c, pc := nextPc, stack := evalStack env st,
      frameId := σ.nextFrameId, specBase := σ.specpdl.length }
    [] c instr env st st' rfl rfl rfl hsym
  rw [h]
  simp [singleFrameState]

theorem step_gotoIfNil_bool (σ : State) (c : Code) (pc nextPc target : Nat)
    (env : List Int) (zs : Array SExp) (cond : BExp)
    (hdec : c.decodeAt pc = .ok (.gotoIfNil target, nextPc)) :
    Step.step (singleFrameState σ c pc (evalStack env (zs.push (.bool cond)))) =
      if cond.eval env then
        .running (singleFrameState σ c nextPc (evalStack env zs))
      else
        .running (singleFrameState σ c target (evalStack env zs)) := by
  rw [step_decode_eq σ c pc env (zs.push (.bool cond)) (.gotoIfNil target) nextPc hdec]
  cases hc : cond.eval env <;>
    simp [Step.execInstr, Frame.pop?, evalStack, Array.map_push, SExp.eval, BExp.eval,
      Step.setHead, singleFrameState, hc, Val.isNil, Val.isTruthy, Val.nil, Val.t]

theorem step_gotoIfNotNil_bool (σ : State) (c : Code) (pc nextPc target : Nat)
    (env : List Int) (zs : Array SExp) (cond : BExp)
    (hdec : c.decodeAt pc = .ok (.gotoIfNotNil target, nextPc)) :
    Step.step (singleFrameState σ c pc (evalStack env (zs.push (.bool cond)))) =
      if cond.eval env then
        .running (singleFrameState σ c target (evalStack env zs))
      else
        .running (singleFrameState σ c nextPc (evalStack env zs)) := by
  rw [step_decode_eq σ c pc env (zs.push (.bool cond)) (.gotoIfNotNil target) nextPc hdec]
  cases hc : cond.eval env <;>
    simp [Step.execInstr, Frame.pop?, evalStack, Array.map_push, SExp.eval, BExp.eval,
      Step.setHead, singleFrameState, hc, Val.isNil, Val.isTruthy, Val.nil, Val.t]

theorem step_gotoIfNil_int (σ : State) (c : Code) (pc nextPc target : Nat)
    (env : List Int) (zs : Array SExp) (e : IExp)
    (hdec : c.decodeAt pc = .ok (.gotoIfNil target, nextPc)) :
    Step.step (singleFrameState σ c pc (evalStack env (zs.push (.int e)))) =
      .running (singleFrameState σ c nextPc (evalStack env zs)) := by
  rw [step_decode_eq σ c pc env (zs.push (.int e)) (.gotoIfNil target) nextPc hdec]
  simp [Step.execInstr, Frame.pop?, evalStack, Array.map_push, SExp.eval,
    Step.setHead, singleFrameState, Val.isNil, Val.isTruthy, Val.nil, Val.t]

theorem step_gotoIfNotNil_int (σ : State) (c : Code) (pc nextPc target : Nat)
    (env : List Int) (zs : Array SExp) (e : IExp)
    (hdec : c.decodeAt pc = .ok (.gotoIfNotNil target, nextPc)) :
    Step.step (singleFrameState σ c pc (evalStack env (zs.push (.int e)))) =
      .running (singleFrameState σ c target (evalStack env zs)) := by
  rw [step_decode_eq σ c pc env (zs.push (.int e)) (.gotoIfNotNil target) nextPc hdec]
  simp [Step.execInstr, Frame.pop?, evalStack, Array.map_push, SExp.eval,
    Step.setHead, singleFrameState, Val.isNil, Val.isTruthy, Val.nil, Val.t]

theorem step_gotoIfNilElsePop_bool (σ : State) (c : Code) (pc nextPc target : Nat)
    (env : List Int) (zs : Array SExp) (cond : BExp)
    (hdec : c.decodeAt pc = .ok (.gotoIfNilElsePop target, nextPc)) :
    Step.step (singleFrameState σ c pc (evalStack env (zs.push (.bool cond)))) =
      if cond.eval env then
        .running (singleFrameState σ c nextPc (evalStack env zs))
      else
        .running (singleFrameState σ c target (evalStack env (zs.push (.bool cond)))) := by
  rw [step_decode_eq σ c pc env (zs.push (.bool cond)) (.gotoIfNilElsePop target) nextPc hdec]
  cases hc : cond.eval env <;>
    simp [Step.execInstr, evalStack, Array.map_push, SExp.eval, BExp.eval,
      Step.setHead, singleFrameState, hc, Val.isNil, Val.isTruthy, Val.nil, Val.t]

theorem step_gotoIfNotNilElsePop_bool (σ : State) (c : Code) (pc nextPc target : Nat)
    (env : List Int) (zs : Array SExp) (cond : BExp)
    (hdec : c.decodeAt pc = .ok (.gotoIfNotNilElsePop target, nextPc)) :
    Step.step (singleFrameState σ c pc (evalStack env (zs.push (.bool cond)))) =
      if cond.eval env then
        .running (singleFrameState σ c target (evalStack env (zs.push (.bool cond))))
      else
        .running (singleFrameState σ c nextPc (evalStack env zs)) := by
  rw [step_decode_eq σ c pc env (zs.push (.bool cond)) (.gotoIfNotNilElsePop target) nextPc hdec]
  cases hc : cond.eval env <;>
    simp [Step.execInstr, evalStack, Array.map_push, SExp.eval, BExp.eval,
      Step.setHead, singleFrameState, hc, Val.isNil, Val.isTruthy, Val.nil, Val.t]

theorem step_gotoIfNilElsePop_int (σ : State) (c : Code) (pc nextPc target : Nat)
    (env : List Int) (zs : Array SExp) (e : IExp)
    (hdec : c.decodeAt pc = .ok (.gotoIfNilElsePop target, nextPc)) :
    Step.step (singleFrameState σ c pc (evalStack env (zs.push (.int e)))) =
      .running (singleFrameState σ c nextPc (evalStack env zs)) := by
  rw [step_decode_eq σ c pc env (zs.push (.int e)) (.gotoIfNilElsePop target) nextPc hdec]
  simp [Step.execInstr, evalStack, Array.map_push, SExp.eval,
    Step.setHead, singleFrameState, Val.isNil, Val.isTruthy, Val.nil, Val.t]

theorem step_gotoIfNotNilElsePop_int (σ : State) (c : Code) (pc nextPc target : Nat)
    (env : List Int) (zs : Array SExp) (e : IExp)
    (hdec : c.decodeAt pc = .ok (.gotoIfNotNilElsePop target, nextPc)) :
    Step.step (singleFrameState σ c pc (evalStack env (zs.push (.int e)))) =
      .running (singleFrameState σ c target (evalStack env (zs.push (.int e)))) := by
  rw [step_decode_eq σ c pc env (zs.push (.int e)) (.gotoIfNotNilElsePop target) nextPc hdec]
  simp [Step.execInstr, evalStack, Array.map_push, SExp.eval,
    Step.setHead, singleFrameState, Val.isNil, Val.isTruthy, Val.nil, Val.t]

theorem symExecStraight_sound (c : Code) (env : List Int) :
    ∀ (fuel pc : Nat) (st : Array SExp) (e : FExp),
      symExecStraight c fuel pc st = some e →
      ∀ (σ : State), ∃ σ', run fuel (singleFrameState σ c pc (evalStack env st)) =
        .ret (.int (e.eval env)) σ' := by
  intro fuel
  induction fuel with
  | zero =>
      intro pc st e h
      simp [symExecStraight] at h
  | succ fuel ih =>
      intro pc st e hsym σ
      simp only [symExecStraight] at hsym
      cases hdec : c.decodeAt pc with
      | error _ => simp [hdec] at hsym
      | ok pair =>
          rcases pair with ⟨instr, nextPc⟩
          simp only [hdec] at hsym
          cases instr with
          | stackRef n =>
              cases hs : symStep c (Instr.stackRef n) st with
              | none => simp [hs] at hsym
              | some st' =>
                  simp only [hs] at hsym
                  obtain ⟨σ', hrun⟩ := ih nextPc st' e hsym σ
                  refine ⟨σ', ?_⟩
                  have hstep := step_supported_sym σ c pc nextPc env st st' (Instr.stackRef n) hdec hs
                  rw [sym_run_succ_running _ _ _ hstep]
                  exact hrun
          | stackSet n =>
              cases hs : symStep c (Instr.stackSet n) st with
              | none => simp [hs] at hsym
              | some st' =>
                  simp only [hs] at hsym
                  obtain ⟨σ', hrun⟩ := ih nextPc st' e hsym σ
                  refine ⟨σ', ?_⟩
                  have hstep := step_supported_sym σ c pc nextPc env st st' (Instr.stackSet n) hdec hs
                  rw [sym_run_succ_running _ _ _ hstep]
                  exact hrun
          | discard =>
              cases hs : symStep c (Instr.discard) st with
              | none => simp [hs] at hsym
              | some st' =>
                  simp only [hs] at hsym
                  obtain ⟨σ', hrun⟩ := ih nextPc st' e hsym σ
                  refine ⟨σ', ?_⟩
                  have hstep := step_supported_sym σ c pc nextPc env st st' (Instr.discard) hdec hs
                  rw [sym_run_succ_running _ _ _ hstep]
                  exact hrun
          | discardN n preserveTos =>
              simp [symStep] at hsym
          | dup =>
              cases hs : symStep c (Instr.dup) st with
              | none => simp [hs] at hsym
              | some st' =>
                  simp only [hs] at hsym
                  obtain ⟨σ', hrun⟩ := ih nextPc st' e hsym σ
                  refine ⟨σ', ?_⟩
                  have hstep := step_supported_sym σ c pc nextPc env st st' (Instr.dup) hdec hs
                  rw [sym_run_succ_running _ _ _ hstep]
                  exact hrun
          | constant idx =>
              cases hs : symStep c (Instr.constant idx) st with
              | none => simp [hs] at hsym
              | some st' =>
                  simp only [hs] at hsym
                  obtain ⟨σ', hrun⟩ := ih nextPc st' e hsym σ
                  refine ⟨σ', ?_⟩
                  have hstep := step_supported_sym σ c pc nextPc env st st' (Instr.constant idx) hdec hs
                  rw [sym_run_succ_running _ _ _ hstep]
                  exact hrun
          | goto target =>
              simp only at hsym
              obtain ⟨σ', hrun⟩ := ih target st e hsym σ
              refine ⟨σ', ?_⟩
              rw [sym_run_succ_running _ _ _ (step_goto_sym σ c pc nextPc target env st hdec)]
              exact hrun
          | gotoIfNil target =>
              cases hb : st.back? with
              | none => simp [hb] at hsym
              | some v =>
                  cases v with
                  | int r =>
                      rcases Array.back?_eq_some_iff.mp hb with ⟨zs, rfl⟩
                      simp only [Array.back?_push, Array.pop_push] at hsym
                      obtain ⟨σ', hrun⟩ := ih nextPc zs e hsym σ
                      refine ⟨σ', ?_⟩
                      rw [sym_run_succ_running _ _ _
                        (step_gotoIfNil_int σ c pc nextPc target env zs r hdec)]
                      exact hrun
                  | bool cond =>
                      rcases Array.back?_eq_some_iff.mp hb with ⟨zs, rfl⟩
                      simp only [Array.back?_push, Array.pop_push] at hsym
                      cases hT : symExecStraight c fuel target zs with
                      | none => simp [mergeCond, hT] at hsym
                      | some eT =>
                          cases hF : symExecStraight c fuel nextPc zs with
                          | none => simp [mergeCond, hT, hF] at hsym
                          | some eF =>
                              simp only [mergeCond, hT, hF, Option.some.injEq] at hsym
                              subst hsym
                              obtain ⟨σT, hrunT⟩ := ih target zs eT hT σ
                              obtain ⟨σF, hrunF⟩ := ih nextPc zs eF hF σ
                              cases hc : cond.eval env with
                              | false =>
                                  refine ⟨σT, ?_⟩
                                  have hstep := step_gotoIfNil_bool σ c pc nextPc target env zs cond hdec
                                  simp only [hc, Bool.false_eq_true, if_false] at hstep
                                  rw [sym_run_succ_running _ _ _ hstep, hrunT]
                                  simp [FExp.eval, BExp.eval, hc]
                              | true =>
                                  refine ⟨σF, ?_⟩
                                  have hstep := step_gotoIfNil_bool σ c pc nextPc target env zs cond hdec
                                  simp only [hc, if_true] at hstep
                                  rw [sym_run_succ_running _ _ _ hstep, hrunF]
                                  simp [FExp.eval, BExp.eval, hc]
          | gotoIfNotNil target =>
              cases hb : st.back? with
              | none => simp [hb] at hsym
              | some v =>
                  cases v with
                  | int r =>
                      rcases Array.back?_eq_some_iff.mp hb with ⟨zs, rfl⟩
                      simp only [Array.back?_push, Array.pop_push] at hsym
                      obtain ⟨σ', hrun⟩ := ih target zs e hsym σ
                      refine ⟨σ', ?_⟩
                      rw [sym_run_succ_running _ _ _
                        (step_gotoIfNotNil_int σ c pc nextPc target env zs r hdec)]
                      exact hrun
                  | bool cond =>
                      rcases Array.back?_eq_some_iff.mp hb with ⟨zs, rfl⟩
                      simp only [Array.back?_push, Array.pop_push] at hsym
                      cases hT : symExecStraight c fuel target zs with
                      | none => simp [mergeCond, hT] at hsym
                      | some eT =>
                          cases hF : symExecStraight c fuel nextPc zs with
                          | none => simp [mergeCond, hT, hF] at hsym
                          | some eF =>
                              simp only [mergeCond, hT, hF, Option.some.injEq] at hsym
                              subst hsym
                              obtain ⟨σT, hrunT⟩ := ih target zs eT hT σ
                              obtain ⟨σF, hrunF⟩ := ih nextPc zs eF hF σ
                              cases hc : cond.eval env with
                              | true =>
                                  refine ⟨σT, ?_⟩
                                  have hstep := step_gotoIfNotNil_bool σ c pc nextPc target env zs cond hdec
                                  simp only [hc, if_true] at hstep
                                  rw [sym_run_succ_running _ _ _ hstep, hrunT]
                                  simp [FExp.eval, BExp.eval, hc]
                              | false =>
                                  refine ⟨σF, ?_⟩
                                  have hstep := step_gotoIfNotNil_bool σ c pc nextPc target env zs cond hdec
                                  simp only [hc, Bool.false_eq_true, if_false] at hstep
                                  rw [sym_run_succ_running _ _ _ hstep, hrunF]
                                  simp [FExp.eval, BExp.eval, hc]
          | gotoIfNilElsePop target =>
              cases hb : st.back? with
              | none => simp [hb] at hsym
              | some v =>
                  cases v with
                  | int r =>
                      rcases Array.back?_eq_some_iff.mp hb with ⟨zs, rfl⟩
                      simp only [Array.back?_push, Array.pop_push] at hsym
                      obtain ⟨σ', hrun⟩ := ih nextPc zs e hsym σ
                      refine ⟨σ', ?_⟩
                      rw [sym_run_succ_running _ _ _
                        (step_gotoIfNilElsePop_int σ c pc nextPc target env zs r hdec)]
                      exact hrun
                  | bool cond =>
                      rcases Array.back?_eq_some_iff.mp hb with ⟨zs, rfl⟩
                      simp only [Array.back?_push, Array.pop_push] at hsym
                      cases hT : symExecStraight c fuel target (zs.push (.bool cond)) with
                      | none => simp [mergeCond, hT] at hsym
                      | some eT =>
                          cases hF : symExecStraight c fuel nextPc zs with
                          | none => simp [mergeCond, hT, hF] at hsym
                          | some eF =>
                              simp only [mergeCond, hT, hF, Option.some.injEq] at hsym
                              subst hsym
                              obtain ⟨σT, hrunT⟩ := ih target (zs.push (.bool cond)) eT hT σ
                              obtain ⟨σF, hrunF⟩ := ih nextPc zs eF hF σ
                              cases hc : cond.eval env with
                              | false =>
                                  refine ⟨σT, ?_⟩
                                  have hstep := step_gotoIfNilElsePop_bool σ c pc nextPc target env zs cond hdec
                                  simp only [hc, Bool.false_eq_true, if_false] at hstep
                                  rw [sym_run_succ_running _ _ _ hstep, hrunT]
                                  simp [FExp.eval, BExp.eval, hc]
                              | true =>
                                  refine ⟨σF, ?_⟩
                                  have hstep := step_gotoIfNilElsePop_bool σ c pc nextPc target env zs cond hdec
                                  simp only [hc, if_true] at hstep
                                  rw [sym_run_succ_running _ _ _ hstep, hrunF]
                                  simp [FExp.eval, BExp.eval, hc]
          | gotoIfNotNilElsePop target =>
              cases hb : st.back? with
              | none => simp [hb] at hsym
              | some v =>
                  cases v with
                  | int r =>
                      rcases Array.back?_eq_some_iff.mp hb with ⟨zs, rfl⟩
                      simp only [Array.back?_push] at hsym
                      obtain ⟨σ', hrun⟩ := ih target (zs.push (.int r)) e hsym σ
                      refine ⟨σ', ?_⟩
                      rw [sym_run_succ_running _ _ _
                        (step_gotoIfNotNilElsePop_int σ c pc nextPc target env zs r hdec)]
                      exact hrun
                  | bool cond =>
                      rcases Array.back?_eq_some_iff.mp hb with ⟨zs, rfl⟩
                      simp only [Array.back?_push, Array.pop_push] at hsym
                      cases hT : symExecStraight c fuel target (zs.push (.bool cond)) with
                      | none => simp [mergeCond, hT] at hsym
                      | some eT =>
                          cases hF : symExecStraight c fuel nextPc zs with
                          | none => simp [mergeCond, hT, hF] at hsym
                          | some eF =>
                              simp only [mergeCond, hT, hF, Option.some.injEq] at hsym
                              subst hsym
                              obtain ⟨σT, hrunT⟩ := ih target (zs.push (.bool cond)) eT hT σ
                              obtain ⟨σF, hrunF⟩ := ih nextPc zs eF hF σ
                              cases hc : cond.eval env with
                              | true =>
                                  refine ⟨σT, ?_⟩
                                  have hstep := step_gotoIfNotNilElsePop_bool σ c pc nextPc target env zs cond hdec
                                  simp only [hc, if_true] at hstep
                                  rw [sym_run_succ_running _ _ _ hstep, hrunT]
                                  simp [FExp.eval, BExp.eval, hc]
                              | false =>
                                  refine ⟨σF, ?_⟩
                                  have hstep := step_gotoIfNotNilElsePop_bool σ c pc nextPc target env zs cond hdec
                                  simp only [hc, Bool.false_eq_true, if_false] at hstep
                                  rw [sym_run_succ_running _ _ _ hstep, hrunF]
                                  simp [FExp.eval, BExp.eval, hc]
          | ret =>
              cases hb : st.back? with
              | none => simp [hb] at hsym
              | some v =>
                  cases v with
                  | bool _ => simp [hb] at hsym
                  | int r =>
                      simp only [hb, Option.some.injEq] at hsym
                      subst hsym
                      obtain ⟨σ', hstep⟩ := step_ret_sym σ c pc nextPc env st r hdec hb
                      refine ⟨σ', ?_⟩
                      rw [sym_run_succ_finished _ _ _ hstep]
                      simp [FExp.eval]
          | call nargs =>
              simp [symStep] at hsym
          | switch =>
              simp [symStep] at hsym
          | car =>
              simp [symStep] at hsym
          | cdr =>
              simp [symStep] at hsym
          | cons =>
              simp [symStep] at hsym
          | list1 =>
              simp [symStep] at hsym
          | list2 =>
              simp [symStep] at hsym
          | list3 =>
              simp [symStep] at hsym
          | list4 =>
              simp [symStep] at hsym
          | listN n =>
              simp [symStep] at hsym
          | nth =>
              simp [symStep] at hsym
          | nthcdr =>
              simp [symStep] at hsym
          | eq =>
              simp [symStep] at hsym
          | memq =>
              simp [symStep] at hsym
          | isNot =>
              simp [symStep] at hsym
          | consp =>
              simp [symStep] at hsym
          | symbolp =>
              simp [symStep] at hsym
          | listp =>
              simp [symStep] at hsym
          | stringp =>
              simp [symStep] at hsym
          | integerp =>
              simp [symStep] at hsym
          | numberp =>
              simp [symStep] at hsym
          | sub1 =>
              cases hs : symStep c (Instr.sub1) st with
              | none => simp [hs] at hsym
              | some st' =>
                  simp only [hs] at hsym
                  obtain ⟨σ', hrun⟩ := ih nextPc st' e hsym σ
                  refine ⟨σ', ?_⟩
                  have hstep := step_supported_sym σ c pc nextPc env st st' (Instr.sub1) hdec hs
                  rw [sym_run_succ_running _ _ _ hstep]
                  exact hrun
          | add1 =>
              cases hs : symStep c (Instr.add1) st with
              | none => simp [hs] at hsym
              | some st' =>
                  simp only [hs] at hsym
                  obtain ⟨σ', hrun⟩ := ih nextPc st' e hsym σ
                  refine ⟨σ', ?_⟩
                  have hstep := step_supported_sym σ c pc nextPc env st st' (Instr.add1) hdec hs
                  rw [sym_run_succ_running _ _ _ hstep]
                  exact hrun
          | numEq =>
              cases hs : symStep c (Instr.numEq) st with
              | none => simp [hs] at hsym
              | some st' =>
                  simp only [hs] at hsym
                  obtain ⟨σ', hrun⟩ := ih nextPc st' e hsym σ
                  refine ⟨σ', ?_⟩
                  have hstep := step_supported_sym σ c pc nextPc env st st' (Instr.numEq) hdec hs
                  rw [sym_run_succ_running _ _ _ hstep]
                  exact hrun
          | gtr =>
              cases hs : symStep c (Instr.gtr) st with
              | none => simp [hs] at hsym
              | some st' =>
                  simp only [hs] at hsym
                  obtain ⟨σ', hrun⟩ := ih nextPc st' e hsym σ
                  refine ⟨σ', ?_⟩
                  have hstep := step_supported_sym σ c pc nextPc env st st' (Instr.gtr) hdec hs
                  rw [sym_run_succ_running _ _ _ hstep]
                  exact hrun
          | lss =>
              cases hs : symStep c (Instr.lss) st with
              | none => simp [hs] at hsym
              | some st' =>
                  simp only [hs] at hsym
                  obtain ⟨σ', hrun⟩ := ih nextPc st' e hsym σ
                  refine ⟨σ', ?_⟩
                  have hstep := step_supported_sym σ c pc nextPc env st st' (Instr.lss) hdec hs
                  rw [sym_run_succ_running _ _ _ hstep]
                  exact hrun
          | leq =>
              cases hs : symStep c (Instr.leq) st with
              | none => simp [hs] at hsym
              | some st' =>
                  simp only [hs] at hsym
                  obtain ⟨σ', hrun⟩ := ih nextPc st' e hsym σ
                  refine ⟨σ', ?_⟩
                  have hstep := step_supported_sym σ c pc nextPc env st st' (Instr.leq) hdec hs
                  rw [sym_run_succ_running _ _ _ hstep]
                  exact hrun
          | geq =>
              cases hs : symStep c (Instr.geq) st with
              | none => simp [hs] at hsym
              | some st' =>
                  simp only [hs] at hsym
                  obtain ⟨σ', hrun⟩ := ih nextPc st' e hsym σ
                  refine ⟨σ', ?_⟩
                  have hstep := step_supported_sym σ c pc nextPc env st st' (Instr.geq) hdec hs
                  rw [sym_run_succ_running _ _ _ hstep]
                  exact hrun
          | diff =>
              cases hs : symStep c (Instr.diff) st with
              | none => simp [hs] at hsym
              | some st' =>
                  simp only [hs] at hsym
                  obtain ⟨σ', hrun⟩ := ih nextPc st' e hsym σ
                  refine ⟨σ', ?_⟩
                  have hstep := step_supported_sym σ c pc nextPc env st st' (Instr.diff) hdec hs
                  rw [sym_run_succ_running _ _ _ hstep]
                  exact hrun
          | negate =>
              cases hs : symStep c (Instr.negate) st with
              | none => simp [hs] at hsym
              | some st' =>
                  simp only [hs] at hsym
                  obtain ⟨σ', hrun⟩ := ih nextPc st' e hsym σ
                  refine ⟨σ', ?_⟩
                  have hstep := step_supported_sym σ c pc nextPc env st st' (Instr.negate) hdec hs
                  rw [sym_run_succ_running _ _ _ hstep]
                  exact hrun
          | plus =>
              cases hs : symStep c (Instr.plus) st with
              | none => simp [hs] at hsym
              | some st' =>
                  simp only [hs] at hsym
                  obtain ⟨σ', hrun⟩ := ih nextPc st' e hsym σ
                  refine ⟨σ', ?_⟩
                  have hstep := step_supported_sym σ c pc nextPc env st st' (Instr.plus) hdec hs
                  rw [sym_run_succ_running _ _ _ hstep]
                  exact hrun
          | max =>
              cases hs : symStep c (Instr.max) st with
              | none => simp [hs] at hsym
              | some st' =>
                  simp only [hs] at hsym
                  obtain ⟨σ', hrun⟩ := ih nextPc st' e hsym σ
                  refine ⟨σ', ?_⟩
                  have hstep := step_supported_sym σ c pc nextPc env st st' (Instr.max) hdec hs
                  rw [sym_run_succ_running _ _ _ hstep]
                  exact hrun
          | min =>
              cases hs : symStep c (Instr.min) st with
              | none => simp [hs] at hsym
              | some st' =>
                  simp only [hs] at hsym
                  obtain ⟨σ', hrun⟩ := ih nextPc st' e hsym σ
                  refine ⟨σ', ?_⟩
                  have hstep := step_supported_sym σ c pc nextPc env st st' (Instr.min) hdec hs
                  rw [sym_run_succ_running _ _ _ hstep]
                  exact hrun
          | mult =>
              cases hs : symStep c (Instr.mult) st with
              | none => simp [hs] at hsym
              | some st' =>
                  simp only [hs] at hsym
                  obtain ⟨σ', hrun⟩ := ih nextPc st' e hsym σ
                  refine ⟨σ', ?_⟩
                  have hstep := step_supported_sym σ c pc nextPc env st st' (Instr.mult) hdec hs
                  rw [sym_run_succ_running _ _ _ hstep]
                  exact hrun
          | length =>
              simp [symStep] at hsym
          | aref =>
              simp [symStep] at hsym
          | aset =>
              simp [symStep] at hsym
          | elt =>
              simp [symStep] at hsym
          | substring =>
              simp [symStep] at hsym
          | concat2 =>
              simp [symStep] at hsym
          | concat3 =>
              simp [symStep] at hsym
          | concat4 =>
              simp [symStep] at hsym
          | concatN n =>
              simp [symStep] at hsym
          | equal =>
              simp [symStep] at hsym
          | assq =>
              simp [symStep] at hsym
          | member =>
              simp [symStep] at hsym
          | nreverse =>
              simp [symStep] at hsym
          | stringEq =>
              simp [symStep] at hsym
          | stringLt =>
              simp [symStep] at hsym
          | carSafe =>
              simp [symStep] at hsym
          | cdrSafe =>
              simp [symStep] at hsym
          | setcar =>
              simp [symStep] at hsym
          | setcdr =>
              simp [symStep] at hsym
          | nconc =>
              simp [symStep] at hsym
          | quo =>
              simp [symStep] at hsym
          | rem =>
              simp [symStep] at hsym
          | varref idx =>
              simp [symStep] at hsym
          | varset idx =>
              simp [symStep] at hsym
          | varbind idx =>
              simp [symStep] at hsym
          | unbind n =>
              simp [symStep] at hsym
          | pophandler =>
              simp [symStep] at hsym
          | pushconditioncase target =>
              simp [symStep] at hsym
          | pushcatch target =>
              simp [symStep] at hsym
          | unwindProtect =>
              simp [symStep] at hsym
          | symbolValue =>
              simp [symStep] at hsym
          | symbolFunction =>
              simp [symStep] at hsym
          | set =>
              simp [symStep] at hsym
          | fset =>
              simp [symStep] at hsym
          | get =>
              simp [symStep] at hsym
          | raw op name =>
              simp [symStep] at hsym
@[simp] theorem initSymStack_nil : initSymStack [] = #[] := rfl

@[simp] theorem initSymStack_one (a : Int) :
    initSymStack [a] = #[SExp.int (IExp.arg 0)] := rfl

@[simp] theorem initSymStack_two (a b : Int) :
    initSymStack [a, b] = #[SExp.int (IExp.arg 0), SExp.int (IExp.arg 1)] := rfl

@[simp] theorem initSymStack_three (a b c : Int) :
    initSymStack [a, b, c] =
      #[SExp.int (IExp.arg 0), SExp.int (IExp.arg 1), SExp.int (IExp.arg 2)] := rfl

theorem evalStack_initSymStack (env : List Int) :
    evalStack env (initSymStack env) = (env.map Val.int).toArray := by
  apply Array.toList_inj.mp
  simp only [evalStack, initSymStack, Array.toList_map]
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_map, List.length_range, List.getElem_range]
    simp [SExp.eval, IExp.eval]
    have hi : i < env.length := by simpa using h2
    simp [List.getElem?_eq_getElem hi]


theorem fixedVals_eq (env : List Int) :
    ((List.range env.length).map (fun i => ((env.map Val.int)[i]?).getD Val.nil)) =
      env.map Val.int := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    have hi : i < env.length := by simpa using h2
    have hi' : env[i]? = some env[i] := List.getElem?_eq_getElem hi
    simp [hi']

theorem startState_simple (σ : State) (c : Code) (env : List Int)
    (hargs : c.args = { mandatory := env.length, rest := false, nonrest := env.length })
    (hD : σ.evalDepth + 1 ≤ defaultMaxEvalDepth) :
    Step.startState σ c (env.map Val.int) =
      .ok (singleFrameState σ c 0 (evalStack env (initSymStack env))) := by
  have hcond : ((!({ mandatory := env.length, rest := false, nonrest := env.length } : ArgDesc).accepts env.length) = true) = False := by
    simp [ArgDesc.accepts]
  have hdep : (defaultMaxEvalDepth < σ.evalDepth + 1) = False := by
    have : ¬ defaultMaxEvalDepth < σ.evalDepth + 1 := by omega
    simp [this]
  unfold Step.startState Step.calleeStack
  simp only [hargs, List.length_map, hcond, hdep, Bool.false_eq_true, ite_false]
  simp only [evalStack_initSymStack, fixedVals_eq, singleFrameState]

theorem symExecStraight_lift_ok (σ : State) (c : Code) (env : List Int)
    (fuel : Nat) (e : FExp)
    (hargs : c.args = { mandatory := env.length, rest := false, nonrest := env.length })
    (hD : σ.evalDepth + 1 ≤ defaultMaxEvalDepth)
    (hsym : symExecStraight c fuel 0 (initSymStack env) = some e) :
    run_bc_rel c (env.map Val.int) σ (.ok (.int (e.eval env))) := by
  refine ⟨fuel, ?_⟩
  unfold run_bc
  rw [startState_simple σ c env hargs hD]
  simp only
  obtain ⟨σ', hrun⟩ := symExecStraight_sound c env fuel 0 (initSymStack env) e hsym σ
  rw [hrun]
  simp [Outcome.toLResult]

/-- Total straight-line lifted evaluator: `none` in the symbolic executor
becomes a `stuck` result for inputs or code outside the supported subset. -/
def liftStraight (c : Code) (fuel : Nat) (env : List Int) : LResult Val :=
  match symExecStraight c fuel 0 (initSymStack env) with
  | some e => .ok (.int (e.eval env))
  | none => .stuck (.badFrame "straight-line lift failed")

theorem liftStraight_lift_ok (σ : State) (c : Code) (env : List Int) (fuel : Nat)
    (e : FExp) (hargs : c.args = { mandatory := env.length, rest := false, nonrest := env.length })
    (hD : σ.evalDepth + 1 ≤ defaultMaxEvalDepth)
    (hsym : symExecStraight c fuel 0 (initSymStack env) = some e) :
    liftStraight c fuel env = .ok (.int (e.eval env)) := by
  simp [liftStraight, hsym]

end LeanElc
