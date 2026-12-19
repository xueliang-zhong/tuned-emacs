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

/-- Evaluate a symbolic stack pointwise to machine values. -/
def evalStack (env : List Int) (st : Array IExp) : Array Val :=
  st.map (fun e => Val.int (e.eval env))

/-- Initial symbolic stack for `n` integer arguments. -/
def initSymStack (env : List Int) : Array IExp :=
  (List.range env.length).map IExp.arg |>.toArray

/-- One symbolic instruction step for the supported total integer subset.
`none` means the instruction is outside the lifted subset or would signal. -/
def symStep (c : Code) (instr : Instr) (st : Array IExp) : Option (Array IExp) :=
  match instr with
  | .stackRef n =>
      if n < st.size then some (st.push (st[st.size - 1 - n]!)) else none
  | .dup =>
      match st.back? with
      | some v => some (st.push v)
      | none => none
  | .discard =>
      match st.back? with
      | some _ => some st.pop
      | none => none
  | .add1 =>
      match st.back? with
      | some a => some (st.pop.push (.add1 a))
      | none => none
  | .sub1 =>
      match st.back? with
      | some a => some (st.pop.push (.sub1 a))
      | none => none
  | .negate =>
      match st.back? with
      | some a => some (st.pop.push (.neg a))
      | none => none
  | .plus | .diff | .mult | .max | .min =>
      match st.back?, st.pop.back? with
      | some b, some a =>
          let e := match instr with
            | .plus => IExp.add a b
            | .diff => IExp.sub a b
            | .mult => IExp.mul a b
            | .max => IExp.max a b
            | _ => IExp.min a b
          some (st.pop.pop.push e)
      | _, _ => none
  | _ => none

/-- Straight-line symbolic execution from `(pc, st)`: follows instructions,
unconditional gotos and returns until `ret`. -/
def symExecStraight (c : Code) : Nat → Nat → Array IExp → Option IExp
  | 0, _, _ => none
  | fuel + 1, pc, st =>
      match c.decodeAt pc with
      | .error _ => none
      | .ok (instr, nextPc) =>
          match instr with
          | .ret =>
              match st.back? with
              | some e => some e
              | none => none
          | .goto target => symExecStraight c fuel target st
          | _ =>
              match symStep c instr st with
              | some st' => symExecStraight c fuel nextPc st'
              | none => none

/-- Pure lifted evaluation of an `IExp` on integer-valued arguments. -/
def evalArgs (e : IExp) (env : List Int) : LResult Val :=
  .ok (.int (e.eval env))


@[simp] theorem evalStack_push (env : List Int) (st : Array IExp) (e : IExp) :
    evalStack env (st.push e) = (evalStack env st).push (Val.int (e.eval env)) := by
  simp [evalStack, Array.map_push]

@[simp] theorem evalStack_pop (env : List Int) (st : Array IExp) :
    evalStack env st.pop = (evalStack env st).pop := by
  simp [evalStack, Array.map_pop]

@[simp] theorem evalStack_size (env : List Int) (st : Array IExp) :
    (evalStack env st).size = st.size := by
  simp [evalStack]

theorem evalStack_getElem! (env : List Int) (st : Array IExp) (i : Nat) (h : i < st.size) :
    (evalStack env st)[i]! = Val.int ((st[i]!).eval env) := by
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


/-- Single-frame machine state corresponding to a symbolic straight-line
configuration. -/
def singleFrameState (σ : State) (c : Code) (pc : Nat) (st : Array Val) : State :=
  { heap := σ.heap, syms := σ.syms,
    frames := [{ code := c, pc := pc, stack := st,
                 frameId := σ.nextFrameId, specBase := σ.specpdl.length }],
    specpdl := σ.specpdl, evalDepth := σ.evalDepth + 1,
    mode := .run, nextFrameId := σ.nextFrameId + 1 }

theorem popN_two_eval (env : List Int) (zs : Array IExp) (a b : IExp) :
    ∀ (f : Frame), f.stack = evalStack env ((zs.push a).push b) →
    Step.popN f 2 = some ([Val.int (a.eval env), Val.int (b.eval env)],
        { f with stack := evalStack env zs }) := by
  intro f hstack
  unfold Step.popN
  rw [hstack]
  simp [evalStack, Array.map_push, Array.toList_extract]
  have h : zs.size + 1 + 1 - zs.size = 2 := by omega
  rw [h]
  rfl

theorem execInstr_symStep (σ : State) (pc : Nat) (f : Frame) (rest : List Frame)
    (c : Code) (instr : Instr) (env : List Int) (st st' : Array IExp)
    (hframes : σ.frames = f :: rest) (hstack : f.stack = evalStack env st)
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
    simp [symStep] at hsym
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
        simp [evalStack, Array.map_push, hframes, Step.setHead, IExp.eval]
  | constant idx =>
    simp [symStep] at hsym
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
    | some a =>
        rcases Array.back?_eq_some_iff.mp hb with ⟨zs, rfl⟩
        simp only [symStep, Array.back?_push] at hsym
        simp only [Array.pop_push, Option.some.injEq] at hsym
        subst hsym
        simp only [Step.execInstr, Step.execPrim1, Step.popN]
        rw [hstack]
        simp [evalStack, Array.map_push, Array.toList_extract, primSub1_val, Prim.value,
          Step.applyPrimOutcome, Step.setHead, Frame.push, hframes, IExp.eval]
  | add1 =>
    cases hb : st.back? with
    | none => simp [symStep, hb] at hsym
    | some a =>
        rcases Array.back?_eq_some_iff.mp hb with ⟨zs, rfl⟩
        simp only [symStep, Array.back?_push] at hsym
        simp only [Array.pop_push, Option.some.injEq] at hsym
        subst hsym
        simp only [Step.execInstr, Step.execPrim1, Step.popN]
        rw [hstack]
        simp [evalStack, Array.map_push, Array.toList_extract, primAdd1_val, Prim.value,
          Step.applyPrimOutcome, Step.setHead, Frame.push, hframes, IExp.eval]
  | numEq =>
    simp [symStep] at hsym
  | gtr =>
    simp [symStep] at hsym
  | lss =>
    simp [symStep] at hsym
  | leq =>
    simp [symStep] at hsym
  | geq =>
    simp [symStep] at hsym
  | diff =>
    cases hb : st.back? with
    | none => simp [symStep, hb] at hsym
    | some b =>
        cases ha : st.pop.back? with
        | none => simp [symStep, hb, ha] at hsym
        | some a =>
            rcases Array.back?_eq_some_iff.mp hb with ⟨ys, rfl⟩
            simp only [Array.pop_push] at ha
            rcases Array.back?_eq_some_iff.mp ha with ⟨zs, rfl⟩
            simp only [symStep, Array.back?_push, Array.pop_push] at hsym
            simp only [Option.some.injEq] at hsym
            rw [← hsym]
            simp only [Step.execInstr, Step.execPrim2]
            rw [popN_two_eval env zs a b f hstack]
            simp [primDiff_pair, Prim.value, Step.applyPrimOutcome, Step.setHead, Frame.push,
              evalStack, Array.map_push, hframes, IExp.eval]
  | negate =>
    cases hb : st.back? with
    | none => simp [symStep, hb] at hsym
    | some a =>
        rcases Array.back?_eq_some_iff.mp hb with ⟨zs, rfl⟩
        simp only [symStep, Array.back?_push] at hsym
        simp only [Array.pop_push, Option.some.injEq] at hsym
        subst hsym
        simp only [Step.execInstr, Step.execPrim1, Step.popN]
        rw [hstack]
        simp [evalStack, Array.map_push, Array.toList_extract, primNegate_val, Prim.value,
          Step.applyPrimOutcome, Step.setHead, Frame.push, hframes, IExp.eval]
  | plus =>
    cases hb : st.back? with
    | none => simp [symStep, hb] at hsym
    | some b =>
        cases ha : st.pop.back? with
        | none => simp [symStep, hb, ha] at hsym
        | some a =>
            rcases Array.back?_eq_some_iff.mp hb with ⟨ys, rfl⟩
            simp only [Array.pop_push] at ha
            rcases Array.back?_eq_some_iff.mp ha with ⟨zs, rfl⟩
            simp only [symStep, Array.back?_push, Array.pop_push] at hsym
            simp only [Option.some.injEq] at hsym
            rw [← hsym]
            simp only [Step.execInstr, Step.execPrim2]
            rw [popN_two_eval env zs a b f hstack]
            simp [primPlus_pair, Prim.value, Step.applyPrimOutcome, Step.setHead, Frame.push,
              evalStack, Array.map_push, hframes, IExp.eval]
  | max =>
    cases hb : st.back? with
    | none => simp [symStep, hb] at hsym
    | some b =>
        cases ha : st.pop.back? with
        | none => simp [symStep, hb, ha] at hsym
        | some a =>
            rcases Array.back?_eq_some_iff.mp hb with ⟨ys, rfl⟩
            simp only [Array.pop_push] at ha
            rcases Array.back?_eq_some_iff.mp ha with ⟨zs, rfl⟩
            simp only [symStep, Array.back?_push, Array.pop_push] at hsym
            simp only [Option.some.injEq] at hsym
            rw [← hsym]
            simp only [Step.execInstr, Step.execPrim2]
            rw [popN_two_eval env zs a b f hstack]
            simp [primMax_pair, Prim.value, Step.applyPrimOutcome, Step.setHead, Frame.push,
              evalStack, Array.map_push, hframes, IExp.eval]
  | min =>
    cases hb : st.back? with
    | none => simp [symStep, hb] at hsym
    | some b =>
        cases ha : st.pop.back? with
        | none => simp [symStep, hb, ha] at hsym
        | some a =>
            rcases Array.back?_eq_some_iff.mp hb with ⟨ys, rfl⟩
            simp only [Array.pop_push] at ha
            rcases Array.back?_eq_some_iff.mp ha with ⟨zs, rfl⟩
            simp only [symStep, Array.back?_push, Array.pop_push] at hsym
            simp only [Option.some.injEq] at hsym
            rw [← hsym]
            simp only [Step.execInstr, Step.execPrim2]
            rw [popN_two_eval env zs a b f hstack]
            simp [primMin_pair, Prim.value, Step.applyPrimOutcome, Step.setHead, Frame.push,
              evalStack, Array.map_push, hframes, IExp.eval]
  | mult =>
    cases hb : st.back? with
    | none => simp [symStep, hb] at hsym
    | some b =>
        cases ha : st.pop.back? with
        | none => simp [symStep, hb, ha] at hsym
        | some a =>
            rcases Array.back?_eq_some_iff.mp hb with ⟨ys, rfl⟩
            simp only [Array.pop_push] at ha
            rcases Array.back?_eq_some_iff.mp ha with ⟨zs, rfl⟩
            simp only [symStep, Array.back?_push, Array.pop_push] at hsym
            simp only [Option.some.injEq] at hsym
            rw [← hsym]
            simp only [Step.execInstr, Step.execPrim2]
            rw [popN_two_eval env zs a b f hstack]
            simp [primMult_pair, Prim.value, Step.applyPrimOutcome, Step.setHead, Frame.push,
              evalStack, Array.map_push, hframes, IExp.eval]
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
    (st : Array IExp) (instr : Instr) (nextPc : Nat)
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
    (st : Array IExp) (e : IExp)
    (hdec : c.decodeAt pc = .ok (.ret, nextPc)) (hb : st.back? = some e) :
    ∃ σ', Step.step (singleFrameState σ c pc (evalStack env st)) =
      .finished (.ret (.int (e.eval env)) σ') := by
  rcases Array.back?_eq_some_iff.mp hb with ⟨zs, rfl⟩
  rw [step_decode_eq σ c pc env (zs.push e) .ret nextPc hdec]
  refine ⟨{ heap := σ.heap, syms := σ.syms, frames := [],
            specpdl := σ.specpdl, evalDepth := σ.evalDepth, mode := .run,
            nextFrameId := σ.nextFrameId + 1 }, ?_⟩
  simp only [singleFrameState, Step.execInstr, Frame.pop?, evalStack, Array.map_push]
  simp

theorem step_goto_sym (σ : State) (c : Code) (pc nextPc target : Nat) (env : List Int)
    (st : Array IExp) (hdec : c.decodeAt pc = .ok (.goto target, nextPc)) :
    Step.step (singleFrameState σ c pc (evalStack env st)) =
      .running (singleFrameState σ c target (evalStack env st)) := by
  rw [step_decode_eq σ c pc env st (.goto target) nextPc hdec]
  simp [Step.execInstr, Step.setHead, singleFrameState]

theorem step_supported_sym (σ : State) (c : Code) (pc nextPc : Nat) (env : List Int)
    (st st' : Array IExp) (instr : Instr)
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
    [] c instr env st st' rfl rfl hsym
  rw [h]
  simp [singleFrameState]

theorem symExecStraight_sound (c : Code) (env : List Int) :
    ∀ (fuel pc : Nat) (st : Array IExp) (e : IExp),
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
              simp [symStep] at hsym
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
              simp [symStep] at hsym
          | goto target =>
              simp only at hsym
              obtain ⟨σ', hrun⟩ := ih target st e hsym σ
              refine ⟨σ', ?_⟩
              rw [sym_run_succ_running _ _ _ (step_goto_sym σ c pc nextPc target env st hdec)]
              exact hrun
          | gotoIfNil target =>
              simp [symStep] at hsym
          | gotoIfNotNil target =>
              simp [symStep] at hsym
          | gotoIfNilElsePop target =>
              simp [symStep] at hsym
          | gotoIfNotNilElsePop target =>
              simp [symStep] at hsym
          | ret =>
              cases hb : st.back? with
              | none => simp [hb] at hsym
              | some ex =>
                  simp only [hb, Option.some.injEq] at hsym
                  subst hsym
                  obtain ⟨σ', hstep⟩ := step_ret_sym σ c pc nextPc env st ex hdec hb
                  refine ⟨σ', ?_⟩
                  rw [sym_run_succ_finished _ _ _ hstep]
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
              simp [symStep] at hsym
          | gtr =>
              simp [symStep] at hsym
          | lss =>
              simp [symStep] at hsym
          | leq =>
              simp [symStep] at hsym
          | geq =>
              simp [symStep] at hsym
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


theorem evalStack_initSymStack (env : List Int) :
    evalStack env (initSymStack env) = (env.map Val.int).toArray := by
  apply Array.toList_inj.mp
  simp only [evalStack, initSymStack, Array.toList_map]
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_map, List.length_range, List.getElem_range]
    simp [IExp.eval]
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
    (fuel : Nat) (e : IExp)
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
    (e : IExp) (hargs : c.args = { mandatory := env.length, rest := false, nonrest := env.length })
    (hD : σ.evalDepth + 1 ≤ defaultMaxEvalDepth)
    (hsym : symExecStraight c fuel 0 (initSymStack env) = some e) :
    liftStraight c fuel env = .ok (.int (e.eval env)) := by
  simp [liftStraight, hsym]

end LeanElc
