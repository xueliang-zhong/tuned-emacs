import Lemacs.Machine

open Heap
namespace M

/-! ## The fast loop

`loop` above is the meaning of a program.  Below, the registers are parameters, frequent
instructions touch only the registers they use, and values that would be pushed only to be
popped never reach the stack.  `loop_eq` proves that nothing changed, and on the strength of
it the compiler replaces `loop` by `loopF` everywhere. -/

@[noinline] def gcStep (m : M) : M := m.gc.step

/-- Two pushes and an operation are one push. -/
theorem push_push_op (st : Array Val) (a b v : Val) :
    ((st.push a).push b).pop.setIfInBounds (((st.push a).push b).size - 2) v = st.push v := by
  simp only [Array.pop_push, Array.size_push]
  rw [show st.size + 1 + 1 - 2 = st.size by omega]
  apply Array.ext_getElem?
  intro i
  simp only [Array.getElem?_setIfInBounds, Array.getElem?_push, Array.size_push]
  grind

theorem peek1 (st : Array Val) (a b : Val) :
    ((st.push a).push b).getD (((st.push a).push b).size - 1 - 1) .nil = a := by
  simp [Array.getD_eq_getD_getElem?, Array.getElem?_push]
theorem peek0 (st : Array Val) (a b : Val) :
    ((st.push a).push b).getD (((st.push a).push b).size - 1 - 0) .nil = b := by
  rw [Array.getD_eq_getD_getElem?, show ((st.push a).push b).size - 1 - 0 = (st.push a).size by simp,
    Array.getElem?_push_size]; rfl

theorem push_op (st : Array Val) (a v : Val) :
    (st.push a).setIfInBounds ((st.push a).size - 1) v = st.push v := by
  apply Array.ext_getElem?
  intro i
  simp only [Array.getElem?_setIfInBounds, Array.getElem?_push, Array.size_push]
  grind

/-- A push does not disturb what is below. -/
theorem push_getD (st : Array Val) (a : Val) (i : Nat) (h : i < st.size) :
    (st.push a).getD i .nil = st.getD i .nil := by
  simp [Array.getD_eq_getD_getElem?, Array.getElem?_push, Nat.ne_of_lt h]

/-- The new frame finds its function below the arguments. -/
theorem frame_fun (st : Array Val) (g a b : Val) (c : Nat) (hc : c < st.size) :
    (((st.setIfInBounds (st.size - 1 - c) g).push a).push b).getD (st.size - c - 1) .nil = g := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_push, Array.getElem?_setIfInBounds,
    Array.size_push, Array.size_setIfInBounds]
  grind

/-- Returning leaves the frame of the caller as it was. -/
theorem ret_fun (st : Array Val) (r : Val) (n i : Nat) (h : i < n) (hn : n ≤ st.size) :
    ((st.shrink n).push r).getD i .nil = st.getD i .nil := by
  have h' : i < st.size := by omega
  have ne : i ≠ min n st.size := by omega
  simp [Array.getD_eq_getD_getElem?, Array.getElem?_push, Array.getElem?_eq_getElem h', ne]
  simp [show i < min n st.size by omega]

theorem load_eq (m : M) (bp : Nat) {c caps} (e : m.h.get (m.st.getD (bp - 1) .nil) = .clos c caps) :
    m.load bp =
      { m with is := c.is, ks := c.ks, caps := caps, bp := bp, np := c.np
               inv := ⟨m.inv.a, fun _ hx => child_safe (m.inv.a.getD _) e (.inl hx),
                 fun _ hx => child_safe (m.inv.a.getD _) e (.inr hx)⟩ } := by
  unfold load
  simp only
  split
  · rename_i e'; rw [e] at e'; cases e'; rfl
  · rename_i x; exact absurd e (x _ _)

/-- A continuation that takes the machine as registers. -/
abbrev Regs (α : Type) := (h : Heap) → (st : Array Val) → (is : Array Instr) → (ks caps : Array Val) →
  (pc bp hp np : Nat) → Status → Array Prim → Roots h st ks caps → α

@[inline] def with_ (m : M) (k : Regs α) : α :=
  match m with
  | ⟨h, st, is, ks, caps, pc, bp, hp, np, status, prims, inv⟩ => k h st is ks caps pc bp hp np status prims inv

/-- Calling a function with exactly its required arguments, in one step. -/
theorem call_eq (k : Regs α) (h st is ks caps pc bp hp np prims inv) {c : Code} {cs : Array Val} {n v g p fl}
    (e : h.get (st.getD (st.size - 1 - c.req) .nil) = .sym n v g p fl) (e' : h.get g = .clos c cs)
    (q2 : c.opt = 0) (q3 : c.rest = false) (q4 : st.size ≤ maxStack) (q5 : c.req < st.size) {i1} :
    k h (((st.setIfInBounds (st.size - 1 - c.req) g).push (.ofNat (pc + 1))).push (.ofNat bp)) c.is c.ks cs 0
        (st.size - c.req) hp c.req .run prims i1 =
      (exec ⟨h, st, is, ks, caps, pc + 1, bp, hp, np, .run, prims, inv⟩ (.call c.req)).with_ k := by
  let m : M := ⟨h, st, is, ks, caps, pc + 1, bp, hp, np, .run, prims, inv⟩
  have hg : h.Safe g := child_safe (inv.a.getD _) e (.inr (.inl rfl))
  have np : c.np = c.req := by simp [Code.np, q2, q3]
  have c1 : m.exec (.call c.req) = (m.put (m.st.size - 1 - c.req) g hg).enter c c.req := by
    show call (99 + 1) c.req m = _
    unfold call
    simp only
    split
    · rename_i e1; have e1 := e.symm.trans e1; cases e1
    · rename_i e1
      have e1 := e.symm.trans e1; cases e1
      split
      · rename_i e2; have e2 := e'.symm.trans e2; cases e2; rfl
      · rename_i e2; have e2 := e'.symm.trans e2; cases e2
      · rename_i e2; have e2 := e'.symm.trans e2; cases e2
      · rename_i x _ _; exact absurd e' (x _ _)
    · rename_i e1; have e1 := e.symm.trans e1; cases e1
    · rename_i e1; have e1 := e.symm.trans e1; cases e1
    · rename_i x _ _; exact absurd e (x _ _ _ _ _)
  let m1 := m.put (m.st.size - 1 - c.req) g hg
  let m2 := (m1.push (.ofNat m1.pc) (m1.h.safe_ofNat _)).push (.ofNat m1.bp) (m1.h.safe_ofNat _)
  have c2 : m1.enter c c.req = (m2.load (st.size - c.req)).jump 0 := by
    have z : ¬ m1.st.size > maxStack := by
      simp only [m1, put, m, Array.size_setIfInBounds]; omega
    have s2 : m2.st.size - 2 - c.np = st.size - c.req := by
      simp only [m2, m1, put, push, m, Array.size_push, Array.size_setIfInBounds, np]; omega
    unfold enter
    rw [ite_eq_left ⟨rfl, q2, q3⟩]
    unfold enter.frame
    rw [ite_eq_right z]
    show (m2.load (m2.st.size - 2 - c.np)).jump 0 = _
    rw [s2]
  have fg : m2.st.getD (st.size - c.req - 1) .nil = g := frame_fun st g _ _ c.req q5
  show _ = (m.exec (.call c.req)).with_ k
  rw [c1, c2, load_eq m2 (st.size - c.req) (c := c) (caps := cs) (by rw [fg]; exact e')]
  simp only [with_, jump, np]; rfl

/-- Execute `i` at `pc` and continue with `k`. -/
@[inline] def dispatch (k : Regs α) (h : Heap) (st : Array Val) (is : Array Instr) (ks caps : Array Val)
    (pc bp hp np : Nat) (prims : Array Prim) (inv : Roots h st ks caps) (i : Instr) : α :=
  let cold (i : Instr) : α := (exec ⟨h, st, is, ks, caps, pc + 1, bp, hp, np, .run, prims, inv⟩ i).with_ k
  match i with
    | .loc i =>
      k h (st.push (st.getD (bp + i) .nil)) is ks caps (pc + 1) bp hp np .run prims
        ⟨inv.a.push (inv.a.getD _), inv.b, inv.c⟩
    | .const i =>
      k h (st.push (ks.getD i .nil)) is ks caps (pc + 1) bp hp np .run prims
        ⟨inv.a.push (inv.b.getD _), inv.b, inv.c⟩
    | .cap i =>
      k h (st.push (caps.getD i .nil)) is ks caps (pc + 1) bp hp np .run prims
        ⟨inv.a.push (inv.c.getD _), inv.b, inv.c⟩
    | .setLoc i =>
      let v := st.getD (st.size - 1 - 0) .nil
      k h (st.setIfInBounds (bp + i) v) is ks caps (pc + 1) bp hp np .run prims
        ⟨inv.a.set _ (inv.a.getD _), inv.b, inv.c⟩
    | .pop => k h st.pop is ks caps (pc + 1) bp hp np .run prims ⟨inv.a.pop, inv.b, inv.c⟩
    | .jmp t => k h st is ks caps t bp hp np .run prims inv
    | .jnil t =>
      if (st.getD (st.size - 1 - 0) .nil).isNil then
        k h st.pop is ks caps t bp hp np .run prims ⟨inv.a.pop, inv.b, inv.c⟩
      else k h st.pop is ks caps (pc + 1) bp hp np .run prims ⟨inv.a.pop, inv.b, inv.c⟩
    | .jnn t =>
      if (st.getD (st.size - 1 - 0) .nil).isNil then
        k h st.pop is ks caps (pc + 1) bp hp np .run prims ⟨inv.a.pop, inv.b, inv.c⟩
      else k h st.pop is ks caps t bp hp np .run prims ⟨inv.a.pop, inv.b, inv.c⟩
    | .jlocNil i t =>
      if (st.getD (bp + i) .nil).isNil then k h st is ks caps t bp hp np .run prims inv
      else k h st is ks caps (pc + 1) bp hp np .run prims inv
    | .gref i =>
      let s := ks.getD i .nil
      match e : h.get s with
      | .sym _ v _ _ fl =>
        if fl &&& 16 != 0 then cold (.gref i) else
        if v == .unbound then cold (.gref i)
        else k h (st.push v) is ks caps (pc + 1) bp hp np .run prims
          ⟨inv.a.push (child_safe (inv.b.getD i) e (.inl rfl)), inv.b, inv.c⟩
      | _ => cold (.gref i)
    | .locConst2 i c o =>
      let a := st.getD (bp + i) .nil
      let b := ks.getD c .nil
      match e : val2 o a b with
      | some v => k h (st.push v) is ks caps (pc + 1) bp hp np .run prims
          ⟨inv.a.push (val2_safe e), inv.b, inv.c⟩
      | none => cold (.locConst2 i c o)
    | .locOp1 i o =>
      match e : val1 h o (st.getD (bp + i) .nil) with
      | some v => k h (st.push v) is ks caps (pc + 1) bp hp np .run prims
          ⟨inv.a.push (val1_safe (inv.a.getD _) e), inv.b, inv.c⟩
      | none => cold (.locOp1 i o)
    | .op1 o =>
      match e : val1 h o (st.getD (st.size - 1 - 0) .nil) with
      | some v =>
        let i := st.size - 1
        k h (st.setIfInBounds i v) is ks caps (pc + 1) bp hp np .run prims
          ⟨inv.a.set _ (val1_safe (inv.a.getD _) e), inv.b, inv.c⟩
      | none => cold (.op1 o)
    | .call n =>
      match e : h.get (st.getD (st.size - 1 - n) .nil) with
      | .sym _ _ g _ _ =>
        match e' : h.get g with
        | .clos c cs =>
          if n = c.req ∧ c.opt = 0 ∧ c.rest = false ∧ st.size ≤ maxStack ∧ n < st.size then
            let b := st.size - n
            let i := st.size - 1 - n
            have hg := child_safe (inv.a.getD _) e (.inr (.inl rfl))
            k h (((st.setIfInBounds i g).push (.ofNat (pc + 1))).push (.ofNat bp)) c.is c.ks cs 0 b hp n .run prims
              ⟨((inv.a.set _ hg).push (h.safe_ofNat _)).push (h.safe_ofNat _),
                fun _ hx => child_safe hg e' (.inl hx), fun _ hx => child_safe hg e' (.inr hx)⟩
          else cold (.call n)
        | _ => cold (.call n)
      | _ => cold (.call n)
    | .ret =>
      let bp' := (st.getD (bp + (np + 1)) .nil).toNat
      match e : h.get (st.getD (bp' - 1) .nil) with
      | .clos c cs =>
        if bp' - 1 < bp - 1 ∧ bp - 1 ≤ st.size then
          let pc' := (st.getD (bp + np) .nil).toNat
          let r := st.getD (st.size - 1 - 0) .nil
          k h ((st.shrink (bp - 1)).push r) c.is c.ks cs pc' bp' hp c.np .run prims
            ⟨(shrink_safe inv.a _).push (inv.a.getD _), fun _ hx => child_safe (inv.a.getD _) e (.inl hx),
              fun _ hx => child_safe (inv.a.getD _) e (.inr hx)⟩
        else cold .ret
      | _ => cold .ret
    | .op2 .cons =>
      let a := st.getD (st.size - 2) .nil
      let b := st.getD (st.size - 1) .nil
      let v := h.next
      let i := st.size - 2
      have hc : ∀ c, (Obj.cons a b).child c → h.Safe c := by
        rintro c (rfl | rfl); exacts [inv.a.getD _, inv.a.getD _]
      k (h.alloc (.cons a b) hc) (st.pop.setIfInBounds i v) is ks caps (pc + 1) bp hp np .run prims
        (have i := inv.mono (alloc_ext h _ hc).le
         ⟨i.a.pop.set _ (alloc_safe h _ hc rfl), i.b, i.c⟩)
    | .slide n =>
      let r := st.getD (st.size - 1 - 0) .nil
      let j := st.size - 1 - n
      k h ((st.shrink j).push r) is ks caps (pc + 1) bp hp np .run prims
        ⟨(shrink_safe inv.a _).push (inv.a.getD _), inv.b, inv.c⟩
    | .dup =>
      let v := st.getD (st.size - 1 - 0) .nil
      k h (st.push v) is ks caps (pc + 1) bp hp np .run prims ⟨inv.a.push (inv.a.getD _), inv.b, inv.c⟩
    | .jnilKeep t =>
      if (st.getD (st.size - 1 - 0) .nil).isNil then k h st is ks caps t bp hp np .run prims inv
      else k h st.pop is ks caps (pc + 1) bp hp np .run prims ⟨inv.a.pop, inv.b, inv.c⟩
    | .jnnKeep t =>
      if (st.getD (st.size - 1 - 0) .nil).isNil then
        k h st.pop is ks caps (pc + 1) bp hp np .run prims ⟨inv.a.pop, inv.b, inv.c⟩
      else k h st is ks caps t bp hp np .run prims inv
    | .locBox i =>
      match e : h.get (st.getD (bp + i) .nil) with
      | .cons x _ => k h (st.push x) is ks caps (pc + 1) bp hp np .run prims
          ⟨inv.a.push (child_safe (inv.a.getD _) e (.inl rfl)), inv.b, inv.c⟩
      | _ => cold (.locBox i)
    | .capBox i =>
      match e : h.get (caps.getD i .nil) with
      | .cons x _ => k h (st.push x) is ks caps (pc + 1) bp hp np .run prims
          ⟨inv.a.push (child_safe (inv.c.getD _) e (.inl rfl)), inv.b, inv.c⟩
      | _ => cold (.capBox i)
    | .storeLoc i =>
      let v := st.getD (st.size - 1 - 0) .nil
      k h (st.setIfInBounds (bp + i) v).pop is ks caps (pc + 1) bp hp np .run prims
        ⟨(inv.a.set _ (inv.a.getD _)).pop, inv.b, inv.c⟩
    | .locLoc2 i j o =>
      let a := st.getD (bp + i) .nil
      let b := st.getD (bp + j) .nil
      if bp + j < st.size then
        match e : val2 o a b with
        | some v => k h (st.push v) is ks caps (pc + 1) bp hp np .run prims
            ⟨inv.a.push (val2_safe e), inv.b, inv.c⟩
        | none => cold (.locLoc2 i j o)
      else cold (.locLoc2 i j o)
    | .op2 o =>
      let a := st.getD (st.size - 1 - 1) .nil
      let b := st.getD (st.size - 1 - 0) .nil
      match e : val2 o a b with
      | some v =>
        let i := st.size - 2
        k h (st.pop.setIfInBounds i v) is ks caps (pc + 1) bp hp np .run prims
          ⟨inv.a.pop.set _ (val2_safe e), inv.b, inv.c⟩
      | none => cold (.op2 o)
    | i => cold i

theorem dispatch_eq (k : Regs α) (h st is ks caps pc bp hp np prims inv i) :
    dispatch k h st is ks caps pc bp hp np prims inv i =
      (exec ⟨h, st, is, ks, caps, pc + 1, bp, hp, np, .run, prims, inv⟩ i).with_ k := by
  cases i with
  | jnil t => simp only [dispatch, exec, peek]; split <;> rename_i c <;> simp only [c, ↓reduceIte] <;> rfl
  | jnn t => simp only [dispatch, exec, peek]; split <;> rename_i c <;> simp only [c, ↓reduceIte] <;> rfl
  | jlocNil i t => simp only [dispatch, exec, loc]; split <;> rename_i c <;> simp only [c, ↓reduceIte] <;> rfl
  | gref i =>
    simp only [dispatch]
    split
    · rename_i e
      split
      · rfl
      · rename_i al
        split
        · rfl
        · rename_i ne
          simp only [exec, M.k]
          split
          · rename_i e'
            rw [e] at e'; cases e'
            simp only [al, Bool.false_eq_true, ↓reduceIte, varRef]
            split
            · rename_i e2
              rw [e] at e2; cases e2
              simp only [ne]; rfl
            · rename_i x; exact absurd e (x _ _ _ _ _)
          · rename_i x; exact absurd e (x _ _ _ _ _)
    · rfl
  | locConst2 i c o =>
    simp only [dispatch]
    split
    · rename_i v e
      let m : M := ⟨h, st, is, ks, caps, pc + 1, bp, hp, np, .run, prims, inv⟩
      show _ = (((m.locI i).constI c).doOp2 o).with_ k
      have p1 : ((m.locI i).constI c).peek 1 = st.getD (bp + i) .nil := peek1 st _ _
      have p0 : ((m.locI i).constI c).peek 0 = ks.getD c .nil := peek0 st _ _
      unfold doOp2
      split
      · rename_i v' e'
        rw [p1, p0, e] at e'; cases e'
        have q := push_push_op st (st.getD (bp + i) .nil) (ks.getD c .nil) v
        simp only [with_, top2, constI, locI, push, m, loc, M.k]
        congr 1; exact q.symm
      · rename_i e'; rw [p1, p0, e] at e'; cases e'
    · rfl
  | locLoc2 i j o =>
    simp only [dispatch]
    split
    · rename_i q
      split
      · rename_i v e
        let m : M := ⟨h, st, is, ks, caps, pc + 1, bp, hp, np, .run, prims, inv⟩
        show _ = (((m.locI i).locI j).doOp2 o).with_ k
        have r : (st.push (st.getD (bp + i) .nil)).getD (bp + j) .nil = st.getD (bp + j) .nil := push_getD st _ _ q
        have p1 : ((m.locI i).locI j).peek 1 = st.getD (bp + i) .nil := peek1 st _ _
        have p0 : ((m.locI i).locI j).peek 0 = st.getD (bp + j) .nil := (peek0 st _ _).trans r
        unfold doOp2
        split
        · rename_i v' e'
          rw [p1, p0, e] at e'; cases e'
          have q := push_push_op st (st.getD (bp + i) .nil) ((st.push (st.getD (bp + i) .nil)).getD (bp + j) .nil) v
          simp only [with_, top2, locI, push, m, loc]
          congr 1; exact q.symm
        · rename_i e'; rw [p1, p0, e] at e'; cases e'
      · rfl
    · rfl
  | jnilKeep t => simp only [dispatch, exec, peek]; split <;> rename_i c <;> simp only [c, ↓reduceIte] <;> rfl
  | jnnKeep t => simp only [dispatch, exec, peek]; split <;> rename_i c <;> simp only [c, ↓reduceIte] <;> rfl
  | locBox i =>
    simp only [dispatch]
    split
    · rename_i e
      simp only [exec, readBox]
      split
      · rename_i e'; have e' := e.symm.trans e'; cases e'; rfl
      · rename_i x; exact absurd e (x _ _)
    · rfl
  | capBox i =>
    simp only [dispatch]
    split
    · rename_i e
      simp only [exec, readBox]
      split
      · rename_i e'; have e' := e.symm.trans e'; cases e'; rfl
      · rename_i x; exact absurd e (x _ _)
    · rfl
  | locOp1 i o =>
    simp only [dispatch]
    split
    · rename_i v e
      let m : M := ⟨h, st, is, ks, caps, pc + 1, bp, hp, np, .run, prims, inv⟩
      show _ = ((m.locI i).doOp1 o).with_ k
      have p0 : (m.locI i).peek 0 = st.getD (bp + i) .nil := by
        simp [peek, locI, push, m, loc]
      unfold doOp1
      split
      · rename_i v' e'
        rw [p0] at e'; have e' := e.symm.trans e'; cases e'
        have q := push_op st (st.getD (bp + i) .nil) v
        simp only [with_, top, put, locI, push, m, loc]
        congr 1; exact q.symm
      · rename_i e'; rw [p0] at e'; have e' := e.symm.trans e'; cases e'
    · rfl
  | op1 o =>
    simp only [dispatch]
    split
    · rename_i v e
      simp only [exec, doOp1]
      split
      · rename_i v' e'; have e' := e.symm.trans e'; cases e'; rfl
      · rename_i e'; have e' := e.symm.trans e'; cases e'
    · rfl
  | call n =>
    simp only [dispatch]
    split
    · rename_i g _ _ e
      split
      · rename_i c cs e'
        split
        · rename_i q
          obtain ⟨rfl, q2, q3, q4, q5⟩ := q
          exact call_eq k h st is ks caps pc bp hp np prims inv e e' q2 q3 q4 q5
        · rfl
      · rfl
    · rfl
  | ret =>
    simp only [dispatch]
    split
    · rename_i c cs e
      split
      · rename_i q
        let m : M := ⟨h, st, is, ks, caps, pc + 1, bp, hp, np, .run, prims, inv⟩
        show _ = (((((m.cut (m.bp - 1)).push (m.peek 0) (m.peek_safe 0)).load (m.loc (m.np + 1)).toNat).jump
          (m.loc m.np).toNat)).with_ k
        have f := ret_fun st (m.peek 0) (bp - 1) _ q.1 q.2
        rw [load_eq _ _ (c := c) (caps := cs) (by
          show h.get (((st.shrink (bp - 1)).push (m.peek 0)).getD _ .nil) = _
          exact (congrArg h.get f).trans e)]
        rfl
      · rfl
    · rfl
  | op2 o =>
    cases o with
    | cons => rfl
    | _ =>
      simp only [dispatch]
      split
      · rename_i v e
        simp only [exec, doOp2]
        split
        · rename_i v' e'; have e' := e.symm.trans e'; cases e'; rfl
        · rename_i e'; have e' := e.symm.trans e'; cases e'
      · rfl
  | _ => rfl

/-- About to call a function that may be worth evaluating with a table. -/
@[inline] def wants (h : Heap) (st : Array Val) (is : Array Instr) (pc : Nat) : Bool :=
  match is.getD pc .halt with
  | .call n => match h.get (st.getD (st.size - 1 - n) .nil) with
    | .sym _ _ g _ _ => match h.get g with | .clos c _ => c.hint | _ => false
    | _ => false
  | _ => false

/-- `loop`, but it can pause: with `stop` where `wants` says so, with `tr` (tracing) when the
collector is due.  It also returns how many of the `n` instructions are left. -/
def loopP (stop tr : Bool) : Nat → M → M × Nat
  | 0, m => (m, 0)
  | n + 1, m => match m.status with
    | .run =>
      if (stop && wants m.h m.st m.is m.pc) || (tr && !decide (m.h.1.debt < m.h.1.slice)) then (m, n + 1)
      else loopP stop tr n m.gc.step
    | _ => (m, n + 1)

/-- Pausing changes nothing: what is left to do is what the plain loop would still do. -/
theorem loopP_loop (stop tr : Bool) (n : Nat) (m : M) : ∃ k, ∀ j, loop (k + j) m = loop j (loopP stop tr n m).1 := by
  induction n generalizing m with
  | zero => exact ⟨0, fun j => by rw [Nat.zero_add]; rfl⟩
  | succ n ih =>
    unfold loopP
    split
    · rename_i r
      split
      · exact ⟨0, fun j => by rw [Nat.zero_add]⟩
      · obtain ⟨k, h⟩ := ih m.gc.step
        refine ⟨k + 1, fun j => ?_⟩
        rw [show k + 1 + j = (k + j) + 1 by omega, loop, r]; exact h j
    · exact ⟨0, fun j => by rw [Nat.zero_add]⟩

def loopF (stop tr : Bool) : Nat → Regs (M × Nat)
  | 0, h, st, is, ks, caps, pc, bp, hp, np, status, prims, inv =>
    (⟨h, st, is, ks, caps, pc, bp, hp, np, status, prims, inv⟩, 0)
  | n + 1, h, st, is, ks, caps, pc, bp, hp, np, status, prims, inv =>
    match status with
    | .run =>
      if stop && wants h st is pc then (⟨h, st, is, ks, caps, pc, bp, hp, np, .run, prims, inv⟩, n + 1)
      else if h.1.debt < h.1.slice then
        dispatch (loopF stop tr n) h st is ks caps pc bp hp np prims inv (is.getD pc .halt)
      else if tr then (⟨h, st, is, ks, caps, pc, bp, hp, np, .run, prims, inv⟩, n + 1)
      else (gcStep ⟨h, st, is, ks, caps, pc, bp, hp, np, .run, prims, inv⟩).with_ (loopF stop tr n)
    | s => (⟨h, st, is, ks, caps, pc, bp, hp, np, s, prims, inv⟩, n + 1)

theorem loopF_eq (stop tr : Bool) (n : Nat) (m : M) : m.with_ (loopF stop tr n) = loopP stop tr n m := by
  induction n generalizing m with
  | zero => obtain ⟨⟩ := m; rfl
  | succ n ih =>
    obtain ⟨h, st, is, ks, caps, pc, bp, hp, np, status, prims, inv⟩ := m
    cases status with
    | run =>
      simp only [with_, loopF, loopP]
      by_cases w : (stop && wants h st is pc) = true
      · simp only [w, ite_true, Bool.true_or]
      · have w : (stop && wants h st is pc) = false := by simpa using w
        by_cases c : h.1.debt < h.1.slice
        · simp only [w, c, decide_true, Bool.not_true, Bool.and_false, Bool.or_false, ite_true, Bool.false_eq_true, ite_false]
          rw [dispatch_eq, ih]; simp only [gc, c, ite_true]; rfl
        · cases tr with
          | true => simp only [w, c, decide_false, Bool.not_false, Bool.and_true, Bool.or_true, ite_true, Bool.false_eq_true, ite_false]
          | false =>
            simp only [w, c, Bool.false_and, Bool.or_false, Bool.false_eq_true, ite_false]
            exact ih _
    | _ => rfl

def loopP' (stop tr : Bool) (n : Nat) (m : M) : M × Nat := m.with_ (loopF stop tr n)

/-- The compiler replaces the plain loop by the fast one, on the strength of this theorem. -/
@[csimp] theorem loopP_eq : @loopP = @loopP' := by
  funext s t n m; exact (loopF_eq s t n m).symm

end M
