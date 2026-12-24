import Lemacs.Pure
/-!
# The machine computes what the expression says

From here on `h` is a heap in which the symbol `f` holds a function with the code `c`, and
`G` collects what stays the same while pure code runs: nothing in it allocates, so the
collector does not run either.
-/

open Heap
namespace Pure

/-- The plain interpreter, started in `m`, arrives at `m'`. -/
def Reaches (m m' : M) : Prop := ∃ k, ∀ n, M.loop (k + n) m = M.loop n m'

theorem Reaches.refl (m : M) : Reaches m m := ⟨0, fun n => by rw [Nat.zero_add]⟩
theorem Reaches.trans {a b c : M} : Reaches a b → Reaches b c → Reaches a c
  | ⟨i, h⟩, ⟨j, g⟩ => ⟨i + j, fun n => by rw [Nat.add_assoc, h, g]⟩

theorem Reaches.to {m a b : M} (r : Reaches m a) (h : a = b) : Reaches m b := h ▸ r

/-- One instruction, when the collector has nothing to do. -/
theorem Reaches.step {m : M} (r : m.status = .run) (d : m.h.1.debt < m.h.1.slice) {i : Instr}
    (hi : m.is.getD m.pc .halt = i) : Reaches m (({ m with pc := m.pc + 1 } : M).exec i) := by
  obtain ⟨h, st, is, ks, caps, pc, bp, hp, np, status, prims, inv⟩ := m
  cases r
  refine ⟨1, fun n => ?_⟩
  simp only at d hi
  rw [Nat.add_comm, M.loop]
  simp only [M.gc, d, ite_true, M.step, hi]

/-- What does not change while pure code runs. -/
structure G where
  h : Heap
  c : Code
  f : Val
  g : Val
  debt : h.1.debt < h.1.slice
  caps : Array Val
  isSym : ∃ n v p fl, h.get f = .sym n v g p fl
  isFun : h.get g = .clos c caps
  noOpt : c.opt = 0
  noRest : c.rest = false

/-- A frame of the function in which the parameters hold `env`. -/
structure Frame (G : G) (m : M) (env : List Int) : Prop where
  h : m.h = G.h
  is : m.is = G.c.is
  ks : m.ks = G.c.ks
  np : m.np = G.c.req
  run : m.status = .run
  len : env.length = G.c.req
  bp : 1 ≤ m.bp
  args : ∀ i (hi : i < env.length), m.bp + i < m.st.size ∧ m.st.getD (m.bp + i) .nil = .ofInt env[i]
  below : m.bp - 1 < m.st.size
  fn : m.h.get (m.st.getD (m.bp - 1) .nil) = .clos G.c m.caps

theorem getD_push_lt {a : Array Val} {v : Val} {i : Nat} (h : i < a.size) :
    (a.push v).getD i .nil = a.getD i .nil := M.push_getD a v i h

/-- The machine with a value more on the stack, at `pc`. -/
abbrev up (m : M) (v : Val) (hv : m.h.Safe v) (pc : Nat) : M := (m.push v hv).jump pc

theorem Frame.push {G : G} {m : M} {env} (F : Frame G m env) (v hv pc) : Frame G (up m v hv pc) env where
  h := F.h
  is := F.is
  ks := F.ks
  np := F.np
  run := F.run
  len := F.len
  bp := F.bp
  args i hi := by
    have := F.args i hi
    refine ⟨?_, ?_⟩
    · show _ < (m.st.push v).size; rw [Array.size_push]; exact Nat.lt_succ_of_lt this.1
    · show (m.st.push v).getD _ _ = _; exact (getD_push_lt this.1).trans this.2
  below := by show _ < (m.st.push v).size; rw [Array.size_push]; exact Nat.lt_succ_of_lt F.below
  fn := by show m.h.get ((m.st.push v).getD _ _) = _; exact (congrArg m.h.get (getD_push_lt F.below)).trans F.fn

/-! ## Code that computes an expression -/


mutual
/-- The code from `pc` up to `pc'` pushes the value of `p`. -/
inductive At (c : Code) (f : Val) : P → Nat → Nat → Prop
  | lit {n k pc} : c.is.getD pc .halt = .const k → c.ks.getD k .nil = .ofInt n → At c f (.lit n) pc (pc + 1)
  | arg {i pc} : c.is.getD pc .halt = .loc i → i < c.req → At c f (.arg i) pc (pc + 1)
  | bin {o a b pc pc'} : Two c f o.op a b pc pc' → At c f (.bin o a b) pc pc'
  | inc {a pc q} : At c f a pc q → c.is.getD q .halt = .op1 .add1 → At c f (.bin .add a (.lit 1)) pc (q + 1)
  | dec {a pc q} : At c f a pc q → c.is.getD q .halt = .op1 .sub1 → At c f (.bin .sub a (.lit 1)) pc (q + 1)
  | locInc {i pc} : c.is.getD pc .halt = .locOp1 i .add1 → i < c.req → At c f (.bin .add (.arg i) (.lit 1)) pc (pc + 1)
  | locDec {i pc} : c.is.getD pc .halt = .locOp1 i .sub1 → i < c.req → At c f (.bin .sub (.arg i) (.lit 1)) pc (pc + 1)
  | ite {o a b t e pc q r s} : Two c f o.op a b pc q → c.is.getD q .halt = .jnil (r + 1) → At c f t (q + 1) r →
      c.is.getD r .halt = .jmp s → At c f e (r + 1) s → At c f (.ite o a b t e) pc s
  | self {as k pc q} : c.is.getD pc .halt = .const k → c.ks.getD k .nil = f → Ats c f as (pc + 1) q →
      c.is.getD q .halt = .call c.req → as.length = c.req → At c f (.self as) pc (q + 1)
/-- The code from `pc` up to `pc'` applies `o` to the values of `a` and `b`. -/
inductive Two (c : Code) (f : Val) : Op2 → P → P → Nat → Nat → Prop
  | stack {o a b pc q r} : At c f a pc q → At c f b q r → c.is.getD r .halt = .op2 o → Two c f o a b pc (r + 1)
  | locConst {o i k n pc} : c.is.getD pc .halt = .locConst2 i k o → i < c.req → c.ks.getD k .nil = .ofInt n →
      Two c f o (.arg i) (.lit n) pc (pc + 1)
  | locLoc {o i j pc} : c.is.getD pc .halt = .locLoc2 i j o → i < c.req → j < c.req → Two c f o (.arg i) (.arg j) pc (pc + 1)
inductive Ats (c : Code) (f : Val) : Ps → Nat → Nat → Prop
  | nil {pc} : Ats c f .nil pc pc
  | cons {a as pc q r} : At c f a pc q → Ats c f as q r → Ats c f (.cons a as) pc r
end

mutual
theorem At.le {c f} : ∀ {p pc pc'}, At c f p pc pc' → pc < pc'
  | _, _, _, .lit .. | _, _, _, .arg .. | _, _, _, .locInc .. | _, _, _, .locDec .. => Nat.lt_succ_self _
  | _, _, _, .bin h => h.le
  | _, _, _, .inc h _ | _, _, _, .dec h _ => Nat.lt_succ_of_lt h.le
  | _, _, _, .ite h _ ht _ he => by have := h.le; have := ht.le; have := he.le; omega
  | _, _, _, .self _ _ h _ _ => by have := h.le; omega
theorem Two.le {c f} : ∀ {o a b pc pc'}, Two c f o a b pc pc' → pc < pc'
  | _, _, _, _, _, .stack ha hb _ => by have := ha.le; have := hb.le; omega
  | _, _, _, _, _, .locConst .. | _, _, _, _, _, .locLoc .. => Nat.lt_succ_self _
theorem Ats.le {c f} : ∀ {as pc pc'}, Ats c f as pc pc' → pc ≤ pc'
  | _, _, _, .nil => Nat.le_refl _
  | _, _, _, .cons ha has => by have := ha.le; have := has.le; omega
end

/-! ## Operations on integers -/

theorem ofInt_isInt (n : Int) : (Val.ofInt n).isInt = true := by simp
theorem eq_ofInt {v : Val} {n : Int} (h : v.isInt = true ∧ v.toInt = n) : v = .ofInt n := by
  rw [← Val.ofInt_toInt h.1, h.2]

theorem val2_bin (o : Bin) (x y : Int) : M.val2 o.op (.ofInt x) (.ofInt y) = some (.ofInt (o.ev x y)) := by
  cases o <;> simp only [Bin.op, M.val2, ofInt_isInt, Bool.and_self, ite_true, Bin.ev, Option.some.injEq]
  · exact eq_ofInt (by have := (Val.add (.ofInt x) (.ofInt y)).2; simpa using this)
  · exact eq_ofInt (by have := (Val.sub (.ofInt x) (.ofInt y)).2; simpa using this)
  · exact eq_ofInt (by have := (Val.mul (.ofInt x) (.ofInt y)).2; simpa using this)

theorem ofInt_beq (x y : Int) : (Val.ofInt x == Val.ofInt y) = decide (x = y) := by
  by_cases h : x = y
  · subst h; simp
  · have : Val.ofInt x ≠ Val.ofInt y := fun e => h (by have := congrArg Val.toInt e; simpa using this)
    simp [h, this]

theorem val2_cmp (o : Cmp) (x y : Int) : M.val2 o.op (.ofInt x) (.ofInt y) = some (.ofBool (o.ev x y)) := by
  have l := (Val.lt (.ofInt x) (.ofInt y)).2
  have g := (Val.lt (.ofInt y) (.ofInt x)).2
  simp only [Val.toInt_ofInt] at l g
  cases o <;> simp only [Cmp.op, M.val2, ofInt_isInt, Bool.and_self, ite_true, Cmp.ev, l, g, ofInt_beq]

theorem val1_inc (h : Heap) (x : Int) : M.val1 h .add1 (.ofInt x) = some (.ofInt (x + 1)) := by
  simp only [M.val1, ofInt_isInt, ite_true, Option.some.injEq]
  exact eq_ofInt (by
    have := (Val.add (.ofInt x) (.ofInt 1)).2
    simp only [Val.toInt_ofInt] at this; exact this)
theorem val1_dec (h : Heap) (x : Int) : M.val1 h .sub1 (.ofInt x) = some (.ofInt (x - 1)) := by
  simp only [M.val1, ofInt_isInt, ite_true, Option.some.injEq]
  exact eq_ofInt (by
    have := (Val.sub (.ofInt x) (.ofInt 1)).2
    simp only [Val.toInt_ofInt] at this; exact this)

/-- Two values on top become the result of the operation. -/
theorem op2_step (m : M) (a b v : Val) (ha hb) (o : Op2) (e : M.val2 o a b = some v) :
    ((m.push a ha).push b hb).doOp2 o = m.push v (M.val2_safe e) := by
  have p1 : ((m.push a ha).push b hb).peek 1 = a := M.peek1 m.st a b
  have p0 : ((m.push a ha).push b hb).peek 0 = b := M.peek0 m.st a b
  unfold M.doOp2
  split
  · rename_i v' e'
    rw [p1, p0, e] at e'; cases e'
    have q := M.push_push_op m.st a b v
    simp only [M.top2, M.push]
    congr 1
  · rename_i e'; rw [p1, p0, e] at e'; cases e'

theorem op1_step (m : M) (a v : Val) (ha) (o : Op1) (e : M.val1 m.h o a = some v) (hv) :
    (m.push a ha).doOp1 o = m.push v hv := by
  have p0 : (m.push a ha).peek 0 = a := by simp [M.peek, M.push]
  unfold M.doOp1
  split
  · rename_i v' e'
    rw [p0] at e'; have e' := e.symm.trans e'; cases e'
    have q := M.push_op m.st a v
    simp only [M.top, M.put, M.push]
    congr 1
  · rename_i e'; rw [p0] at e'; have e' := e.symm.trans e'; cases e'

theorem up_congr {m : M} {a v : Val} (h : a = v) (ha hv pc) : up m a ha pc = up m v hv pc := by subst h; rfl

theorem Frame.jump {G : G} {m : M} {env} (F : Frame G m env) (pc) : Frame G (m.jump pc) env :=
  ⟨F.h, F.is, F.ks, F.np, F.run, F.len, F.bp, F.args, F.below, F.fn⟩

theorem Frame.loc {G : G} {m : M} {env} (F : Frame G m env) {i : Nat} (hlt : i < G.c.req) {x : Int}
    (h : env[i]? = some x) : m.loc i = .ofInt x := by
  have lt : i < env.length := by rw [F.len]; exact hlt
  rw [List.getElem?_eq_getElem lt] at h; cases h
  exact (F.args i lt).2

/-- One instruction in a frame. -/
theorem Frame.step {G : G} {m : M} {env} (F : Frame G m env) (i : Instr) (hi : G.c.is.getD m.pc .halt = i) :
    Reaches m ((m.jump (m.pc + 1)).exec i) :=
  Reaches.step F.run (by rw [F.h]; exact G.debt) (by rw [F.is]; exact hi)

/-! ## The correctness of code -/

def ints (l : List Int) : Array Val := (l.map Val.ofInt).toArray
theorem ints_safe (h : Heap) (l) : h.AllSafe (ints l) := by
  intro v hv
  simp only [ints, List.mem_toArray, List.mem_map] at hv
  obtain ⟨n, _, rfl⟩ := hv; exact h.safe_ofInt n

/-- The machine `m` with more integers on the stack, at `pc`. -/
def ups (m : M) (l : List Int) (pc : Nat) : M :=
  { m with st := m.st ++ ints l, pc := pc, inv := ⟨m.inv.a.append (ints_safe _ l), m.inv.b, m.inv.c⟩ }

theorem ups_nil (m : M) : ups m [] m.pc = m := by
  simp [ups, ints]
theorem ups_cons (m : M) (x l q pc) : ups (up m (.ofInt x) (m.h.safe_ofInt x) q) l pc = ups m (x :: l) pc := by
  simp only [ups, up, M.push, M.jump, ints, List.map_cons]
  congr 1
  apply Array.ext'; simp

/-- Back in the caller, whose stack was `s`, with the result. -/
def back (m : M) (s : Array Val) (hs : m.h.AllSafe s) (v : Int) : M :=
  ((({ m with st := s, inv := ⟨hs, m.inv.b, m.inv.c⟩ } : M).push (.ofInt v) (m.h.safe_ofInt v)).load m.bp).jump (m.pc + 1)

/-- In a frame of the function itself the registers of the caller are the ones already there. -/
theorem back_frame {G : G} {m : M} {env} (F : Frame G m env) (st' : Array Val) (hs') (v : Int) (pc) (hs) :
    back { m with st := st', pc := pc, inv := hs' } m.st hs v = up m (.ofInt v) (m.h.safe_ofInt v) (pc + 1) := by
  have e : m.h.get ((m.st.push (.ofInt v)).getD (m.bp - 1) .nil) = .clos G.c m.caps :=
    (congrArg m.h.get (getD_push_lt F.below)).trans F.fn
  simp only [back]
  rw [M.load_eq _ m.bp (c := G.c) (caps := m.caps) e]
  simp only [up, M.push, M.jump, ← F.is, ← F.ks, Code.np, G.noOpt, G.noRest]
  simp only [← F.np]
  rfl

/-- A call of the function, at the instruction `call`, returns what `fn` says. -/
def CallOK (G : G) (body : P) (L n : Nat) : Prop :=
  ∀ (m : M) (s : Array Val) (hs : m.h.AllSafe s) (l : List Int) (v : Int),
    m.h = G.h → m.status = .run → m.is.getD m.pc .halt = .call G.c.req → m.st = s.push G.f ++ ints l →
    l.length = G.c.req → (∃ c cs, m.bp - 1 < s.size ∧ m.h.get (s.getD (m.bp - 1) .nil) = .clos c cs) → m.st.size + n * (L + 2) ≤ M.maxStack → fn body n l = some v →
    Reaches m (back m s hs v)

theorem Ats.length_le {c f} : ∀ {as pc pc'}, Ats c f as pc pc' → as.length + pc ≤ pc'
  | _, _, _, .nil => by simp [Ps.length]
  | _, _, _, .cons ha has => by have := ha.le; have := has.length_le; simp only [Ps.length]; omega
theorem Ps.ev_length {f env} : ∀ {as : Ps} {l}, as.ev f env = some l → l.length = as.length
  | .nil, _, e => by cases e; rfl
  | .cons a as, l, e => by
    simp only [Ps.ev, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
    obtain ⟨x, _, y, hy, rfl⟩ := e
    simp only [List.length_cons, Ps.length, Ps.ev_length hy]

theorem size_up (m : M) (v hv pc) : (up m v hv pc).st.size = m.st.size + 1 := Array.size_push ..

theorem peek_up (m : M) (v hv pc) : (up m v hv pc).peek 0 = v := by simp [M.peek, up, M.push, M.jump]
theorem pop_up (m : M) (v hv pc) : (up m v hv pc).pop = m.jump pc := by
  simp only [M.pop, up, M.push, M.jump, Array.pop_push]

theorem Frame.jnil {G : G} {m : M} {env} (F : Frame G m env) (b : Bool) (q : Nat) {t : Nat}
    (hj : G.c.is.getD q .halt = .jnil t) :
    Reaches (up m (.ofBool b) (m.h.safe_bool b) q) (m.jump (if b then q + 1 else t)) := by
  refine ((F.push (.ofBool b) (m.h.safe_bool b) q).step (.jnil t) hj).to ?_
  show (if ((up m (.ofBool b) (m.h.safe_bool b) (q + 1)).peek 0).isNil then
    (up m (.ofBool b) (m.h.safe_bool b) (q + 1)).pop.jump t else (up m (.ofBool b) (m.h.safe_bool b) (q + 1)).pop) = _
  rw [peek_up, pop_up]
  cases b <;> rfl

mutual
/-- Code with the shape of an expression pushes its value and changes nothing else. -/
theorem at_ok {G : G} {body : P} {L n : Nat} (H : CallOK G body L n) {env : List Int} :
    ∀ {p : P} {pc pc' : Nat}, At G.c G.f p pc pc' → ∀ {m : M}, Frame G m env → m.pc = pc →
      m.st.size + (pc' - pc) + n * (L + 2) ≤ M.maxStack → ∀ {v}, p.ev (fn body n) env = some v →
      Reaches m (up m (.ofInt v) (m.h.safe_ofInt v) pc')
  | .lit x, pc, _, .lit (k := k) hi hk, m, F, e, _, v, ev => by
    cases ev; subst e
    have a : m.k k = .ofInt x := by rw [M.k, F.ks]; exact hk
    exact (F.step (.const k) hi).to (up_congr a (m.k_safe k) _ (m.pc + 1))
  | .arg i, pc, _, .arg hi hlt, m, F, e, _, v, ev => by
    subst e
    exact (F.step (.loc i) hi).to (up_congr (F.loc hlt ev) (m.loc_safe i) _ (m.pc + 1))
  | .bin o a b, pc, pc', .bin t, m, F, e, room, v, ev => by
    simp only [P.ev, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at ev
    obtain ⟨x, hx, y, hy, rfl⟩ := ev
    exact two_ok H t F e room hx hy (val2_bin o x y)
  | .bin .add a (.lit 1), pc, _, .inc (q := q) ha hi, m, F, e, room, v, ev => by
    have := ha.le
    simp only [P.ev, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at ev
    obtain ⟨x, hx, y, rfl, rfl⟩ := ev
    refine (at_ok H ha F e (by omega) hx).trans ?_
    have r := (F.push (.ofInt x) (m.h.safe_ofInt x) q).step (.op1 .add1) hi
    exact r.to (op1_step (m.jump (q + 1)) (.ofInt x) (.ofInt (x + 1)) (m.h.safe_ofInt x) .add1 (val1_inc _ x) (m.h.safe_ofInt _))
  | .bin .sub a (.lit 1), pc, _, .dec (q := q) ha hi, m, F, e, room, v, ev => by
    have := ha.le
    simp only [P.ev, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at ev
    obtain ⟨x, hx, y, rfl, rfl⟩ := ev
    refine (at_ok H ha F e (by omega) hx).trans ?_
    have r := (F.push (.ofInt x) (m.h.safe_ofInt x) q).step (.op1 .sub1) hi
    exact r.to (op1_step (m.jump (q + 1)) (.ofInt x) (.ofInt (x - 1)) (m.h.safe_ofInt x) .sub1 (val1_dec _ x) (m.h.safe_ofInt _))
  | .bin .add (.arg i) (.lit 1), pc, _, .locInc hi hlt, m, F, e, _, v, ev => by
    simp only [P.ev, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at ev
    obtain ⟨x, hx, y, rfl, rfl⟩ := ev
    subst e
    have r := F.step (.locOp1 i .add1) hi
    exact r.to (op1_step (m.jump (m.pc + 1)) (m.loc i) (.ofInt (x + 1)) (m.loc_safe i) .add1
      (by rw [F.loc hlt hx]; exact val1_inc _ x) (m.h.safe_ofInt _))
  | .bin .sub (.arg i) (.lit 1), pc, _, .locDec hi hlt, m, F, e, _, v, ev => by
    simp only [P.ev, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at ev
    obtain ⟨x, hx, y, rfl, rfl⟩ := ev
    subst e
    have r := F.step (.locOp1 i .sub1) hi
    exact r.to (op1_step (m.jump (m.pc + 1)) (m.loc i) (.ofInt (x - 1)) (m.loc_safe i) .sub1
      (by rw [F.loc hlt hx]; exact val1_dec _ x) (m.h.safe_ofInt _))
  | .ite o a b t e', pc, s, .ite (q := q) (r := r) hc hj ht hm he, m, F, e, room, v, ev => by
    have l1 := hc.le; have l2 := ht.le; have l3 := he.le
    simp only [P.ev, Option.bind_eq_bind, Option.bind_eq_some_iff] at ev
    obtain ⟨x, hx, y, hy, ev⟩ := ev
    refine (two_ok H hc F e (by omega) hx hy (val2_cmp o x y)).trans ?_
    have r1 := F.jnil (o.ev x y) q hj
    by_cases b' : o.ev x y = true
    · rw [ite_eq_left b'] at ev
      refine (r1.to (congrArg m.jump (ite_eq_left b'))).trans
        ((at_ok H ht (F.jump (q + 1)) rfl (by show m.st.size + _ + _ ≤ _; omega) ev).trans ?_)
      exact (F.push (.ofInt v) (m.h.safe_ofInt v) r).step (.jmp s) hm
    · rw [ite_eq_right b'] at ev
      exact (r1.to (congrArg m.jump (ite_eq_right b'))).trans
        (at_ok H he (F.jump (r + 1)) rfl (by show m.st.size + _ + _ ≤ _; omega) ev)
  | .self as, pc, _, .self (k := k) (q := q) hi hk ha hc hn, m, F, e, room, v, ev => by
    have l1 := ha.le; have l2 := ha.length_le
    simp only [P.ev, Option.bind_eq_bind, Option.bind_eq_some_iff] at ev
    obtain ⟨l, hl, ev⟩ := ev
    have ln := Ps.ev_length hl
    subst e
    have a : m.k k = G.f := by rw [M.k, F.ks]; exact hk
    have sf : m.h.Safe G.f := a ▸ m.k_safe k
    refine ((F.step (.const k) hi).to (up_congr a (m.k_safe k) sf (m.pc + 1))).trans ?_
    refine (ats_ok H ha (F.push G.f sf (m.pc + 1)) rfl (by rw [size_up]; omega) hl).trans ?_
    have hs : m.h.AllSafe m.st := m.inv.a
    have r := H (ups (up m G.f sf (m.pc + 1)) l q) m.st hs l v F.h F.run
      (by show m.is.getD q .halt = _; rw [F.is]; exact hc) rfl (ln.trans hn) ⟨_, _, F.below, F.fn⟩
      (by show (m.st.push G.f ++ ints l).size + _ ≤ _
          simp only [Array.size_append, Array.size_push, ints, List.size_toArray, List.length_map]; omega) ev
    exact r.to (back_frame F _ _ v q hs)
termination_by p => 2 * sizeOf p
theorem two_ok {G : G} {body : P} {L n : Nat} (H : CallOK G body L n) {env : List Int} :
    ∀ {o : Op2} {a b : P} {pc pc' : Nat}, Two G.c G.f o a b pc pc' → ∀ {m : M}, Frame G m env → m.pc = pc →
      m.st.size + (pc' - pc) + n * (L + 2) ≤ M.maxStack → ∀ {x y v}, a.ev (fn body n) env = some x →
      b.ev (fn body n) env = some y → (hv : M.val2 o (.ofInt x) (.ofInt y) = some v) →
      Reaches m (up m v (M.val2_safe hv) pc')
  | o, a, b, pc, _, .stack (q := q) (r := r) ha hb hi, m, F, e, room, x, y, v, hx, hy, hv => by
    have l1 := ha.le; have l2 := hb.le
    have F1 := F.push (.ofInt x) (m.h.safe_ofInt x) q
    refine (at_ok H ha F e (by omega) hx).trans ((at_ok H hb F1 rfl (by rw [size_up]; omega) hy).trans ?_)
    have r' := (F1.push (.ofInt y) (m.h.safe_ofInt y) r).step (.op2 o) hi
    exact r'.to (op2_step (m.jump (r + 1)) (.ofInt x) (.ofInt y) v (m.h.safe_ofInt x) (m.h.safe_ofInt y) o hv)
  | o, .arg i, .lit z, pc, _, .locConst (k := k) hi hlt hk, m, F, e, _, x, y, v, hx, hy, hv => by
    subst e; cases hy
    have r := F.step (.locConst2 i k o) hi
    have a1 := F.loc hlt hx
    have a2 : m.k k = .ofInt z := by rw [M.k, F.ks]; exact hk
    exact r.to (op2_step (m.jump (m.pc + 1)) (m.loc i) (m.k k) v (m.loc_safe i) (m.k_safe k) o (by rw [a1, a2]; exact hv))
  | o, .arg i, .arg j, pc, _, .locLoc hi h1 h2, m, F, e, _, x, y, v, hx, hy, hv => by
    subst e
    have r := F.step (.locLoc2 i j o) hi
    have a1 := F.loc h1 hx
    have F1 := F.push (m.loc i) (m.loc_safe i) (m.pc + 1)
    have a2 : (up m (m.loc i) (m.loc_safe i) (m.pc + 1)).loc j = .ofInt y := F1.loc h2 hy
    exact r.to (op2_step (m.jump (m.pc + 1)) (m.loc i) _ v (m.loc_safe i) ((up m (m.loc i) (m.loc_safe i) (m.pc + 1)).loc_safe j) o
      (by rw [a2, a1]; exact hv))
termination_by _ a b => 2 * (sizeOf a + sizeOf b) + 1
theorem ats_ok {G : G} {body : P} {L n : Nat} (H : CallOK G body L n) {env : List Int} :
    ∀ {as : Ps} {pc pc' : Nat}, Ats G.c G.f as pc pc' → ∀ {m : M}, Frame G m env → m.pc = pc →
      m.st.size + (pc' - pc) + n * (L + 2) ≤ M.maxStack → ∀ {l}, as.ev (fn body n) env = some l →
      Reaches m (ups m l pc')
  | .nil, pc, _, .nil, m, F, e, _, l, ev => by
    cases ev; subst e; rw [ups_nil]; exact .refl m
  | .cons a as, pc, r, .cons (q := q) ha has, m, F, e, room, l, ev => by
    have l1 := ha.le; have l2 := has.le
    simp only [Ps.ev, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at ev
    obtain ⟨x, hx, y, hy, rfl⟩ := ev
    refine (at_ok H ha F e (by omega) hx).trans ?_
    have r' := ats_ok H has (F.push (.ofInt x) (m.h.safe_ofInt x) q) rfl (by rw [size_up]; omega) hy
    exact r'.to (ups_cons m x y q r)
termination_by as => 2 * sizeOf as
end

/-! ## Calls -/

theorem st_saved (s : Array Val) (f g a b v : Val) (l : List Int) :
    ((((((s.push f ++ ints l).setIfInBounds ((s.push f ++ ints l).size - 1 - l.length) g).push a).push b).push v).getD
      ((s.push f ++ ints l).size - l.length + l.length) .nil = a) ∧
    ((((((s.push f ++ ints l).setIfInBounds ((s.push f ++ ints l).size - 1 - l.length) g).push a).push b).push v).getD
      ((s.push f ++ ints l).size - l.length + (l.length + 1)) .nil = b) := by
  have z : l.length ≤ (s.push f ++ ints l).size := by simp [ints]; omega
  generalize hT : (s.push f ++ ints l).setIfInBounds ((s.push f ++ ints l).size - 1 - l.length) g = T
  have hz : T.size = (s.push f ++ ints l).size := by rw [← hT]; simp
  rw [← hz] at z ⊢
  rw [show T.size - l.length + l.length = T.size by omega, show T.size - l.length + (l.length + 1) = T.size + 1 by omega]
  constructor
  · rw [getD_push_lt (by simp; omega), getD_push_lt (by simp)]
    simp [Array.getD_eq_getD_getElem?]
  · rw [getD_push_lt (by simp), Array.getD_eq_getD_getElem?, show T.size + 1 = (T.push a).size by simp,
      Array.getElem?_push_size]; rfl

theorem mk_congr {h st is ks caps pc bp hp np status prims i st' pc' bp' i'} (e1 : st = st') (e2 : pc = pc') (e3 : bp = bp') :
    (⟨h, st, is, ks, caps, pc, bp, hp, np, status, prims, i⟩ : M) = ⟨h, st', is, ks, caps, pc', bp', hp, np, status, prims, i'⟩ := by
  subst e1 e2 e3; rfl

theorem toNat_ofNat (n : Nat) : (Val.ofNat n).toNat = n := by simp [Val.toNat, Val.ofNat]

theorem st_fun (s : Array Val) (f : Val) (l : List Int) :
    (s.push f ++ ints l).getD ((s.push f ++ ints l).size - 1 - l.length) .nil = f := by
  have e : (s.push f ++ ints l).size - 1 - l.length = s.size := by simp [ints]
  rw [e, Array.getD_eq_getD_getElem?, Array.getElem?_append]
  simp

theorem st_arg (s : Array Val) (f g a b : Val) (l : List Int) (i : Nat) (hi : i < l.length) :
    ((((s.push f ++ ints l).setIfInBounds ((s.push f ++ ints l).size - 1 - l.length) g).push a).push b).getD
      ((s.push f ++ ints l).size - l.length + i) .nil = .ofInt l[i] := by
  have e1 : (s.push f ++ ints l).size - 1 - l.length = s.size := by simp [ints]
  have e2 : (s.push f ++ ints l).size - l.length + i = s.size + 1 + i := by simp [ints]; omega
  have z : (s.push f ++ ints l).size = s.size + 1 + l.length := by simp [ints]; omega
  rw [e1, e2, M.push_getD _ _ _ (by simp [ints]; omega), M.push_getD _ _ _ (by simp [ints]; omega),
    Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds, Array.getElem?_append]
  simp [ints, hi, show ¬ s.size = s.size + 1 + i by omega, show ¬ s.size + 1 + i < s.size + 1 by omega]

theorem st_back (s : Array Val) (f g a b v : Val) (l : List Int) :
    ((((((s.push f ++ ints l).setIfInBounds ((s.push f ++ ints l).size - 1 - l.length) g).push a).push b).push v).shrink
      ((s.push f ++ ints l).size - l.length - 1)) = s := by
  have e1 : (s.push f ++ ints l).size - 1 - l.length = s.size := by simp [ints]
  have e2 : (s.push f ++ ints l).size - l.length - 1 = s.size := by simp [ints]; omega
  rw [e1, e2]
  apply Array.ext
  · simp [ints]
  · intro i h1 h2
    have ne : s.size ≠ i := by omega
    have n1 : i < s.size + 1 + l.length := by omega
    simp only [Array.getElem_shrink]
    rw [Array.getElem_push_lt (by simp [ints]; omega), Array.getElem_push_lt (by simp [ints]; omega),
      Array.getElem_push_lt (by simp [ints]; omega), Array.getElem_setIfInBounds_ne _ ne,
      Array.getElem_append_left (by simp; omega), Array.getElem_push_lt h2]
    simp [ints]; omega

/-- The function, called in any frame, computes `fn`. -/
theorem call_ok {G : G} {body : P} {L : Nat} (hb : At G.c G.f body 0 L) (hr : G.c.is.getD L .halt = .ret) :
    ∀ n, CallOK G body L n
  | 0 => fun _ _ _ _ _ _ _ _ _ _ _ _ e => nomatch e
  | n + 1 => fun m s hs l v eh run hi hst len ⟨c0, cs0, lt, hc0⟩ room ev => by
    obtain ⟨h, st, is, ks, caps, pc, bp, hp, np, status, prims, inv⟩ := m
    simp only at eh run hi hst room lt hc0
    subst eh run hst
    obtain ⟨n0, v0, p0, fl, sym⟩ := G.isSym
    -- Enter the function.
    have r1 := Reaches.step (m := ⟨G.h, s.push G.f ++ ints l, is, ks, caps, pc, bp, hp, np, .run, prims, inv⟩) rfl G.debt hi
    have e1 : G.h.get ((s.push G.f ++ ints l).getD ((s.push G.f ++ ints l).size - 1 - G.c.req) .nil) = .sym n0 v0 G.g p0 fl := by
      rw [← len, st_fun]; exact sym
    have z : (s.push G.f ++ ints l).size = s.size + 1 + G.c.req := by simp [ints, len]; omega
    have sg : G.h.Safe G.g := child_safe (inv.a.getD _) e1 (.inr (.inl rfl))
    have q5 : G.c.req < (s.push G.f ++ ints l).size := by simp [ints, len]; omega
    have i1 : Roots G.h ((((s.push G.f ++ ints l).setIfInBounds ((s.push G.f ++ ints l).size - 1 - G.c.req) G.g).push
        (.ofNat (pc + 1))).push (.ofNat bp)) G.c.ks G.caps :=
      ⟨((inv.a.set _ sg).push (G.h.safe_ofNat _)).push (G.h.safe_ofNat _),
        fun _ hx => child_safe sg G.isFun (.inl hx), fun _ hx => child_safe sg G.isFun (.inr hx)⟩
    have c := M.call_eq (fun h st is ks caps pc bp hp np status prims inv => (⟨h, st, is, ks, caps, pc, bp, hp, np, status, prims, inv⟩ : M))
      G.h (s.push G.f ++ ints l) is ks caps pc bp hp np prims inv e1 G.isFun G.noOpt G.noRest (by omega) q5 (i1 := i1)
    refine (r1.to c.symm).trans ?_
    -- Run its body.
    let m3 : M := ⟨G.h, _, G.c.is, G.c.ks, G.caps, 0, (s.push G.f ++ ints l).size - G.c.req, hp, G.c.req, .run, prims, i1⟩
    have sz : m3.st.size = (s.push G.f ++ ints l).size + 2 := by simp [m3]
    have F : Frame G m3 l :=
      { h := rfl, is := rfl, ks := rfl, np := rfl, run := rfl, len := len
        bp := by show 1 ≤ (s.push G.f ++ ints l).size - G.c.req; omega
        args := fun i hi => by
          refine ⟨by show (s.push G.f ++ ints l).size - G.c.req + i < _; omega, ?_⟩
          have := st_arg s G.f G.g (.ofNat (pc + 1)) (.ofNat bp) l i hi
          rw [len] at this; exact this
        below := by show (s.push G.f ++ ints l).size - G.c.req - 1 < _; omega
        fn := by
          have := M.frame_fun (s.push G.f ++ ints l) G.g (.ofNat (pc + 1)) (.ofNat bp) G.c.req q5
          exact (congrArg G.h.get this).trans G.isFun }
    have r2 := at_ok (call_ok hb hr n) hb F rfl (by
      have : (n + 1) * (L + 2) = n * (L + 2) + (L + 2) := by rw [Nat.add_mul, Nat.one_mul]
      omega) ev
    refine r2.trans ?_
    -- Return.
    refine ((F.push (.ofInt v) (G.h.safe_ofInt v) L).step .ret hr).to ?_
    have sv := st_saved s G.f G.g (.ofNat (pc + 1)) (.ofNat bp) (.ofInt v) l
    have sb := st_back s G.f G.g (.ofNat (pc + 1)) (.ofNat bp) (.ofInt v) l
    rw [len] at sv sb
    suffices goal : ∀ X, (up m3 (.ofInt v) (G.h.safe_ofInt v) L).jump (L + 1) = X →
        (((X.cut (X.bp - 1)).push (X.peek 0) (X.peek_safe 0)).load (X.loc (X.np + 1)).toNat).jump (X.loc X.np).toNat =
          back ⟨G.h, s.push G.f ++ ints l, is, ks, caps, pc, bp, hp, np, .run, prims, inv⟩ s hs v from goal _ rfl
    intro X hX
    have x1 : X.loc X.np = .ofNat (pc + 1) := by rw [← hX]; exact sv.1
    have x2 : X.loc (X.np + 1) = .ofNat bp := by rw [← hX]; exact sv.2
    have x3 : X.peek 0 = .ofInt v := by rw [← hX]; exact peek_up m3 (.ofInt v) (G.h.safe_ofInt v) (L + 1)
    have x4 : X.st.shrink (X.bp - 1) = s := by rw [← hX]; exact sb
    have x5 : X.h = G.h := by rw [← hX]; rfl
    have cl : G.h.get ((s.push (.ofInt v)).getD (bp - 1) .nil) = .clos c0 cs0 :=
      (congrArg G.h.get (getD_push_lt lt)).trans hc0
    rw [x1, x2, toNat_ofNat, toNat_ofNat, M.load_eq _ bp (c := c0) (caps := cs0) (by
      show X.h.get (((X.st.shrink (X.bp - 1)).push (X.peek 0)).getD _ .nil) = _
      rw [x3, x4, x5]; exact cl)]
    simp only [back]
    rw [M.load_eq _ bp (c := c0) (caps := cs0) cl]
    subst hX
    have pk : ((up m3 (.ofInt v) (G.h.safe_ofInt v) L).jump (L + 1)).peek 0 = .ofInt v :=
      peek_up m3 (.ofInt v) (G.h.safe_ofInt v) (L + 1)
    have st4 : ((((up m3 (.ofInt v) (G.h.safe_ofInt v) L).jump (L + 1)).st.shrink
        (((up m3 (.ofInt v) (G.h.safe_ofInt v) L).jump (L + 1)).bp - 1)).push
        (((up m3 (.ofInt v) (G.h.safe_ofInt v) L).jump (L + 1)).peek 0)) = s.push (.ofInt v) := by
      rw [pk]; exact congrArg (fun a => Array.push a (.ofInt v)) sb
    exact mk_congr st4 rfl rfl

end Pure
