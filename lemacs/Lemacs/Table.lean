import Lemacs.Skip
/-!
# Skipping calls

`parse` reads the code of a function back into an expression.  It is a search, not a proof: it
returns the evidence `At` or gives up.  `skip` then replaces a call of the function by the value
that `memo` finds, and its type says that the plain interpreter arrives at the same machine.
-/

open Heap
namespace Pure

/-- What is on the stack at some point of the code, with the evidence of how it got there. -/
inductive Item (c : Code) (f : Val)
  | num (p : P) (a b : Nat) (h : At c f p a b)
  | test (o : Cmp) (x y : P) (a b : Nat) (h : Two c f o.op x y a b)
  | fn (a k : Nat) (h : c.is.getD a .halt = .const k ∧ c.ks.getD k .nil = f)

def toBin : (o : Op2) → Option { b : Bin // b.op = o }
  | .add => some ⟨.add, rfl⟩ | .sub => some ⟨.sub, rfl⟩ | .mul => some ⟨.mul, rfl⟩ | _ => none
def toCmp : (o : Op2) → Option { b : Cmp // b.op = o }
  | .lt => some ⟨.lt, rfl⟩ | .le => some ⟨.le, rfl⟩ | .gt => some ⟨.gt, rfl⟩ | .ge => some ⟨.ge, rfl⟩
  | .numEq => some ⟨.eq, rfl⟩ | _ => none

variable (c : Code) (f : Val)

def mkOp (o : Op2) (x y : P) (a b : Nat) (h : Two c f o x y a b) : Option (Item c f) :=
  match toBin o with
  | some ⟨o', e⟩ => some (.num (.bin o' x y) a b (.bin (e ▸ h)))
  | none => match toCmp o with
    | some ⟨o', e⟩ => some (.test o' x y a b (e ▸ h))
    | none => none

/-- The integer a constant holds. -/
def intK (k : Nat) : Option { n : Int // c.ks.getD k .nil = .ofInt n } :=
  let v := c.ks.getD k .nil
  if h : v.isInt = true then some ⟨v.toInt, (Val.ofInt_toInt h).symm⟩ else none

/-- Take `n` arguments that end at `b` off the stack, and the function below them. -/
def takeArgs : (n : Nat) → (b : Nat) → (as : Ps) → (e : Nat) → Ats c f as b e → List (Item c f) →
    Option ((as : Ps) × (a k : Nat) ×' (_ : Ats c f as (a + 1) e) ×' (_ : c.is.getD a .halt = .const k ∧ c.ks.getD k .nil = f) ×' List (Item c f))
  | 0, b, as, _, h, .fn a k q :: r => if e : a + 1 = b then some ⟨as, a, k, e ▸ h, q, r⟩ else none
  | n + 1, b, as, e, h, .num p a b' hp :: r => if q : b' = b then takeArgs n a (.cons p as) e (.cons hp (q ▸ h)) r else none
  | _, _, _, _, _, _ => none

theorem join {o x y p1 p2 a b a1 r1 a2 s2 pc r s t} (hc : Two c f (Cmp.op o) x y a b)
    (hi : c.is.getD pc .halt = .jnil t) (ht : At c f p1 a1 r1) (hj : c.is.getD r .halt = .jmp s) (he : At c f p2 a2 s2)
    (q : b = pc ∧ a1 = pc + 1 ∧ r1 = r ∧ t = r + 1 ∧ a2 = r + 1 ∧ s2 = s) : At c f (.ite o x y p1 p2) a s := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := q
  exact .ite hc hi ht hj he

/-- Read code from `pc` until `limit`, a `jmp` or a `ret`. -/
def parse : (fuel limit pc : Nat) → List (Item c f) → Option (Nat × List (Item c f))
  | 0, _, _, _ => none
  | fuel + 1, limit, pc, st =>
    if pc = limit then some (pc, st) else
    match hi : c.is.getD pc .halt with
    | .const k => match intK c k with
      | some ⟨n, hn⟩ => parse fuel limit (pc + 1) (.num (.lit n) _ _ (.lit hi hn) :: st)
      | none => if q : c.ks.getD k .nil = f then parse fuel limit (pc + 1) (.fn pc k ⟨hi, q⟩ :: st) else none
    | .loc i => if h : i < c.req then parse fuel limit (pc + 1) (.num (.arg i) _ _ (.arg hi h) :: st) else none
    | .locConst2 i k o => match intK c k with
      | some ⟨_, hn⟩ => if h : i < c.req then do
          let it ← mkOp c f o _ _ pc _ (.locConst hi h hn); parse fuel limit (pc + 1) (it :: st) else none
      | none => none
    | .locLoc2 i j o => if h : i < c.req ∧ j < c.req then do
          let it ← mkOp c f o _ _ pc _ (.locLoc hi h.1 h.2); parse fuel limit (pc + 1) (it :: st) else none
    | .locOp1 i .add1 => if h : i < c.req then parse fuel limit (pc + 1) (.num _ _ _ (.locInc hi h) :: st) else none
    | .locOp1 i .sub1 => if h : i < c.req then parse fuel limit (pc + 1) (.num _ _ _ (.locDec hi h) :: st) else none
    | .op1 .add1 => match st with
      | .num _ _ b h :: st => if q : b = pc then parse fuel limit (pc + 1) (.num _ _ _ (.inc h (q ▸ hi)) :: st) else none
      | _ => none
    | .op1 .sub1 => match st with
      | .num _ _ b h :: st => if q : b = pc then parse fuel limit (pc + 1) (.num _ _ _ (.dec h (q ▸ hi)) :: st) else none
      | _ => none
    | .op2 o => match st with
      | .num _ a2 b2 h2 :: .num _ a1 b1 h1 :: st =>
        if q : b1 = a2 ∧ b2 = pc then do
          let it ← mkOp c f o _ _ a1 _ (.stack h1 (q.1 ▸ h2) (q.2 ▸ hi)); parse fuel limit (pc + 1) (it :: st) else none
      | _ => none
    | .jnil t => match st with
      | .test _ _ _ _ b hc :: st =>
        match parse fuel limit (pc + 1) [] with
        | some (r, [.num _ a1 r1 ht]) =>
          match hj : c.is.getD r .halt with
          | .jmp s => match parse fuel s (r + 1) [] with
            | some (_, [.num _ a2 s2 he]) =>
              if q : b = pc ∧ a1 = pc + 1 ∧ r1 = r ∧ t = r + 1 ∧ a2 = r + 1 ∧ s2 = s then
                parse fuel limit s (.num _ _ _ (join c f hc hi ht hj he q) :: st)
              else none
            | _ => none
          | _ => none
        | _ => none
      | _ => none
    | .call n => match takeArgs c f n pc .nil pc .nil st with
      | some ⟨as, _, _, ha, hk, st⟩ =>
        if q : n = c.req ∧ as.length = c.req then
          parse fuel limit (pc + 1) (.num _ _ _ (.self hk.1 hk.2 ha (by rw [hi, q.1]) q.2) :: st) else none
      | none => none
    | .jmp _ | .ret => some (pc, st)
    | _ => none

/-- A function read back: its body, the evidence, and the values found so far. -/
structure Entry where
  f : Val
  c : Code
  body : P
  L : Nat
  code : At c f body 0 L
  ret : c.is.getD L .halt = .ret
  plain : c.opt = 0 ∧ c.rest = false
  table : Table body
  /-- How often the table did not pay. -/
  poor : Nat := 0

def Entry.read (f : Val) (c : Code) : Option Entry :=
  match parse c f (2 * c.is.size + 2) c.is.size 0 [] with
  | some (_, [.num body a L h]) =>
    if q : a = 0 ∧ c.is.getD L .halt = .ret ∧ c.opt = 0 ∧ c.rest = false then
      some { f, c, body, L, code := q.1 ▸ h, ret := q.2.1, plain := q.2.2, table := .empty body }
    else none
  | _ => none

/-- Nesting the evaluator follows; deeper calls are left to the machine. -/
def maxNest : Nat := 3000

theorem split_stack (st : Array Val) (n : Nat) (hn : n < st.size) (l : List Int)
    (hl : (st.extract (st.size - n) st.size).toList = l.map Val.ofInt) :
    st = (st.extract 0 (st.size - 1 - n)).push (st.getD (st.size - 1 - n) .nil) ++ ints l := by
  apply Array.ext'
  have h1 : st.size - 1 - n < st.toList.length := by simp; omega
  simp only [ints, Array.toList_append, Array.toList_push, ← hl, Array.toList_extract, List.extract_eq_take_drop,
    List.drop_zero, Nat.sub_zero]
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega), Option.getD_some]
  rw [show st[st.size - 1 - n]'(by omega) = st.toList[st.size - 1 - n]'h1 by simp, List.take_append_getElem]
  have e : List.take (st.size - (st.size - n)) (st.toList.drop (st.size - n)) = st.toList.drop (st.size - n) :=
    List.take_of_length_le (by simp)
  rw [show st.size - 1 - n + 1 = st.size - n by omega, e, List.take_append_drop]

/-- The integers of an array of values, if they all are. -/
def asInts (a : Array Val) : Option { l : List Int // a.toList = l.map Val.ofInt } :=
  if h : a.toList.all (·.isInt) = true then
    some ⟨a.toList.map Val.toInt, by
      rw [List.map_map]
      conv => lhs; rw [← List.map_id a.toList]
      apply List.map_congr_left
      intro v hv
      exact (Val.ofInt_toInt (List.all_eq_true.1 h v hv)).symm⟩
  else none

/-- Replace a call by its result.  The plain interpreter, started in `m`, arrives at the machine returned. -/
def skip (m : M) (e : Entry) : Entry × Option { m' : M // Reaches m m' } :=
  if h0 : m.status = .run ∧ m.h.1.debt < m.h.1.slice ∧ m.is.getD m.pc .halt = .call e.c.req ∧ e.c.req < m.st.size then
    match hg : m.h.get e.f with
    | .sym _ _ g _ _ => match hf : m.h.get g with
      | .clos c caps => if hc : c = e.c ∧ m.st.getD (m.st.size - 1 - e.c.req) .nil = e.f then
          match asInts (m.st.extract (m.st.size - e.c.req) m.st.size) with
          | some ⟨l, hl⟩ =>
            let k := min maxNest ((M.maxStack - m.st.size) / (e.L + 2))
            let before := e.table.1.size
            have hlen : l.length = e.c.req := by
              have a := congrArg List.length hl
              rw [Array.length_toList, Array.size_extract, List.length_map] at a
              have := h0.2.2.2; omega
            match e with
            | { f, c := c0, body, L, code, ret, plain, table, poor } =>
              match memo body k l table with
              | (t, some ⟨v, hv⟩) =>
                let poor := if t.1.size < before + 24 then poor + 1 else poor
                let e' : Entry := { f, c := c0, body, L, code, ret, plain, table := t, poor }
                let n := m.st.size - 1 - c0.req
                let s := m.st.extract 0 n
                have hs : m.h.AllSafe s := m.inv.a.extract _ _
                match hb : m.h.get (s.getD (m.bp - 1) .nil) with
                | .clos c1 cs1 =>
                  if q : m.bp - 1 < s.size ∧ m.st.size + k * (L + 2) ≤ M.maxStack then
                    let G : G := { h := m.h, c := c0, f, g, debt := h0.2.1, caps, isSym := ⟨_, _, _, _, hg⟩
                                   isFun := by rw [hf, hc.1], noOpt := plain.1, noRest := plain.2 }
                    (e', some ⟨back m s hs v, call_ok (G := G) code ret k m s hs l v rfl h0.1 h0.2.2.1
                      (by have := split_stack m.st c0.req h0.2.2.2 l hl; rw [hc.2] at this; exact this)
                      hlen
                      ⟨c1, cs1, q.1, hb⟩ q.2 hv⟩)
                  else (e', none)
                | _ => (e', none)
              | (t, none) => ({ f, c := c0, body, L, code, ret, plain, table := t, poor := poor + 100 }, none)
          | none => ({ e with poor := e.poor + 1 }, none)
        else (e, none)
      | _ => (e, none)
    | _ => (e, none)
  else (e, none)

/-- Entries of the functions met so far; `none` for one that could not be read. -/
abbrev Cache := Array (Val × Option Entry)

/-- Run the machine, skipping what can be skipped.  The result is where the plain interpreter
arrives too: this type is the correctness of the whole tier.  With `tr` it returns after at most
`n` instructions, or when the collector is due; the number says how many were left. -/
def advance (tr : Bool) : (rounds : Nat) → (n : Nat) → (stop : Bool) → Cache → (m : M) →
    Cache × Bool × Nat × { m' : M // Reaches m m' }
  | 0, n, stop, cache, m => (cache, stop, n, ⟨m, .refl m⟩)
  | rounds + 1, n, stop, cache, m =>
    match hm : M.loopP stop tr n m with
    | (m1, left) =>
    have r1 : Reaches m m1 := by have := M.loopP_loop stop tr n m; rw [hm] at this; exact this
    if h : m1.status ≠ .run then (cache, stop, left, ⟨m1, r1⟩) else
    if tr && !(stop && M.wants m1.h m1.st m1.is m1.pc) then (cache, stop, left, ⟨m1, r1⟩) else
    have run : m1.status = .run := by simpa using h
    -- Paused at a call.
    let plain (cache : Cache) (stop : Bool) :=
      have r2 : Reaches m1 m1.gc.step := ⟨1, fun n => by rw [Nat.add_comm, M.loop, run]⟩
      let (c, s, k, ⟨m2, r⟩) := advance tr rounds left stop cache m1.gc.step; (c, s, k, ⟨m2, (r1.trans r2).trans r⟩)
    let f := match m1.is.getD m1.pc .halt with | .call k => m1.st.getD (m1.st.size - 1 - k) .nil | _ => .nil
    let code := match m1.h.get f with
      | .sym _ _ g _ _ => match m1.h.get g with | .clos c _ => some c | _ => none
      | _ => none
    match code with
    | none => plain cache stop
    | some c =>
      let i := (cache.findIdx? (·.1 == f)).getD cache.size
      let cache := if i = cache.size then cache.push (f, Entry.read f c) else cache
      match cache.getD i (.nil, none) with
      | (_, none) => plain cache false
      | (_, some e) =>
        -- A function defined anew is read anew.
        let e? := if e.c = c then some e else Entry.read f c
        match e? with
        | none => plain (cache.setIfInBounds i (f, none)) false
        | some e =>
          if e.poor > 20 then plain cache false else
          let cache := cache.setIfInBounds i (f, none)
          match skip m1 e with
          | (e, some ⟨m2, r2⟩) =>
            let (c, s, k, ⟨m3, r3⟩) := advance tr rounds left stop (cache.setIfInBounds i (f, some e)) m2
            (c, s, k, ⟨m3, (r1.trans r2).trans r3⟩)
          | (e, none) => plain (cache.setIfInBounds i (f, some e)) (e.poor < 20)

end Pure
