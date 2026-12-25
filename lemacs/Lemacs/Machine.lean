import Lemacs.Ops
import Lemacs.Hash
/-!
# The machine

All a running program holds is in one record: the heap, one stack, and the registers of the
current function.  Frames, handlers and saved dynamic bindings live on that stack as ordinary
values, so there is a single set of roots, and every point between two instructions is a point
where the collector may run.  `M` contains the proof that all roots are safe; an instruction
that dropped a root or kept a stale one would not type check.

Stack of a call:   function, arguments, saved pc, saved bp, locals ...
Stack of an entry: a, b, c, kind, previous entry      (`hp` is the size after the push)
-/

open Heap

inductive Impl
  | f0 (f : (h : Heap) → Out h)
  | f1 (f : (h : Heap) → (a : Val) → h.Safe a → Out h)
  | f2 (f : (h : Heap) → (a b : Val) → h.Safe a → h.Safe b → Out h)
  | f3 (f : (h : Heap) → (a b c : Val) → h.Safe a → h.Safe b → h.Safe c → Out h)
  | fn (f : (h : Heap) → (as : Array Val) → h.AllSafe as → Out h)
  /-- Runs outside the machine, which stops for it. -/
  | io (f : (h : Heap) → (as : Array Val) → h.AllSafe as → IO (Out h))
  | funcall | apply | throw
  /-- The functions being called, the innermost first: `%callers`. -/
  | callers
  /-- `symbol-value`: like `f1`, but Lisp is asked for a value that comes late. -/
  | value (f : (h : Heap) → (a : Val) → h.Safe a → Out h)
  /-- Collect garbage: a full cycle, or with an argument that much work. -/
  | collect

structure Prim where
  name : String
  min : Nat
  max : Option Nat
  impl : Impl
  /-- The result is specified by a type, not only its safety. -/
  verified : Bool := false

inductive Status | run | done | io (id n : Nat) | fail
deriving DecidableEq

structure M where
  h : Heap
  st : Array Val
  is : Array Instr
  ks : Array Val
  caps : Array Val
  pc : Nat
  bp : Nat
  hp : Nat
  np : Nat
  status : Status
  prims : Array Prim
  inv : Roots h st ks caps

namespace M

theorem shrink_safe {h : Heap} {a : Array Val} (ha : h.AllSafe a) (n) : h.AllSafe (a.shrink n) := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.1 hx
  simp only [Array.getElem_shrink]; exact ha _ (Array.getElem_mem _)

variable (m : M)

@[inline] def peek (k : Nat) : Val := m.st.getD (m.st.size - 1 - k) .nil
theorem peek_safe (k) : m.h.Safe (m.peek k) := m.inv.a.getD _
@[inline] def loc (i : Nat) : Val := m.st.getD (m.bp + i) .nil
theorem loc_safe (i) : m.h.Safe (m.loc i) := m.inv.a.getD _
@[inline] def k (i : Nat) : Val := m.ks.getD i .nil
theorem k_safe (i) : m.h.Safe (m.k i) := m.inv.b.getD _
@[inline] def cap (i : Nat) : Val := m.caps.getD i .nil
theorem cap_safe (i) : m.h.Safe (m.cap i) := m.inv.c.getD _

@[inline] def push (v : Val) (hv : m.h.Safe v) : M :=
  { m with st := m.st.push v, inv := ⟨m.inv.a.push hv, m.inv.b, m.inv.c⟩ }
@[inline] def pop : M := { m with st := m.st.pop, inv := ⟨m.inv.a.pop, m.inv.b, m.inv.c⟩ }
@[inline] def cut (n : Nat) : M :=
  { m with st := m.st.shrink n, inv := ⟨shrink_safe m.inv.a n, m.inv.b, m.inv.c⟩ }
@[inline] def put (i : Nat) (v : Val) (hv : m.h.Safe v) : M :=
  { m with st := m.st.setIfInBounds i v, inv := ⟨m.inv.a.set i hv, m.inv.b, m.inv.c⟩ }
@[inline] def jump (t : Nat) : M := { m with pc := t }
@[inline] def withHp (n : Nat) : M := { m with hp := n }

/-- Replace the top of the stack. -/
@[inline] def top (v : Val) (hv : m.h.Safe v) : M := m.put (m.st.size - 1) v hv
/-- Replace the two values on top by one. -/
@[inline] def top2 (v : Val) (hv : m.h.Safe v) : M :=
  -- Read the size first: were `st` still needed after `pop`, the whole stack would be copied.
  let i := m.st.size - 2
  { m with st := m.st.pop.setIfInBounds i v, inv := ⟨m.inv.a.pop.set _ hv, m.inv.b, m.inv.c⟩ }

@[inline] def write (r : Val) (f : Obj → Obj) (v : Val) (hf : HD.Changes f v v) (hv : m.h.Safe v) : M :=
  match m with
  | ⟨h, st, is, ks, caps, pc, bp, hp, np, status, prims, inv⟩ =>
    ⟨h.write r f v v hf hv hv, st, is, ks, caps, pc, bp, hp, np, status, prims,
      inv.mono (write_le h r f v v hf hv hv)⟩

/-- Allocate and push. -/
@[inline] def new (o : Obj) (hc : ∀ c, o.child c → m.h.Safe c) (hf : o.isFree = false) : M :=
  match m, hc with
  | ⟨h, st, is, ks, caps, pc, bp, hp, np, status, prims, inv⟩, hc =>
    let v := h.next
    ⟨h.alloc o hc, st.push v, is, ks, caps, pc, bp, hp, np, status, prims,
      have i := inv.mono (alloc_ext h o hc).le
      ⟨i.a.push (alloc_safe h o hc hf), i.b, i.c⟩⟩

/-- Registers of the function `f`, whose frame starts at `bp`. -/
def load (bp : Nat) : M :=
  let f := m.st.getD (bp - 1) .nil
  match e : m.h.get f with
  | .clos c caps =>
    have s : m.h.Safe f := m.inv.a.getD _
    { m with is := c.is, ks := c.ks, caps := caps, bp := bp, np := c.np
             inv := ⟨m.inv.a, fun _ hx => child_safe s e (.inl hx), fun _ hx => child_safe s e (.inr hx)⟩ }
  | _ => { m with status := .fail }

/-! ## Errors, `throw`, and leaving a dynamic extent -/

abbrev kBind := 1
abbrev kCatch := 2
abbrev kCond := 3
abbrev kUnwind := 4

@[inline] def entry (a b c : Val) (kind : Nat) (ha : m.h.Safe a) (hb : m.h.Safe b) (hc : m.h.Safe c) : M :=
  let top := m.st.size + 5
  { m with
    st := ((((m.st.push a).push b).push c).push (.ofNat kind)).push (.ofNat m.hp)
    hp := top
    inv := ⟨((((m.inv.a.push ha).push hb).push hc).push (m.h.safe_ofNat _)).push (m.h.safe_ofNat _),
      m.inv.b, m.inv.c⟩ }

/-- Field `k` of the entry that ends at `hp`: 0 to 4 for a, b, c, kind, previous. -/
@[inline] def ent (hp k : Nat) : Val := m.st.getD (hp - 5 + k) .nil
theorem ent_safe (hp k) : m.h.Safe (m.ent hp k) := m.inv.a.getD _

/-- Find the innermost entry that takes the exit. -/
def find (p : Nat → Bool) : Nat → Nat → Option Nat
  | 0, _ => none
  | n + 1, hp => if hp = 0 then none else if p hp then some hp else find p n (m.ent hp 4).toNat

def safeSymVal (h : Heap) (s : Val) : Val :=
  if h.Safe s then
    match h.get s with
    | .sym _ v .. => if h.Safe v then v else .nil
    | _ => .nil
  else .nil

theorem safeSymVal_safe (h : Heap) (s : Val) : h.Safe (safeSymVal h s) := by
  unfold safeSymVal
  split
  · split
    · split
      · assumption
      · exact h.safe_nil
    · exact h.safe_nil
  · exact h.safe_nil

def curVal (h : Heap) : Val := safeSymVal h S.currentBuffer
theorem curVal_safe (h : Heap) : h.Safe (curVal h) := safeSymVal_safe h _

/-- Put `old` back in the saved value cell of `sym` in the away list of `origin`. -/
def restoreAwayList (h : Heap) : Nat → (v : Val) → h.Safe v → (sym old : Val) → h.Safe old → Out h
  | 0, _, _, _, _, _ => .val .nil h.safe_nil
  | fuel + 1, v, hv, sym, old, hold =>
    match e : h.get v with
    | .cons a d =>
      match h.get a with
      | .cons k cell =>
        if k == sym then
          match h.get cell with
          | .cons _ _ =>
            let h' := h.write cell (Prim.setCarF old) old old (Prim.setCarF_ok old) hold hold
            .ok h' .nil (h.write_le cell (Prim.setCarF old) old old (Prim.setCarF_ok old) hold hold) h'.safe_nil
          | _ => .val .nil h.safe_nil
        else restoreAwayList h fuel d (child_safe hv e (.inr rfl)) sym old hold
      | _ => restoreAwayList h fuel d (child_safe hv e (.inr rfl)) sym old hold
    | _ => .val .nil h.safe_nil

def restoreAway (h : Heap) (sym origin old : Val) (hold : h.Safe old) : Out h :=
  let av := safeSymVal h S.away
  match h.get av with
  | .hash tbl =>
    match tbl.find h origin (Equal.hash h tbl.test origin) with
    | some w =>
      let alist := tbl.vals.getD w.1 .nil
      if ha : h.Safe alist then restoreAwayList h 1000 alist ha sym old hold
      else .val .nil h.safe_nil
    | none => .val .nil h.safe_nil
  | _ => .val .nil h.safe_nil

/-- Restore the top dynamic binding entry: a variable local to the buffer where it
was bound goes back into that buffer, even if another buffer is current now. -/
def restoreEntry (m : M) (hp : Nat) : { m' : M // m.h.Le m'.h } :=
  let sym := m.ent hp 0
  let old := m.ent hp 1
  let origin := m.ent hp 2
  let prev := (m.ent hp 4).toNat
  let m0 := m
  match m0.h.get sym with
  | .sym _ _ _ _ fl =>
    if fl &&& 32 != 0 ∧ origin != curVal m0.h then
      match restoreAway m0.h sym origin old (m0.ent_safe hp 1) with
      | .ok h' _ le _ =>
        let m1 : M := { m0 with h := h', inv := m0.inv.mono le }
        ⟨(m1.cut (hp - 5)).withHp prev, le⟩
      | .err h' _ _ le _ =>
        let m1 : M := { m0 with h := h', inv := m0.inv.mono le, status := .fail }
        ⟨(m1.cut (hp - 5)).withHp prev, le⟩
    else
      let m1 := m0.write (m0.ent hp 0) (setValue old) old (setValue_ok old) (m0.ent_safe hp 1)
      ⟨(m1.cut (hp - 5)).withHp prev,
        Heap.write_le m0.h (m0.ent hp 0) (setValue old) old old (setValue_ok old) (m0.ent_safe hp 1)
          (m0.ent_safe hp 1)⟩
  | _ =>
    let m1 := m0.write (m0.ent hp 0) (setValue old) old (setValue_ok old) (m0.ent_safe hp 1)
    ⟨(m1.cut (hp - 5)).withHp prev,
      Heap.write_le m0.h (m0.ent hp 0) (setValue old) old old (setValue_ok old) (m0.ent_safe hp 1)
        (m0.ent_safe hp 1)⟩

/-- Leave everything inside the entry `target`, and continue there with `v`.  Dynamic
bindings are restored; at an `unwind-protect` its cleanup is called first, with the rest of
the way out saved on the stack for `resume`. -/
def unwind (target : Nat) : Nat → (m : M) → (v : Val) → m.h.Safe v → M
  | 0, m, _, _ => { m with status := .fail }
  | n + 1, m, v, hv =>
    let hp := m.hp
    if hp = 0 then { m.push v hv with status := .fail } else
    let kind := (m.ent hp 3).toNat
    let prev := (m.ent hp 4).toNat
    if hp = target then
      let pc := (m.ent hp 1).toNat
      let bp := (m.ent hp 2).toNat
      ((((m.cut (hp - 5)).push v hv).withHp prev).load bp).jump pc
    else if kind = kBind then
      let r := restoreEntry m hp
      unwind target n r.1 v (r.2 v hv)
    else if kind = kUnwind then
      let f := m.ent hp 0
      have hf := m.ent_safe hp 0
      let r : Val := match m.h.get S.resume with | .sym _ v .. => v | _ => .nil
      if hr : m.h.Safe r then
        let base := hp - 5 + 1
        let m1 := (((m.cut (hp - 5)).withHp prev).push r hr).push v hv
        let m2 := (m1.push (.ofNat target) (m.h.safe_ofNat _)).push f hf
        -- Return into `resume`, whose frame starts at `base`.
        let m3 := (m2.push (.ofNat 0) (m.h.safe_ofNat _)).push (.ofNat base) (m.h.safe_ofNat _)
        (m3.load (m3.st.size - 2)).jump 0
      else { m with status := .fail }
    else unwind target n ((m.cut (hp - 5)).withHp prev) v hv

def hasCond (h : Heap) (tag conds : Val) : Bool :=
  let names := match h.get tag with
    | .sym _ _ _ p _ => plistGet h S.errorConditions (h.1.objs.size + 1) p
    | _ => .nil
  let mem (c : Val) : Bool := c == .t || (h.walk names).elems.contains c
  if h.isCons conds then (h.walk conds).elems.any mem else !conds.isNil && mem conds
where
  plistGet (h : Heap) (key : Val) : Nat → Val → Val
    | 0, _ => .nil
    | n + 1, v => match h.get v with
      | .cons k r => match h.get r with
        | .cons x r => if k == key then x else plistGet h key n r
        | _ => .nil
      | _ => .nil

/-- Signal the error `(tag . data)`. -/
def signal (tag data : Val) (ht : m.h.Safe tag) (hd : m.h.Safe data) : M :=
  -- A tag of nil re-signals `data`, which is a whole error already.
  let tag' := if tag.isNil then (match m.h.get data with | .cons a _ => a | _ => tag) else tag
  let target := m.find (fun hp => (m.ent hp 3).toNat == kCond && hasCond m.h tag' (m.ent hp 0)) (m.hp + 1) m.hp
  if tag.isNil then
    match target with
    | some t => unwind t (m.hp + 1) m data hd
    | none => { m.push data hd with status := .fail }
  else
    match m, ht, hd with
    | ⟨h, st, is, ks, caps, pc, bp, hp, np, status, prims, inv⟩, ht, hd =>
      let ⟨(h', v), e, s, _⟩ := h.mk (.cons tag data) (by rintro c (rfl | rfl); exacts [ht, hd]) rfl
      let m' : M := ⟨h', st, is, ks, caps, pc, bp, hp, np, status, prims, inv.mono e.le⟩
      match target with
      | some t => unwind t (hp + 1) m' v s
      | none => { m'.push v s with status := .fail }

/-- Run a function written in Lean on the heap, remove `drop` values, and push its result. -/
@[inline] def run1 (drop : Nat) (f : (h : Heap) → (st : Array Val) → h.AllSafe st → Out h) : M :=
  match m with
  | ⟨h, st, is, ks, caps, pc, bp, hp, np, status, prims, inv⟩ =>
    match f h st inv.a with
    | .ok h' v le s =>
      ⟨h', (st.shrink (st.size - drop)).push v, is, ks, caps, pc, bp, hp, np, status, prims,
        have i := inv.mono le; ⟨(shrink_safe i.a _).push s, i.b, i.c⟩⟩
    | .err h' t d le s =>
      signal ⟨h', st, is, ks, caps, pc, bp, hp, np, status, prims, inv.mono le⟩ t d s.1 s.2

def fail (e : Err) : M := m.run1 0 fun _ _ _ => e.raise

/-! ## Calls -/

/-- Limit on the stack, so that endless recursion becomes an error. -/
def maxStack : Nat := 6000000

/-- Bring `n` arguments into the shape the parameters ask for: fill optional ones, collect the rest. -/
def fitArgs (c : Code) (n : Nat) : M :=
  if n < c.req + c.opt then
    let fill := c.req + c.opt - n
    let m := go fill m
    if c.rest then m.push .nil m.h.safe_nil else m
  else if c.rest then
    m.run1 (n - (c.req + c.opt)) fun h st hs =>
      .ofNew (h.mkList (st.extract (st.size - (n - (c.req + c.opt))) st.size) .nil (hs.extract _ _) h.safe_nil)
  else m
where
  go : Nat → M → M
    | 0, m => m
    | n + 1, m => go n (m.push .nil m.h.safe_nil)

/-- Enter the closure below the `n` arguments on the stack. -/
@[inline] def enter (c : Code) (n : Nat) : M :=
  if n = c.req ∧ c.opt = 0 ∧ c.rest = false then frame m
  else if n < c.req ∨ (c.req + c.opt < n ∧ c.rest = false) then
    let f := m.peek n
    m.fail ⟨"wrong-number-of-arguments", [if m.h.isVec (c.ks.getD 0 .nil) then .v f
      else .cons (.int c.req) (if c.rest then .sym "many" else .int (c.req + c.opt)), .int n]⟩
  else frame (m.fitArgs c n)
where
  @[inline] frame (m : M) : M :=
    if m.st.size > maxStack then m.fail ⟨"excessive-lisp-nesting", [.int maxStack]⟩ else
    let m := (m.push (.ofNat m.pc) (m.h.safe_ofNat _)).push (.ofNat m.bp) (m.h.safe_ofNat _)
    (m.load (m.st.size - 2 - c.np)).jump 0

/-- Where on the stack the functions of the innermost `k` calls are, by the saved `bp`s. -/
def callers : (k bp : Nat) → List Nat
  | 0, _ => []
  | k + 1, bp =>
    if bp ≤ 1 then [] else
    match m.h.get (m.st.getD (bp - 1) .nil) with
    | .clos c _ =>
      let old := (m.st.getD (bp + c.np + 1) .nil).toNat
      (bp - 1) :: if old < bp then callers k old else []
    | _ => []

def callPrim (id n : Nat) (p : Prim) : M :=
  if n < p.min || (match p.max with | some k => decide (k < n) | none => false) then
    let f := m.peek n
    m.fail ⟨"wrong-number-of-arguments", [.v f, .int n]⟩
  else match p.impl with
  | .f0 f => m.run1 (n + 1) fun h _ _ => f h
  | .f1 f | .value f => m.run1 (n + 1) fun h st s =>
      if n = 0 then f h .nil h.safe_nil else f h (st.getD (st.size - 1) .nil) (s.getD _)
  | .f2 f => m.run1 (n + 1) fun h st s =>
      if n = 2 then f h (st.getD (st.size - 2) .nil) (st.getD (st.size - 1) .nil) (s.getD _) (s.getD _)
      else if n = 1 then f h (st.getD (st.size - 1) .nil) .nil (s.getD _) h.safe_nil
      else f h .nil .nil h.safe_nil h.safe_nil
  | .f3 f => m.run1 (n + 1) fun h st s =>
      have as := s.extract (st.size - n) st.size
      let a := st.extract (st.size - n) st.size
      f h (a.getD 0 .nil) (a.getD 1 .nil) (a.getD 2 .nil) (as.getD _) (as.getD _) (as.getD _)
  | .fn f => m.run1 (n + 1) fun h st s => f h (st.extract (st.size - n) st.size) (s.extract _ _)
  | .io _ => { m with status := .io id n }
  | .throw =>
    let tag := m.peek 1
    let v := m.peek 0
    match m.find (fun hp => (m.ent hp 3).toNat == kCatch && m.ent hp 0 == tag) (m.hp + 1) m.hp with
    | some t => unwind t (m.hp + 1) m v (m.peek_safe 0)
    | none => m.fail ⟨"no-catch", [.v tag, .v v]⟩
  | .funcall | .apply => m   -- handled by `call`
  | .callers =>
    let l := (m.callers (if n = 0 then 1 else (m.peek 0).toNat) m.bp).toArray
    m.run1 (n + 1) fun h st s => .ofNew (h.mkList (l.map (st.getD · .nil)) .nil
      (by intro x hx; obtain ⟨i, _, rfl⟩ := Array.mem_map.1 hx; exact s.getD _) h.safe_nil)
  | .collect =>
    let work := if n = 0 || (m.peek 0).isNil then none else some (m.peek 0).toNat
    match m.cut (m.st.size - n - 1) with
    | ⟨h, st, is, ks, caps, pc, bp, hp, np, status, prims, inv⟩ =>
      let ⟨h', r⟩ := match work with
        | some k =>
          let ⟨h, l⟩ := h.begin
          h.collect st ks caps (inv.mono l) k
        | none =>
          -- Finish the cycle under way, then run a whole one: it condemns all present garbage.
          let ⟨h, r⟩ := h.collect st ks caps inv (2 ^ 60)
          let ⟨h, l⟩ := h.begin
          h.collect st ks caps (r.mono l) (2 ^ 60)
      (⟨h', st, is, ks, caps, pc, bp, hp, np, status, prims, r⟩ : M).push .nil h'.safe_nil

/-- Remove the value below the top `n`. -/
def dropBelow (n : Nat) : M :=
  let a := m.st.extract (m.st.size - n) m.st.size
  let m' := m.cut (m.st.size - n - 1)
  { m' with st := m'.st ++ a, inv := ⟨m'.inv.a.append (m.inv.a.extract _ _), m'.inv.b, m'.inv.c⟩ }

/-- Whether `%odd-call` is there: Lisp may know where a missing function comes from. -/
def hasOdd (m : M) : Bool := match m.h.get S.oddCall with | .sym _ _ g _ _ => !g.isNil | _ => false

/-- A variable without a value, for which Lisp can be asked: the value of a variable of the library is
computed when it is first wanted, and a file of Emacs may have the definition. -/
def isLate (h : Heap) (s : Val) : Bool :=
  (match h.get s with | .sym _ v _ _ _ => v == .unbound | _ => false) &&
  (match h.get S.lateValue with | .sym _ _ f _ _ => !f.isNil | _ => false)

/-- Call the function below the top `n` values.  `fuel` bounds chains of symbols and `funcall`. -/
def call : Nat → (n : Nat) → M → M
  | 0, _, m => m.fail ⟨"cyclic-function-indirection", []⟩
  | fuel + 1, n, m =>
    let f := m.peek n
    have hf := m.peek_safe n
    match e : m.h.get f with
    | .clos c _ => m.enter c n
    | .sym _ _ g _ _ =>
      have hg := child_safe hf e (.inr (.inl rfl))
      match e' : m.h.get g with
      | .clos c _ => (m.put (m.st.size - 1 - n) g hg).enter c n
      | .subr id => prim fuel id n m
      | .sym .. =>
        if g.isNil then (if hasOdd m then odd fuel n m else m.fail ⟨"void-function", [.v f]⟩) else call fuel n (m.put (m.st.size - 1 - n) g hg)
      | _ => odd fuel n m
    | .subr id => prim fuel id n m
    | .cons .. => odd fuel n m
    | _ => m.fail ⟨"invalid-function", [.v f]⟩
where
  prim (fuel id n : Nat) (m : M) : M :=
    match m.prims[id]? with
    | none => { m with status := .fail }
    | some p =>
      match p.impl with
      | .value _ =>
        if hs : n = 1 ∧ isLate m.h (m.peek 0) = true ∧ m.h.Safe S.lateValue then
          call fuel 1 (m.put (m.st.size - 2) S.lateValue hs.2.2)
        else m.callPrim id n p
      | .funcall =>
        if n = 0 then m.fail ⟨"wrong-number-of-arguments", [.sym "funcall", .int 0]⟩
        else call fuel (n - 1) (m.dropBelow n)
      | .apply =>
        if n = 0 then m.fail ⟨"wrong-number-of-arguments", [.sym "apply", .int 0]⟩ else
        let w := m.h.walk (m.peek 0)
        if w.tail != .nil then m.fail (.wrongType "listp" (m.peek 0)) else
        if n = 1 then
          -- (apply '(f a b)): the function is the first element.
          let m' := m.cut (m.st.size - 2)
          let m' := { m' with st := m'.st ++ w.elems, inv := ⟨m'.inv.a.append (w.safe (m.peek_safe 0)), m'.inv.b, m'.inv.c⟩ }
          if w.elems.size = 0 then m.fail (.wrongType "consp" .nil) else call fuel (w.elems.size - 1) m'
        else
          let m' := m.dropBelow n |>.pop
          call fuel (n - 2 + w.elems.size)
            (if h : m'.h.AllSafe w.elems then
              { m' with st := m'.st ++ w.elems, inv := ⟨m'.inv.a.append h, m'.inv.b, m'.inv.c⟩ } else m')
      | _ => m.callPrim id n p
  /-- An autoload, a lazy definition, a quoted lambda: Lisp decides, in `%odd-call`. -/
  odd (fuel n : Nat) (m : M) : M :=
    let f := m.peek n
    have hf := m.peek_safe n
    let m := m.run1 (n + 1) fun h st s =>
      .ofNew (h.mkList (st.extract (st.size - n) st.size) .nil (s.extract _ _) h.safe_nil)
    if hs : m.h.Safe f ∧ m.h.Safe S.oddCall then
      let args := m.peek 0
      have ha := m.peek_safe 0
      let g := match m.h.get S.oddCall with | .sym _ _ g _ _ => g | _ => .nil
      if g.isNil then m.fail ⟨"invalid-function", [.v f]⟩ else
      call fuel 2 (((m.top S.oddCall hs.2).push f hs.1).push args ha)
    else { m with status := .fail }

/-- Return the top of the stack to the caller. -/
@[inline] def ret : M :=
  let r := m.peek 0
  let pc := (m.loc m.np).toNat
  let bp := (m.loc (m.np + 1)).toNat
  (((m.cut (m.bp - 1)).push r (m.peek_safe 0)).load bp).jump pc

/-! ## Instructions -/

def slowOp1 (o : Op1) : M := m.run1 1 fun h st s => Prim.op1 h o (st.getD (st.size - 1) .nil) (s.getD _)
def slowOp2 (o : Op2) : M := m.run1 2 fun h st s =>
  Prim.op2 h o (st.getD (st.size - 2) .nil) (st.getD (st.size - 1) .nil) (s.getD _) (s.getD _)

/-- The value of a one-argument operation in its common case, which needs no allocation. -/
@[inline] def val1 (h : Heap) (o : Op1) (a : Val) : Option Val :=
  match o with
  | .car => match h.get a with | .cons x _ => some x | _ => if a.isNil then some .nil else none
  | .cdr => match h.get a with | .cons _ x => some x | _ => if a.isNil then some .nil else none
  | .not => some (.ofBool a.isNil)
  | .consp => some (.ofBool (h.isCons a))
  | .add1 => if a.isInt then some (a.add (.ofNat 1)).1 else none
  | .sub1 => if a.isInt then some (a.sub (.ofNat 1)).1 else none
  | _ => none

theorem val1_safe {h : Heap} {o a v} (ha : h.Safe a) (e : val1 h o a = some v) : h.Safe v := by
  cases o <;> simp only [val1] at e <;> (try cases e; done)
  case car =>
    split at e
    · rename_i g; cases e; exact child_safe ha g (.inl rfl)
    · split at e <;> cases e; exact h.safe_nil
  case cdr =>
    split at e
    · rename_i g; cases e; exact child_safe ha g (.inr rfl)
    · split at e <;> cases e; exact h.safe_nil
  case not => cases e; exact h.safe_bool _
  case consp => cases e; exact h.safe_bool _
  case add1 => split at e <;> cases e; exact .inl (Val.add a _).2.1
  case sub1 => split at e <;> cases e; exact .inl (Val.sub a _).2.1

/-- The same for two arguments: integers and `eq`. -/
@[inline] def val2 (o : Op2) (a b : Val) : Option Val :=
  match o with
  | .add => if a.isInt && b.isInt then some (a.add b).1 else none
  | .sub => if a.isInt && b.isInt then some (a.sub b).1 else none
  | .mul => if a.isInt && b.isInt then some (a.mul b).1 else none
  | .lt => if a.isInt && b.isInt then some (.ofBool (a.lt b).1) else none
  | .gt => if a.isInt && b.isInt then some (.ofBool (b.lt a).1) else none
  | .le => if a.isInt && b.isInt then some (.ofBool (!(b.lt a).1)) else none
  | .ge => if a.isInt && b.isInt then some (.ofBool (!(a.lt b).1)) else none
  | .numEq => if a.isInt && b.isInt then some (.ofBool (a == b)) else none
  | .eq => some (.ofBool (a == b))
  | _ => none

theorem val2_safe {h : Heap} {o a b v} (e : val2 o a b = some v) : h.Safe v := by
  cases o <;> simp only [val2] at e <;> (try split at e) <;> cases e <;>
    first | exact h.safe_bool _ | exact .inl (Val.add a b).2.1 | exact .inl (Val.sub a b).2.1
          | exact .inl (Val.mul a b).2.1

/-- Apply `o` to the top of the stack. -/
def doOp1 (o : Op1) : M :=
  match e : val1 m.h o (m.peek 0) with
  | some v => m.top v (val1_safe (m.peek_safe 0) e)
  | none => m.slowOp1 o

def consOp : M :=
  match m with
  | ⟨h, st, is, ks, caps, pc, bp, hp, np, status, prims, inv⟩ =>
    let a := st.getD (st.size - 2) .nil
    let b := st.getD (st.size - 1) .nil
    let v := h.next
    let i := st.size - 2
    have hc : ∀ c, (Obj.cons a b).child c → h.Safe c := by
      rintro c (rfl | rfl); exacts [inv.a.getD _, inv.a.getD _]
    ⟨h.alloc (.cons a b) hc, st.pop.setIfInBounds i v, is, ks, caps, pc, bp, hp, np, status, prims,
      have i := inv.mono (alloc_ext h _ hc).le
      ⟨i.a.pop.set _ (alloc_safe h _ hc rfl), i.b, i.c⟩⟩

/-- Apply `o` to the two values on top. -/
def doOp2 (o : Op2) : M :=
  match e : val2 o (m.peek 1) (m.peek 0) with
  | some v => m.top2 v (val2_safe e)
  | none => if o = .cons then m.consOp else m.slowOp2 o

@[inline] def readBox (b : Val) (hb : m.h.Safe b) : M :=
  match e : m.h.get b with
  | .cons x _ => m.push x (child_safe hb e (.inl rfl))
  | _ => { m with status := .fail }

@[inline] def writeBox (b : Val) : M :=
  let v := m.peek 0
  m.write b (Prim.setCarF v) v (Prim.setCarF_ok v) (m.peek_safe 0)

def setSym (s v : Val) (hs : m.h.Safe s) (hv : m.h.Safe v) : M :=
  match m.h.get s with
  | .sym _ _ _ _ fl =>
    if fl &&& 2 != 0 ∧ s ≠ v then m.fail ⟨"setting-constant", [.v s]⟩
    else m.write s (setValue v) v (setValue_ok v) hv
  | _ => have _ := hs; m.fail (.wrongType "symbolp" s)

def unbindN : Nat → M → M
  | 0, m => m
  | n + 1, m => unbindN n (restoreEntry m m.hp).1

/-- Undo `n` entries of any kind, without running cleanups. -/
def dropEntries : Nat → M → M
  | 0, m => m
  | n + 1, m =>
    let hp := m.hp
    let prev := (m.ent hp 4).toNat
    let m' := if (m.ent hp 3).toNat = kBind then (restoreEntry m hp).1 else (m.cut (hp - 5)).withHp prev
    dropEntries n m'

def leave (n c : Nat) (keep : Array Nat) : M :=
  let vals := keep.map (m.loc ·)
  let m := dropEntries n m
  let m := m.cut (m.bp + c)
  if s : m.h.AllSafe vals then { m with st := m.st ++ vals, inv := ⟨m.inv.a.append s, m.inv.b, m.inv.c⟩ }
  else { m with status := .fail }

def callK (k n : Nat) : M :=
  -- Take all that is needed before the stack changes, or it would be copied.
  let size := m.st.size
  let args := m.st.extract (size - n) size
  let f := m.k k
  have ha : m.h.AllSafe args := m.inv.a.extract _ _
  have hf : m.h.Safe f := m.k_safe k
  let m1 := (m.cut (size - n)).push f hf
  call 100 n { m1 with st := m1.st ++ args, inv := ⟨m1.inv.a.append ha, m1.inv.b, m1.inv.c⟩ }

@[inline] def locI (i : Nat) : M := m.push (m.loc i) (m.loc_safe i)
@[inline] def constI (i : Nat) : M := m.push (m.k i) (m.k_safe i)

/-- Push the value of the variable `s`. -/
@[inline] def varRef (s : Val) (hk : m.h.Safe s) : M :=
    match e : m.h.get s with
    | .sym _ v _ _ _ =>
      if v == .unbound then
        if hs : isLate m.h s = true ∧ m.h.Safe S.lateValue then
          call 100 1 ((m.push S.lateValue hs.2).push s hk)
        else m.fail ⟨"void-variable", [.v s]⟩
      else m.push v (child_safe hk e (.inl rfl))
    | _ => m.fail (.wrongType "symbolp" s)

/-- Bind the variable `s` to the value in `slot`. -/
@[inline] def varBind (slot : Nat) (s : Val) (hk : m.h.Safe s) : M :=
    match e : m.h.get s with
    | .sym _ old _ _ fl =>
      if fl &&& 2 != 0 then m.fail ⟨"setting-constant", [.v s]⟩ else
      let v := m.loc slot
      let cb := curVal m.h
      let m := m.entry s old cb kBind hk (child_safe hk e (.inl rfl)) (curVal_safe m.h)
      if hv : m.h.Safe v then m.write s (setValue v) v (setValue_ok v) hv else m
    | _ => m.fail (.wrongType "symbolp" s)

/-- One instruction.  `pc` already points at the next one. -/
def exec (i : Instr) : M :=
  match i with
  | .loc i => m.locI i
  | .const i => m.constI i
  | .locOp1 i o => (m.locI i).doOp1 o
  | .locConst2 i k o => ((m.locI i).constI k).doOp2 o
  | .locLoc2 i j o => ((m.locI i).locI j).doOp2 o
  | .storeLoc i => (m.put (m.bp + i) (m.peek 0) (m.peek_safe 0)).pop
  | .jlocNil i t => if (m.loc i).isNil then m.jump t else m
  | .setLoc i => m.put (m.bp + i) (m.peek 0) (m.peek_safe 0)
  | .cap i => m.push (m.cap i) (m.cap_safe i)
  | .locBox i => m.readBox (m.loc i) (m.loc_safe i)
  | .capBox i => m.readBox (m.cap i) (m.cap_safe i)
  | .setLocBox i => m.writeBox (m.loc i)
  | .setCapBox i => m.writeBox (m.cap i)
  | .box i =>
    let v := m.loc i
    let m' := m.new (.cons v .nil) (by rintro c (rfl | rfl); exacts [m.loc_safe i, m.h.safe_nil]) rfl
    (m'.put (m'.bp + i) (m'.peek 0) (m'.peek_safe 0)).pop
  | .gref i =>
    match m.h.get (m.k i) with
    | .sym _ _ _ _ fl =>
      -- Another name of a variable, made after this code was compiled.
      if fl &&& 16 != 0 then
        (if hs : m.h.Safe (m.h.real (m.k i)) then m.varRef (m.h.real (m.k i)) hs else { m with status := .fail })
      else m.varRef (m.k i) (m.k_safe i)
    | _ => m.fail (.wrongType "symbolp" (m.k i))
  | .gset i =>
    -- A variable that is local to every buffer where it is set (flag 32): Lisp does that.
    if hs : (match m.h.get (m.k i) with | .sym _ _ _ _ fl => fl &&& 32 != 0 | _ => false) = true ∧ m.h.Safe S.setAuto ∧ hasOdd m = true then
      call 100 2 (((m.top S.setAuto hs.2.1).push (m.peek 0) (m.peek_safe 0)).push (m.k i) (m.k_safe i))
    else if hr : (match m.h.get (m.k i) with | .sym _ _ _ _ fl => fl &&& 16 != 0 | _ => false) = true ∧ m.h.Safe (m.h.real (m.k i)) then
      m.setSym (m.h.real (m.k i)) (m.peek 0) hr.2 (m.peek_safe 0)
    else m.setSym (m.k i) (m.peek 0) (m.k_safe i) (m.peek_safe 0)
  | .dbind slot i =>
    if hr : (match m.h.get (m.k i) with | .sym _ _ _ _ fl => fl &&& 16 != 0 | _ => false) = true ∧ m.h.Safe (m.h.real (m.k i)) then
      m.varBind slot (m.h.real (m.k i)) hr.2
    else m.varBind slot (m.k i) (m.k_safe i)
  | .unbind n =>
    let r := m.peek 0
    let m := unbindN n m
    if hr : m.h.Safe r then m.push r hr else m
  | .pop => m.pop
  | .dup => m.push (m.peek 0) (m.peek_safe 0)
  | .slide n =>
    let r := m.peek 0
    let k := m.st.size - 1 - n
    (m.cut k).push r (m.peek_safe 0)
  | .jmp t => m.jump t
  | .jnil t => if (m.peek 0).isNil then m.pop.jump t else m.pop
  | .jnn t => if (m.peek 0).isNil then m.pop else m.pop.jump t
  | .jnilKeep t => if (m.peek 0).isNil then m.jump t else m.pop
  | .jnnKeep t => if (m.peek 0).isNil then m.pop else m.jump t
  | .clos i cs =>
    match e : m.h.get (m.k i) with
    | .clos c _ =>
      let vals := cs.map fun | .slot i => m.loc i | .cap i => m.cap i
      m.new (.clos c vals) (by
        rintro x (hx | hx)
        · exact child_safe (m.k_safe i) e (.inl hx)
        · obtain ⟨a, _, rfl⟩ := Array.mem_map.1 hx
          cases a; exacts [m.loc_safe _, m.cap_safe _]) rfl
    | _ => { m with status := .fail }
  | .call n => call 100 n m
  | .ret => m.ret
  | .op1 o => m.doOp1 o
  | .op2 o => m.doOp2 o
  | .pushCatch t =>
    let tag := m.peek 0
    let m' := m.pop
    m'.entry tag (.ofNat t) (.ofNat m.bp) kCatch (m.peek_safe 0) (m'.h.safe_ofNat _) (m'.h.safe_ofNat _)
  | .pushCond t =>
    let conds := m.peek 0
    let m' := m.pop
    m'.entry conds (.ofNat t) (.ofNat m.bp) kCond (m.peek_safe 0) (m'.h.safe_ofNat _) (m'.h.safe_ofNat _)
  | .pushUnwind =>
    let f := m.peek 0
    let m' := m.pop
    m'.entry f .nil .nil kUnwind (m.peek_safe 0) m'.h.safe_nil m'.h.safe_nil
  | .popHandler =>
    let r := m.peek 0
    let hp := m.hp
    let prev := (m.ent hp 4).toNat
    ((m.cut (hp - 5)).withHp prev).push r (m.peek_safe 0)
  | .popUnwind =>
    let r := m.peek 0
    let hp := m.hp
    let f := m.ent hp 0
    let prev := (m.ent hp 4).toNat
    (((m.cut (hp - 5)).withHp prev).push r (m.peek_safe 0)).push f (m.ent_safe hp 0)
  | .resume =>
    let v := m.loc 0
    let t := (m.loc 1).toNat
    unwind t (m.hp + 1) (m.cut (m.bp - 1)) v (m.loc_safe 0)
  | .halt => { m with status := .done }
  | .callK k n => m.callK k n
  | .leave n c keep => m.leave n c keep

def step : M :=
  let i := m.is.getD m.pc .halt
  ({ m with pc := m.pc + 1 } : M).exec i

@[inline] def gc : M :=
  if m.h.1.debt < m.h.1.slice then m else slow m
where
  slow (m : M) : M := match m with
    | ⟨h, st, is, ks, caps, pc, bp, hp, np, status, prims, inv⟩ =>
      let ⟨h', r⟩ := h.tick st ks caps inv
      ⟨h', st, is, ks, caps, pc, bp, hp, np, status, prims, r⟩

/-- Run until the machine stops, or `fuel` instructions have passed. -/
def loop : Nat → M → M
  | 0, m => m
  | n + 1, m => match m.status with
    | .run => loop n m.gc.step
    | _ => m

/-- What a fused instruction does is what its parts do one after the other. -/
theorem locOp1_eq (i o) : m.exec (.locOp1 i o) = (m.exec (.loc i)).exec (.op1 o) := rfl
theorem locConst2_eq (i k o) :
    m.exec (.locConst2 i k o) = ((m.exec (.loc i)).exec (.const k)).exec (.op2 o) := rfl
theorem locLoc2_eq (i j o) :
    m.exec (.locLoc2 i j o) = ((m.exec (.loc i)).exec (.loc j)).exec (.op2 o) := rfl
theorem storeLoc_eq (i) : m.exec (.storeLoc i) = (m.exec (.setLoc i)).exec .pop := rfl

end M
