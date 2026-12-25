import Lemacs.Heap
import Lemacs.Chars
/-!
# Working with the heap

`Heap` bundles the data with its invariant.  Results carry two facts: everything that was
safe still is, and the value returned is safe.  Lisp functions written in Lean return an
`Out h`, so none of them can hand the program a reference the collector may free.
-/

/-- One term for each goal. -/
macro "exacts" "[" ts:term,* "]" : tactic => `(tactic| ($[exact $ts];*))

def Heap := { h : HD // h.WF }

namespace Heap

abbrev Safe (h : Heap) (v : Val) : Prop := h.1.Safe v
abbrev AllSafe (h : Heap) (a : Array Val) : Prop := h.1.AllSafe a

instance (h : Heap) (a) : Decidable (h.AllSafe a) := inferInstanceAs (Decidable (∀ v ∈ a, h.1.Safe v))

/-- The object behind a value, `free` for an integer. -/
@[inline] def get (h : Heap) (v : Val) : Obj :=
  if v.isInt then .free 0 else if hi : v.idx < h.1.objs.size then h.1.objs[v.idx] else .free 0

theorem get_some {h : Heap} {v : Val} (hv : h.Safe v) (e : v.isInt = false) :
    h.1.objs[v.idx]? = some (h.get v) := by
  rcases hv with k | k
  · rw [e] at k; cases k
  · obtain ⟨o, a, _⟩ := HD.ok_iff.1 k
    have := (Array.getElem?_eq_some_iff.1 a).1
    simp [get, e, this]

/-- With the proof that `v` is safe the read needs neither a bounds check nor a liveness check. -/
@[inline] def getSafe (h : Heap) (v : Val) (hv : h.Safe v) (e : v.isInt = false) :
    { o : Obj // o = h.get v } :=
  have hi : v.idx < h.1.objs.size := (Array.getElem?_eq_some_iff.1 (get_some hv e)).1
  ⟨h.1.objs[v.idx], by simp [get, e, hi]⟩

theorem child_safe {h : Heap} {v c : Val} {o : Obj} (hv : h.Safe v) (e : h.get v = o) (hc : o.child c) :
    h.Safe c := by
  cases i : v.isInt
  · refine h.2.closed _ _ _ (get_some hv i) (hv.resolve_left (by rw [i]; nofun)) (e ▸ hc)
  · simp [get, i] at e; subst e; exact hc.elim

/-- `h'` extends `h`: safe values stay safe, and keep their contents. -/
structure Ext (h h' : Heap) : Prop where
  safe : ∀ {v}, h.Safe v → h'.Safe v
  same : ∀ {v}, h.Safe v → h'.get v = h.get v

theorem Ext.refl (h : Heap) : Ext h h := ⟨id, fun _ => rfl⟩
theorem Ext.trans {a b c : Heap} (x : Ext a b) (y : Ext b c) : Ext a c :=
  ⟨fun h => y.safe (x.safe h), fun h => (y.same (x.safe h)).trans (x.same h)⟩

/-- `h'` comes after `h`: safe values stay safe. -/
def Le (h h' : Heap) : Prop := ∀ v, h.Safe v → h'.Safe v
theorem Le.refl (h : Heap) : Le h h := fun _ => id
theorem Le.trans {a b c : Heap} (x : Le a b) (y : Le b c) : Le a c := fun v h => y v (x v h)
theorem Ext.le {a b : Heap} (x : Ext a b) : Le a b := fun _ => x.safe
theorem AllSafe.mono {h h' : Heap} (l : Le h h') {a} (ha : h.AllSafe a) : h'.AllSafe a :=
  fun v hv => l v (ha v hv)

theorem safe_nil (h : Heap) : h.Safe .nil := h.2.three.1
theorem safe_t (h : Heap) : h.Safe .t := h.2.three.2.1
theorem safe_unbound (h : Heap) : h.Safe .unbound := h.2.three.2.2
theorem safe_bool (h : Heap) (b) : h.Safe (.ofBool b) := by
  cases b; exacts [h.safe_nil, h.safe_t]
theorem safe_int {h : Heap} {v : Val} (e : v.isInt = true) : h.Safe v := .inl e
theorem safe_ofInt (h : Heap) (n) : h.Safe (.ofInt n) := .inl (by simp)
theorem safe_ofNat (h : Heap) (n) : h.Safe (.ofNat n) := .inl (by simp)

/-! ## Arrays of safe values -/

theorem AllSafe.empty (h : Heap) : h.AllSafe #[] := fun _ h => by simp at h
theorem AllSafe.push {h : Heap} {a} (ha : h.AllSafe a) {v} (hv : h.Safe v) : h.AllSafe (a.push v) :=
  fun x hx => (Array.mem_push.1 hx).elim (ha x) (· ▸ hv)
theorem AllSafe.pop {h : Heap} {a} (ha : h.AllSafe a) : h.AllSafe a.pop := fun x hx => by
  obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.1 hx
  simp only [Array.getElem_pop]; exact ha _ (Array.getElem_mem _)
theorem AllSafe.set {h : Heap} {a} (ha : h.AllSafe a) (i) {v} (hv : h.Safe v) :
    h.AllSafe (a.setIfInBounds i v) := fun x hx => by
  rcases Array.mem_or_eq_of_mem_setIfInBounds hx with k | rfl
  exacts [ha x k, hv]
theorem AllSafe.getD {h : Heap} {a} (ha : h.AllSafe a) (i) : h.Safe (a.getD i .nil) := by
  rw [Array.getD]; split
  · exact ha _ (Array.getElem_mem _)
  · exact h.safe_nil
theorem AllSafe.extract {h : Heap} {a} (ha : h.AllSafe a) (i j) : h.AllSafe (a.extract i j) :=
  fun x hx => by
    obtain ⟨k, hk, rfl⟩ := Array.mem_iff_getElem.1 hx
    simp only [Array.getElem_extract]; exact ha _ (Array.getElem_mem _)
theorem AllSafe.append {h : Heap} {a b} (ha : h.AllSafe a) (hb : h.AllSafe b) : h.AllSafe (a ++ b) :=
  fun x hx => (Array.mem_append.1 hx).elim (ha x) (hb x)

/-! ## Allocation -/

@[inline] def alloc (h : Heap) (o : Obj) (hc : ∀ c, o.child c → h.Safe c) : Heap :=
  ⟨h.1.alloc o, (HD.alloc_spec h.2 o).wf h.2 hc⟩

/-- Where the next object goes. -/
@[inline] def next (h : Heap) : Val := .ref h.1.slot

theorem alloc_ext (h : Heap) (o hc) : Ext h (h.alloc o hc) where
  safe := (HD.alloc_spec h.2 o).le _
  same {v} hv := by
    cases i : v.isInt
    · have s := HD.alloc_spec h.2 o
      have ne : v.idx ≠ h.1.slot := fun e => by
        have := hv.resolve_left (by rw [i]; nofun); rw [e, s.notOk] at this; cases this
      have a := get_some hv i
      have b := get_some (h := h.alloc o hc) (s.le _ hv) i
      rw [show (h.alloc o hc).1.objs[v.idx]? = _ from s.other _ ne, a] at b
      exact (Option.some.inj b).symm
    · simp [get, i]
theorem alloc_safe (h : Heap) (o hc) (hf : o.isFree = false) : (h.alloc o hc).Safe h.next :=
  (HD.alloc_spec h.2 o).new_safe hf
theorem alloc_get (h : Heap) (o hc) (hf : o.isFree = false) : (h.alloc o hc).get h.next = o := by
  have b := get_some (alloc_safe h o hc hf) (Val.isInt_ref _)
  rw [show (h.alloc o hc).1.objs[h.next.idx]? = some o from by
    rw [next, Val.idx_ref]; exact (HD.alloc_spec h.2 o).at_] at b
  exact (Option.some.inj b).symm

/-- A heap that extends `h`, with a new value about which `P` holds. -/
abbrev New (h : Heap) (P : Heap → Val → Prop := fun _ _ => True) :=
  { r : Heap × Val // Ext h r.1 ∧ r.1.Safe r.2 ∧ P r.1 r.2 }

@[inline] def mk (h : Heap) (o : Obj) (hc : ∀ c, o.child c → h.Safe c) (hf : o.isFree = false) :
    h.New fun h' v => h'.get v = o :=
  -- The order matters for speed: a heap still needed after `alloc` would be copied.
  let v := h.next
  ⟨(h.alloc o hc, v), alloc_ext h o hc, alloc_safe h o hc hf, alloc_get h o hc hf⟩

/-! ## Changing objects -/

@[inline] def write (h : Heap) (r : Val) (f : Obj → Obj) (v w : Val) (hf : HD.Changes f v w)
    (hv : h.Safe v) (hw : h.Safe w) : Heap :=
  ⟨h.1.write r.idx f v w, (HD.write_spec h.1 h.2 r.idx f v w hf hv hw).1⟩
theorem write_le (h : Heap) (r f v w hf hv hw) : Le h (h.write r f v w hf hv hw) :=
  (HD.write_spec h.1 h.2 r.idx f v w hf hv hw).2

/-- A write that stores no reference needs no barrier at all, whatever the collector is doing. -/
theorem barrier_int (h : HD) {v w : Val} (hv : v.isInt = true) (hw : w.isInt = true) :
    h.barrier v w = h := by simp [HD.barrier, HD.shade, hv, hw]

/-- Data without references: strings, numbers, buffers. -/
@[inline] def poke (h : Heap) (r : Val) (f : Obj → Obj) (hf : HD.Changes f (.ofNat 0) (.ofNat 0)) : Heap :=
  ⟨{ h.1 with objs := HD.modify h.1.objs r.idx f }, by
    have := (HD.write_spec h.1 h.2 r.idx f _ _ hf (.inl (by simp)) (.inl (by simp))).1
    rwa [HD.write, barrier_int h.1 (by simp) (by simp)] at this⟩
theorem poke_le (h : Heap) (r f hf) : Le h (h.poke r f hf) := by
  have := (HD.write_spec h.1 h.2 r.idx f _ _ hf (.inl (by simp)) (.inl (by simp))).2
  rw [HD.write, barrier_int h.1 (by simp) (by simp)] at this
  exact this

/-- Fields the invariant does not mention. -/
@[inline] def tune (h : Heap) (mdata : Array Nat) (slice effort threshold : Nat) : Heap :=
  ⟨{ h.1 with mdata, slice, effort, threshold },
    ⟨h.2.size, h.2.closed, h.2.tri, h.2.clear, h.2.curs, h.2.syms, h.2.three⟩⟩
theorem tune_ext (h : Heap) (a b c d) : Ext h (h.tune a b c d) := ⟨id, fun _ => rfl⟩
def setMatch (h : Heap) (m : Array Nat) : Heap := h.tune m h.1.slice h.1.effort h.1.threshold

@[inline] def setSyn (h : Heap) (synKey : Val) (syn : Array Nat) : Heap :=
  ⟨{ h.1 with synKey, syn }, ⟨h.2.size, h.2.closed, h.2.tri, h.2.clear, h.2.curs, h.2.syms, h.2.three⟩⟩
theorem setSyn_ext (h : Heap) (a b) : Ext h (h.setSyn a b) := ⟨id, fun _ => rfl⟩

@[inline] def setHint (h : Heap) (hintKey : Val) (hints : Array (Nat × Val)) : Heap :=
  ⟨{ h.1 with hintKey, hints }, ⟨h.2.size, h.2.closed, h.2.tri, h.2.clear, h.2.curs, h.2.syms, h.2.three⟩⟩
@[inline] def setMarks (h : Heap) (marksKey : Val) (marks_ : Array (Nat × Nat × Val)) : Heap :=
  ⟨{ h.1 with marksKey, marks_ }, ⟨h.2.size, h.2.closed, h.2.tri, h.2.clear, h.2.curs, h.2.syms, h.2.three⟩⟩
theorem setMarks_ext (h : Heap) (a b) : Ext h (h.setMarks a b) := ⟨id, fun _ => rfl⟩
theorem setHint_ext (h : Heap) (a b) : Ext h (h.setHint a b) := ⟨id, fun _ => rfl⟩

/-! ## Lists

`Seg h v l t`: starting at `v` the heap holds the elements `l`, and then `t`. -/

inductive Seg (h : Heap) (v : Val) : List Val → Val → Prop
  | nil : Seg h v [] v
  | snoc {l t a d} : Seg h v l t → h.get t = .cons a d → Seg h v (l ++ [a]) d

theorem Seg.cons {h : Heap} {v a d t : Val} {l : List Val} (e : h.get v = .cons a d) (s : Seg h d l t) :
    Seg h v (a :: l) t := by
  induction s with
  | nil => exact .snoc .nil e
  | snoc _ e' ih => exact .snoc ih e'
theorem Seg.safe {h : Heap} {v t : Val} {l : List Val} (hv : h.Safe v) (s : Seg h v l t) :
    h.Safe t ∧ ∀ x ∈ l, h.Safe x := by
  induction s with
  | nil => exact ⟨hv, by simp⟩
  | snoc _ e ih =>
    refine ⟨child_safe ih.1 e (.inr rfl), fun x hx => ?_⟩
    rcases List.mem_append.1 hx with hx | hx
    · exact ih.2 x hx
    · cases List.mem_singleton.1 hx; exact child_safe ih.1 e (.inl rfl)
theorem Seg.ext {h h' : Heap} (e : Ext h h') {v t : Val} {l : List Val} (hv : h.Safe v) (s : Seg h v l t) :
    Seg h' v l t := by
  induction s with
  | nil => exact .nil
  | snoc s g ih => exact .snoc ih ((e.same (s.safe hv).1).trans g)

/-- The cells from `v` on, as far as they go. -/
structure Walk (h : Heap) (v : Val) where
  elems : Array Val
  tail : Val
  seg : Seg h v elems.toList tail

/-- Read a list.  The loop carries the proof of what it has read; `fuel` runs out only on a
circular list, because there are not more cells than slots. -/
def walk (h : Heap) (v : Val) (fuel : Nat := h.1.objs.size + 1) : Walk h v :=
  go fuel v #[] .nil
where
  go : Nat → (t : Val) → (acc : Array Val) → Seg h v acc.toList t → Walk h v
    | 0, t, acc, s => ⟨acc, t, s⟩
    | n + 1, t, acc, s =>
      match e : h.get t with
      | .cons a d => go n d (acc.push a) (by rw [Array.toList_push]; exact s.snoc e)
      | _ => ⟨acc, t, s⟩

theorem Walk.safe {h : Heap} {v : Val} (w : Walk h v) (hv : h.Safe v) : h.AllSafe w.elems :=
  fun x hx => (w.seg.safe hv).2 x (by simpa using hx)

/-- Allocate the list of `a`, ending in `t`. -/
def mkList (h : Heap) (a : Array Val) (t : Val) (ha : h.AllSafe a) (ht : h.Safe t) :
    h.New fun h' v => Seg h' v a.toList t :=
  go a.size h t (Nat.le_refl _) (.refl h) ht (by rw [List.drop_eq_nil_of_le (by simp)]; exact .nil)
where
  go : (i : Nat) → (h' : Heap) → (r : Val) → i ≤ a.size → Ext h h' → h'.Safe r →
      Seg h' r (a.toList.drop i) t → h.New fun h' v => Seg h' v a.toList t
    | 0, h', r, _, e, s, g => ⟨(h', r), e, s, by simpa using g⟩
    | i + 1, h', r, hi, e, s, g =>
      let c := Obj.cons a[i] r
      have hc : ∀ x, c.child x → h'.Safe x := by
        rintro x (rfl | rfl)
        exacts [e.safe (ha _ (Array.getElem_mem _)), s]
      have e' := alloc_ext h' c hc
      let v := h'.next
      go i (h'.alloc c hc) v (Nat.le_of_succ_le hi) (e.trans e') (alloc_safe h' c hc rfl) (by
        rw [List.drop_eq_getElem_cons (by simpa using Nat.lt_of_succ_le hi)]
        exact Seg.cons (alloc_get h' c hc rfl) (g.ext e' s))

/-! ## Symbols -/

/-- Add an interned symbol; `v` is its object. -/
def addSym (h : Heap) (name : String) (v : Val) (hv : h.Safe v) : Heap :=
  let n := h.1.syms.size
  ⟨{ h.1 with syms := h.1.syms.push v, ob := h.1.ob.insert name n },
    ⟨h.2.size, h.2.closed, h.2.tri, h.2.clear, h.2.curs, AllSafe.push (h := h) h.2.syms hv, h.2.three⟩⟩

def lookup (h : Heap) (name : String) : Option Val :=
  (h.1.ob[name]?).map fun i => h.1.syms.getD i .nil

def setValue (v : Val) : Obj → Obj
  | .sym n _ f p fl => .sym n v f p fl
  | o => o
def setFunc (f : Val) : Obj → Obj
  | .sym n v _ p fl => .sym n v f p fl
  | o => o
def setPlist (p : Val) : Obj → Obj
  | .sym n v f _ fl => .sym n v f p fl
  | o => o
theorem setValue_ok (v) : HD.Changes (setValue v) v v :=
  ⟨fun o => by cases o <;> rfl, fun o c => by cases o <;> simp only [setValue, Obj.child] <;> grind⟩
theorem setFunc_ok (v) : HD.Changes (setFunc v) v v :=
  ⟨fun o => by cases o <;> rfl, fun o c => by cases o <;> simp only [setFunc, Obj.child] <;> grind⟩
theorem setPlist_ok (v) : HD.Changes (setPlist v) v v :=
  ⟨fun o => by cases o <;> rfl, fun o c => by cases o <;> simp only [setPlist, Obj.child] <;> grind⟩

/-- A heap that comes after `h`, with a safe value. -/
abbrev After (h : Heap) := { r : Heap × Val // Le h r.1 ∧ r.1.Safe r.2 }

/-- The symbol whose value a variable has: itself, or for an alias (flag 16) the one it stands for. -/
def real (h : Heap) (s : Val) : Val := go 100 s
where
  go : Nat → Val → Val
    | 0, s => s
    | n + 1, s => match h.get s with
      | .sym _ v _ _ fl => if fl &&& 16 != 0 then go n v else s
      | _ => s

/-- Flag 1 marks a special variable, 2 a constant, 4 an uninterned symbol, 8 a value to be computed
when it is wanted, 16 another name of a variable, which is the value. -/
def intern (h : Heap) (name : String) : After h :=
  match e : h.lookup name with
  | some v => ⟨(h, v), .refl h, by
      simp only [lookup, Option.map_eq_some_iff] at e
      obtain ⟨i, _, rfl⟩ := e; exact AllSafe.getD (h := h) h.2.syms i⟩
  | none =>
    let kw := name.startsWith ":"
    let ⟨(h1, v), e1, s1, _⟩ := h.mk (.sym name .unbound .nil .nil (if kw then 3 else 0))
      (by rintro c (rfl | rfl | rfl); exacts [h.safe_unbound, h.safe_nil, h.safe_nil]) rfl
    let h2 := h1.addSym name v s1
    if kw then
      ⟨(h2.write v (setValue v) v v (setValue_ok v) s1 s1, v),
        e1.le.trans (Le.trans (b := h2) (fun _ h => h) (write_le h2 v (setValue v) v v (setValue_ok v) s1 s1)), write_le h2 v (setValue v) v v (setValue_ok v) s1 s1 _ s1⟩
    else ⟨(h2, v), fun _ h => e1.safe h, s1⟩

/-! ## Trees: results described first and allocated afterwards -/

inductive Tree
  | v (v : Val) | int (n : Int) | flo (f : Float) | str (s : String) | chars (s : Array Nat)
  /-- A string with text properties. -/
  | pstr (s : Array Nat) (props : Tree)
  | sym (s : String) | cons (a d : Tree) | list (l : List Tree) | vec (l : List Tree)
  | record (l : List Tree)
deriving Inhabited

mutual
/-- Allocate a tree.  A value inside it is checked, so a pure function needs no proof of its own. -/
def build (h : Heap) : Tree → After h
  | .v v => if s : h.Safe v then ⟨(h, v), .refl h, s⟩ else ⟨(h, .nil), .refl h, h.safe_nil⟩
  | .int n => ⟨(h, .ofInt n), .refl h, h.safe_ofInt n⟩
  | .flo f => let r := h.mk (.flo f) (fun _ => False.elim) rfl; ⟨r.1, r.2.1.le, r.2.2.1⟩
  | .str s => let r := h.mk (.str (Chars.codes s.toUTF8) .nil) (fun _ e => e ▸ h.safe_nil) rfl
              ⟨r.1, r.2.1.le, r.2.2.1⟩
  | .chars s => let r := h.mk (.str s .nil) (fun _ e => e ▸ h.safe_nil) rfl; ⟨r.1, r.2.1.le, r.2.2.1⟩
  | .pstr s p =>
    let ⟨(h1, x), l1, s1⟩ := h.build p
    let r := h1.mk (.str s x) (fun _ e => e ▸ s1) rfl
    ⟨r.1, l1.trans r.2.1.le, r.2.2.1⟩
  | .sym s => h.intern s
  | .cons a d =>
    let ⟨(h1, x), l1, s1⟩ := h.build a
    let ⟨(h2, y), l2, s2⟩ := h1.build d
    let r := h2.mk (.cons x y) (by rintro c (rfl | rfl); exacts [l2 _ s1, s2]) rfl
    ⟨r.1, (l1.trans l2).trans r.2.1.le, r.2.2.1⟩
  | .list l =>
    let ⟨h1, a, l1, s1⟩ := h.buildAll l #[] (AllSafe.empty h)
    let r := h1.mkList a .nil s1 h1.safe_nil
    ⟨r.1, l1.trans r.2.1.le, r.2.2.1⟩
  | .vec l =>
    let ⟨h1, a, l1, s1⟩ := h.buildAll l #[] (AllSafe.empty h)
    let r := h1.mk (.vec a) s1 rfl
    ⟨r.1, l1.trans r.2.1.le, r.2.2.1⟩
  | .record l =>
    let ⟨h1, a, l1, s1⟩ := h.buildAll l #[] (AllSafe.empty h)
    let r := h1.mk (.record a) s1 rfl
    ⟨r.1, l1.trans r.2.1.le, r.2.2.1⟩

def buildAll (h : Heap) : List Tree → (acc : Array Val) → h.AllSafe acc →
    (h' : Heap) ×' (a : Array Val) ×' (_ : Le h h') ×' h'.AllSafe a
  | [], acc, s => ⟨h, acc, .refl h, s⟩
  | t :: ts, acc, s =>
    let ⟨(h1, x), l1, s1⟩ := h.build t
    let ⟨h2, a, l2, s2⟩ := h1.buildAll ts (acc.push x) ((s.mono l1).push s1)
    ⟨h2, a, l1.trans l2, s2⟩
end

/-- What a function that keeps its source shows as elements: arguments, body, captured variables
with their values, nothing, documentation, and the interactive form.  The compiler leaves
`[ARGS BODY DOC INTERACTIVE FLAGS SYMBOL PLACE ...]` as constant 0 of such a function; a place is
twice the index of the captured value, plus one if the value is in a box.  `FLAGS` has 1 for
lexical binding and 2 for a function with an interactive form. -/
def parts (h : Heap) (c : Code) (caps : Array Val) : Option (List Tree) :=
  match h.get (c.ks.getD 0 .nil) with
  | .vec a =>
    let v (i : Nat) := a.getD i .nil
    -- A function of Emacs: `[%bc ARGS CODE CONSTANTS DEPTH DOC INTERACTIVE]`.
    if (match h.get (v 0) with | .sym n _ _ _ _ => n == "%bc" | _ => false) then some ((a.toList.drop 1).map .v) else
    let flags := (v 4).toNat
    let vars := (List.range ((a.size - 5) / 2)).map fun i =>
      let k := (v (2 * i + 6)).toNat
      let x := caps.getD (k / 2) .nil
      let x := if k % 2 = 1 then (match h.get x with | .cons y _ => y | _ => .nil) else x
      Tree.cons (.v (v (2 * i + 5))) (.v x)
    let env := if flags % 2 = 0 then .v .nil else if vars.isEmpty then .list [.v .t] else .list vars
    let more := if flags / 2 % 2 = 1 then [.v .nil, .v (v 2), .v (v 3)]
      else if (v 2).isNil then [] else [.v .nil, .v (v 2)]
    some (.v (v 0) :: .v (v 1) :: env :: more)
  | _ => none

/-- The argument list of a function. -/
def arglist (h : Heap) (c : Code) : Val :=
  let k := c.ks.getD 0 .nil
  match h.get k with | .vec a => if (match h.get (a.getD 0 .nil) with | .sym n _ _ _ _ => n == "%bc" | _ => false) then a.getD 1 .nil else a.getD 0 .nil | _ => k

def initialData : HD where
  objs := #[.sym "nil" .nil .nil .nil 3, .sym "t" .t .nil .nil 3, .sym "unbound" .unbound .nil .nil 3]
  marks := .mk #[0, 0, 0]
  cursor := 3
  used := 3
  freeHd := 3
  syms := #[.nil, .t]
  ob := (Std.HashMap.emptyWithCapacity 4096).insertMany [("nil", 0), ("t", 1)]

/-- The empty heap with `nil`, `t` and the unbound mark in the first three slots. -/
def initial : Heap :=
  ⟨initialData, by
    have ok : ∀ i, i < 3 → initialData.ok i = true := by
      intro i hi
      match i, hi with
      | 0, _ | 1, _ | 2, _ => simp [HD.ok, initialData, Obj.isFree]
    refine ⟨rfl, ?_, nofun, ?_, Nat.le_refl _, ?_, ?_⟩
    · intro i x c hi _ hc
      match i with
      | 0 | 1 | 2 =>
        cases hi; rcases hc with rfl | rfl | rfl <;> exact .inr (ok _ (by decide))
      | i + 3 => simp [initialData] at hi
    · intro _ i hi
      match i, hi with
      | 0, _ | 1, _ | 2, _ => rfl
    · intro v hv
      have hv : v = .nil ∨ v = .t := by simpa [initialData] using hv
      rcases hv with rfl | rfl <;> exact .inr (ok _ (by decide))
    · exact ⟨.inr (ok 0 (by decide)), .inr (ok 1 (by decide)), .inr (ok 2 (by decide))⟩⟩

end Heap

/-! ## Results of functions written in Lean -/

inductive Out (h : Heap)
  | ok (h' : Heap) (v : Val) (le : h.Le h') (s : h'.Safe v)
  /-- Signal the error `tag` with `data`. -/
  | err (h' : Heap) (tag data : Val) (le : h.Le h') (s : h'.Safe tag ∧ h'.Safe data)

namespace Out
@[inline] def val {h : Heap} (v : Val) (s : h.Safe v) : Out h := .ok h v (.refl h) s
@[inline] def ofAfter {h : Heap} (r : h.After) : Out h := .ok r.1.1 r.1.2 r.2.1 r.2.2
@[inline] def ofNew {h : Heap} {P} (r : h.New P) : Out h := .ok r.1.1 r.1.2 r.2.1.le r.2.2.1
@[inline] def bool {h : Heap} (b : Bool) : Out h := .val (.ofBool b) (h.safe_bool b)
@[inline] def int {h : Heap} (n : Int) : Out h := .val (.ofInt n) (h.safe_ofInt n)
/-- Change an object, and return a value that was safe before. -/
@[inline] def wrote {h : Heap} (r : Val) (f : Obj → Obj) (v w : Val) (hf : HD.Changes f v w) (hv : h.Safe v)
    (hw : h.Safe w) (x : Val) (hx : h.Safe x) : Out h :=
  .ok (h.write r f v w hf hv hw) x (h.write_le r f v w hf hv hw) (h.write_le r f v w hf hv hw x hx)
@[inline] def poked {h : Heap} (r : Val) (f : Obj → Obj) (hf : HD.Changes f (.ofNat 0) (.ofNat 0)) (x : Val)
    (hx : h.Safe x) : Out h := .ok (h.poke r f hf) x (h.poke_le r f hf) (h.poke_le r f hf x hx)
def after {h h' : Heap} (l : h.Le h') : Out h' → Out h
  | .ok h2 v le s => .ok h2 v (l.trans le) s
  | .err h2 t d le s => .err h2 t d (l.trans le) s
end Out

/-- An error, before it is allocated. -/
structure Err where
  tag : String
  data : List Heap.Tree := []

namespace Err
def wrongType (pred : String) (v : Val) : Err := ⟨"wrong-type-argument", [.sym pred, .v v]⟩
def msg (s : String) : Err := ⟨"error", [.str s]⟩
def range (l : List Heap.Tree) : Err := ⟨"args-out-of-range", l⟩
def raise {h : Heap} (e : Err) : Out h :=
  let ⟨(h1, t), l1, s1⟩ := h.build (.sym e.tag)
  let ⟨(h2, d), l2, s2⟩ := h1.build (.list e.data)
  .err h2 t d (l1.trans l2) ⟨l2 _ s1, s2⟩
end Err

/-- What a function that only reads the heap returns. -/
abbrev Res := Except Err Heap.Tree
def Res.out {h : Heap} : Res → Out h
  | .ok t => .ofAfter (h.build t)
  | .error e => e.raise

/-- One collector slice.  The roots are what the machine holds: its stack, the constants and
the captured variables of the running function. -/
structure Roots (h : Heap) (a b c : Array Val) : Prop where
  a : h.AllSafe a
  b : h.AllSafe b
  c : h.AllSafe c

theorem Roots.mono {h h' : Heap} (l : h.Le h') {a b c} (r : Roots h a b c) : Roots h' a b c :=
  ⟨r.a.mono l, r.b.mono l, r.c.mono l⟩

namespace Heap

def marked (h : Heap) (a : Array Val) : Bool := a.all fun v => v.isInt || h.1.mark v.idx
theorem marked_iff {h : Heap} {a} : h.marked a = true ↔ ∀ v ∈ a, h.1.Marked v := by
  simp only [marked, HD.Marked, Array.all_eq_true_iff_forall_mem, Bool.or_eq_true]

/-- Grey the roots that are still white. -/
def shadeRoots (h : Heap) (m : h.1.marking = true) (a : Array Val) :
    { h' : Heap // Le h h' ∧ h'.1.marking = true } :=
  if s : ∀ v ∈ a, v.isInt = false → v.idx < h.1.marks.size then
    have g := (HD.shadeAll_spec a h.1 s).1
    ⟨⟨h.1.shadeAll a, g.wf m h.2⟩, g.le m, g.marking.trans m⟩
  else ⟨h, .refl h, m⟩

/-- The amount of work done for one unit of allocation bounds the pause: `fuel` units. -/
def collect (h : Heap) (a b c : Array Val) (r : Roots h a b c) : (fuel : Nat) →
    { h' : Heap // Roots h' a b c }
  | 0 => ⟨h, r⟩
  | n + 1 =>
    if m : h.1.marking = true then
      if g : h.1.grays.size ≠ 0 then
        let w := match h.1.grays[h.1.grays.size - 1]? with
          | some i => match h.1.objs[i]? with | some o => o.weight | none => 0
          | none => 0
        have sp := HD.markStep_spec h.1 h.2 m g
        let h' : Heap := ⟨h.1.markStep g, sp.1⟩
        collect h' a b c (Roots.mono (h' := h') sp.2 r) (n - w)
      else if k : h.marked a = true ∧ h.marked b = true ∧ h.marked c = true ∧ h.marked h.1.syms = true ∧
          h.marked #[.nil, .t, .unbound] = true then
        have three := marked_iff.1 k.2.2.2.2
        have sp := HD.finish_spec h.1 h.2 m (by omega) (marked_iff.1 k.2.2.2.1)
          ⟨three _ (by simp), three _ (by simp), three _ (by simp)⟩
        collect ⟨h.1.finish, sp.1⟩ a b c
          ⟨fun v hv => sp.2 v (r.a v hv) (marked_iff.1 k.1 v hv),
           fun v hv => sp.2 v (r.b v hv) (marked_iff.1 k.2.1 v hv),
           fun v hv => sp.2 v (r.c v hv) (marked_iff.1 k.2.2.1 v hv)⟩ n
      else
        let ⟨h1, l1, m1⟩ := h.shadeRoots m a
        let ⟨h2, l2, m2⟩ := h1.shadeRoots m1 b
        let ⟨h3, l3, m3⟩ := h2.shadeRoots m2 c
        let ⟨h4, l4, m4⟩ := h3.shadeRoots m3 h3.1.syms
        let ⟨h5, l5, _⟩ := h4.shadeRoots m4 #[.nil, .t, .unbound]
        collect h5 a b c (r.mono (((l1.trans l2).trans l3).trans (l4.trans l5))) n
    else if hc : h.1.cursor < h.1.objs.size then
      have sp := HD.sweepStep_spec h.1 h.2 (by simpa using m) hc
      collect ⟨h.1.sweepStep hc, sp.1⟩ a b c (Roots.mono (h' := ⟨h.1.sweepStep hc, sp.1⟩) sp.2 r) n
    else ⟨h, r⟩

/-- Start a cycle if the collector rests. -/
def begin (h : Heap) : { h' : Heap // Le h h' } :=
  if c : h.1.marking = false ∧ h.1.cursor = h.1.objs.size then
    have sp := HD.start_spec h.1 h.2 c.1 c.2
    ⟨⟨h.1.start, sp.1⟩, sp.2⟩
  else ⟨h, .refl h⟩

def resting (h : Heap) : Bool := !h.1.marking && h.1.cursor == h.1.objs.size

def noDebt (h : Heap) : { h' : Heap // Le h h' } :=
  ⟨⟨{ h.1 with debt := 0 }, ⟨h.2.size, h.2.closed, h.2.tri, h.2.clear, h.2.curs, h.2.syms, h.2.three⟩⟩, fun _ => id⟩

/-- The slice run between two instructions once `slice` objects have been allocated. -/
def tick (h : Heap) (a b c : Array Val) (r : Roots h a b c) : { h' : Heap // Roots h' a b c } :=
  -- New objects are grey and cost at most their charge; with `effort` 2 or more the slice
  -- does that and as much again, so marking ends however fast the program allocates.
  let work := h.1.debt * max 2 h.1.effort
  let ⟨h, l⟩ := h.noDebt
  have r := r.mono l
  if h.resting then
    if h.1.fresh < max h.1.threshold h.1.used then ⟨h, r⟩
    else let ⟨h, l⟩ := h.begin; h.collect a b c (r.mono l) work
  else h.collect a b c r work

end Heap
