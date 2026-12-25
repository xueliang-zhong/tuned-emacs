import Lemacs.Obj
import Lemacs.Bits
import Std.Data.HashMap
/-!
# The heap and its incremental collector

The collector is a tri-colour mark and sweep that works in small slices between two
instructions.  `Heap` is a subtype: a heap *is* data with a proof of `WF`, so an operation
that could leave a dangling reference, lose a black-to-white edge, or free something in use
does not type check.  There is no separate correctness proof to fall out of date.

* `ok i`   slot `i` holds an object the collector has not condemned.
* `Safe v` `v` is an integer or refers to such a slot.
* `h ≼ h'` everything safe in `h` is safe in `h'`.
-/

structure HD where
  objs : Array Obj := #[]
  /-- During marking: reached.  During sweeping: reached, and not swept yet. -/
  marks : ByteArray := .empty
  /-- Marked objects whose children are still to be marked. -/
  grays : Array Nat := #[]
  marking : Bool := false
  /-- Slots below the cursor are swept.  A cursor at the end means the collector rests. -/
  cursor : Nat := 0
  freeHd : Nat := 0
  syms : Array Val := #[]
  ob : Std.HashMap String Nat := {}
  /-- Charges for allocations since the collector last worked, and since the last cycle began. -/
  debt : Nat := 0
  fresh : Nat := 0
  used : Nat := 0
  cycles : Nat := 0
  /-- Knobs: charges per slice, work per charge, and charges allowed before a cycle. -/
  slice : Nat := 8192
  effort : Nat := 4
  threshold : Nat := 400000
  /-- Match data of the last search: `2n` positions, encoded plus one so that 0 is none. -/
  mdata : Array Nat := #[]
  /-- The syntax table whose first characters are in `syn`; only a program that keeps it may set it. -/
  synKey : Val := .nil
  syn : Array Nat := #[]
  /-- Cells of the property list `hintKey` of a buffer with the places where their intervals begin, in
  order: see `Props.near`. -/
  hintKey : Val := .nil
  hints : Array (Nat × Val) := #[]
  /-- The ranges of the property list `marksKey` of a buffer that have the property `syntax-table`, or a
  `category` that may have it, in order: see `Props.marks`. -/
  marksKey : Val := .nil
  marks_ : Array (Nat × Nat × Val) := #[]

namespace HD

@[inline] def mark (h : HD) (i : Nat) : Bool := Bits.get h.marks i

@[inline] def ok (h : HD) (i : Nat) : Bool :=
  if hi : i < h.objs.size then
    !h.objs[i].isFree && (h.marking || decide (i < h.cursor) || h.mark i)
  else false

def Safe (h : HD) (v : Val) : Prop := v.isInt = true ∨ h.ok v.idx = true
instance (h v) : Decidable (Safe h v) := inferInstanceAs (Decidable (_ ∨ _))

def Marked (h : HD) (v : Val) : Prop := v.isInt = true ∨ h.mark v.idx = true
instance (h v) : Decidable (Marked h v) := inferInstanceAs (Decidable (_ ∨ _))

def AllSafe (h : HD) (a : Array Val) : Prop := ∀ v ∈ a, h.Safe v

structure WF (h : HD) : Prop where
  size : h.marks.size = h.objs.size
  /-- No dangling reference, except in what is already condemned. -/
  closed : ∀ (i : Nat) (o : Obj) c, h.objs[i]? = some o → h.ok i → o.child c → h.Safe c
  /-- The tri-colour invariant. -/
  tri : h.marking → ∀ (i : Nat) (o : Obj), h.objs[i]? = some o → h.mark i → i ∈ h.grays ∨ ∀ c, o.child c → h.Marked c
  clear : h.marking = false → ∀ i, i < h.cursor → h.mark i = false
  curs : h.cursor ≤ h.objs.size
  syms : h.AllSafe h.syms
  three : h.Safe .nil ∧ h.Safe .t ∧ h.Safe .unbound

def Le (h h' : HD) : Prop := ∀ v, h.Safe v → h'.Safe v

theorem ok_iff {h : HD} {i : Nat} : h.ok i = true ↔
    ∃ o, h.objs[i]? = some o ∧ o.isFree = false ∧ (h.marking ∨ i < h.cursor ∨ h.mark i) := by
  unfold ok; split
  · simp_all [or_assoc]
  · rename_i h1; simp [Array.getElem?_eq_none (Nat.le_of_not_lt h1)]

theorem safe_int {h : HD} {v : Val} (e : v.isInt = true) : h.Safe v := .inl e

/-! ## Allocation -/

@[inline] def slot (h : HD) : Nat :=
  if hi : h.freeHd < h.objs.size then
    if (h.objs[h.freeHd]).isFree then h.freeHd else h.objs.size
  else h.objs.size

/-- Out of line for the same reason as `modify` below: the caller must be done with `h`. -/
@[noinline] def alloc (h : HD) (o : Obj) : HD :=
  if hi : h.freeHd < h.objs.size then
    match h.objs[h.freeHd] with
    | .free nx =>
      { h with
        objs := h.objs.set h.freeHd o
        marks := Bits.set h.marks h.freeHd (h.marking || decide (h.cursor ≤ h.freeHd))
        grays := if h.marking then h.grays.push h.freeHd else h.grays
        freeHd := nx, debt := h.debt + o.charge, fresh := h.fresh + o.charge, used := h.used + 1 }
    | _ => grow h o
  else grow h o
where
  grow (h : HD) (o : Obj) : HD :=
    let n := h.objs.size
    if h.marking then
      { h with objs := h.objs.push o, marks := Bits.push h.marks true, grays := h.grays.push n
               debt := h.debt + o.charge, fresh := h.fresh + o.charge, used := h.used + 1 }
    else
      { h with objs := h.objs.push o, marks := Bits.push h.marks (decide (h.cursor ≠ n))
               cursor := if h.cursor = n then n + 1 else h.cursor
               debt := h.debt + o.charge, fresh := h.fresh + o.charge, used := h.used + 1 }

/-- What allocation does, whichever way it finds its slot. -/
structure AllocSpec (h : HD) (o : Obj) (h' : HD) : Prop where
  size : h'.marks.size = h'.objs.size
  marking : h'.marking = h.marking
  syms : h'.syms = h.syms
  at_ : h'.objs[h.slot]? = some o
  other : ∀ j, j ≠ h.slot → h'.objs[j]? = h.objs[j]?
  mark : ∀ j, j ≠ h.slot → h'.mark j = h.mark j
  new : h'.marking = true → h.slot ∈ h'.grays
  grays : ∀ j ∈ h.grays, j ∈ h'.grays
  cursor : ∀ j, j ≠ h.slot → (j < h'.cursor ↔ j < h.cursor)
  slotOk : h'.marking = true ∨ h.slot < h'.cursor ∨ h'.mark h.slot = true
  slotClear : h'.marking = false → h.slot < h'.cursor → h'.mark h.slot = false
  curs : h'.cursor ≤ h'.objs.size
  notOk : h.ok h.slot = false
  newMark : h'.marking = true → h'.mark h.slot = true

theorem grow_spec {h : HD} (w : h.WF) (o : Obj) (e : h.slot = h.objs.size) :
    AllocSpec h o (alloc.grow h o) := by
  have hc := w.curs
  have hs := w.size
  have no : h.ok h.slot = false := by simp [ok, e]
  unfold alloc.grow
  split <;> rename_i hm
  · constructor <;> simp_all [mark, Bits.get_push, Array.getElem?_push] <;> omega
  · have hm : h.marking = false := by simpa using hm
    constructor <;> simp_all [mark, Bits.get_push, Array.getElem?_push] <;>
      (try split) <;> (try intros) <;> omega

theorem alloc_spec {h : HD} (w : h.WF) (o : Obj) : AllocSpec h o (h.alloc o) := by
  have hc := w.curs
  have hs := w.size
  unfold alloc
  split
  · rename_i hi
    split
    · rename_i nx e
      have es : h.slot = h.freeHd := by simp [slot, hi, e, Obj.isFree]
      have no : h.ok h.slot = false := by simp [ok, es, hi, e, Obj.isFree]
      constructor <;> simp_all [mark, Bits.get_set, Array.getElem?_set] <;>
        (try split) <;> (try intros) <;> (try simp_all) <;> (try omega)
    · rename_i ne
      refine grow_spec w o ?_
      simp only [slot, hi, dite_true]
      split
      · rename_i f; revert f ne; cases h.objs[h.freeHd] <;> simp [Obj.isFree]
      · rfl
  · rename_i hi; exact grow_spec w o (by simp [slot, hi])

section
variable {h h' : HD} {o : Obj}

theorem AllocSpec.ok_other (s : AllocSpec h o h') {j} (ne : j ≠ h.slot) : h'.ok j = h.ok j := by
  rw [Bool.eq_iff_iff, ok_iff, ok_iff, s.other j ne, s.mark j ne, s.marking, s.cursor j ne]

theorem AllocSpec.le (s : AllocSpec h o h') : h.Le h' := fun v hv => hv.imp id fun hv => by
  have ne : v.idx ≠ h.slot := fun e => by rw [e, s.notOk] at hv; cases hv
  rw [s.ok_other ne]; exact hv

theorem AllocSpec.new_safe (s : AllocSpec h o h') (hf : o.isFree = false) :
    h'.Safe (.ref h.slot) := .inr <| by
  rw [Val.idx_ref, ok_iff]
  exact ⟨o, s.at_, hf, s.slotOk⟩

theorem AllocSpec.wf (s : AllocSpec h o h') (w : h.WF) 
    (hc : ∀ c, o.child c → h.Safe c) : h'.WF where
  size := s.size
  closed i x c hi hok hx := by
    by_cases e : i = h.slot
    · subst e; rw [s.at_] at hi; cases hi; exact s.le _ (hc c hx)
    · rw [s.other i e] at hi; rw [s.ok_other e] at hok
      exact s.le _ (w.closed i x c hi hok hx)
  tri hm i x hi hk := by
    by_cases e : i = h.slot
    · subst e; exact .inl (s.new hm)
    · rw [s.other i e] at hi; rw [s.mark i e] at hk
      refine (w.tri (s.marking ▸ hm) i x hi hk).imp (s.grays i) fun H c hc => (H c hc).imp id ?_
      intro k
      by_cases e : c.idx = h.slot
      · rw [e]; exact s.newMark hm
      · rw [s.mark _ e]; exact k
  clear hm i hi := by
    by_cases e : i = h.slot
    · subst e; exact s.slotClear hm hi
    · rw [s.mark i e]; exact w.clear (s.marking ▸ hm) i ((s.cursor i e).1 hi)
  curs := s.curs
  syms v hv := s.le v (w.syms v (s.syms ▸ hv))
  three := ⟨s.le _ w.three.1, s.le _ w.three.2.1, s.le _ w.three.2.2⟩
end

/-! ## Marking, and the write barrier -/

@[inline] def shade (h : HD) (v : Val) : HD :=
  if v.isInt then h else
  if h.mark v.idx then h else
  if v.idx < h.marks.size then
    { h with marks := Bits.set h.marks v.idx true, grays := h.grays.push v.idx }
  else h

/-- `h'` is `h` with more objects marked, every new one of them grey. -/
structure Grows (h h' : HD) : Prop where
  objs : h'.objs = h.objs
  size : h'.marks.size = h.marks.size
  marking : h'.marking = h.marking
  cursor : h'.cursor = h.cursor
  syms : h'.syms = h.syms
  mono : ∀ i, h.mark i = true → h'.mark i = true
  grays : ∀ i ∈ h.grays, i ∈ h'.grays
  new : ∀ i, h'.mark i = true → h.mark i = true ∨ i ∈ h'.grays

theorem Grows.refl (h : HD) : Grows h h := by constructor <;> simp_all
theorem Grows.trans {a b c : HD} (x : Grows a b) (y : Grows b c) : Grows a c where
  objs := y.objs.trans x.objs
  size := y.size.trans x.size
  marking := y.marking.trans x.marking
  cursor := y.cursor.trans x.cursor
  syms := y.syms.trans x.syms
  mono i h := y.mono i (x.mono i h)
  grays i h := y.grays i (x.grays i h)
  new i h := (y.new i h).elim (fun h => (x.new i h).imp id (y.grays i)) .inr
theorem Grows.marked {a b : HD} (x : Grows a b) {v} (h : a.Marked v) : b.Marked v :=
  h.imp id (x.mono _)

theorem shade_grows (h : HD) (v : Val) : Grows h (h.shade v) := by
  unfold shade
  split; · exact .refl h
  split; · exact .refl h
  split
  · constructor <;> simp_all [mark, Bits.get_set]
    rintro i (rfl | h) <;> simp_all
  · exact .refl h

theorem shade_marked (h : HD) (v : Val) (hv : v.isInt = false → v.idx < h.marks.size) :
    (h.shade v).Marked v := by
  unfold shade Marked
  split; · simp_all
  split; · simp_all
  split <;> simp_all [mark, Bits.get_set]

theorem Grows.wf {h h' : HD} (g : Grows h h') (m : h.marking = true) (w : h.WF) : h'.WF := by
  have okEq : ∀ i, h'.ok i = h.ok i := fun i => by
    rw [Bool.eq_iff_iff, ok_iff, ok_iff, g.objs, g.marking]; simp [m]
  have sf : ∀ v, h'.Safe v ↔ h.Safe v := fun v => by unfold Safe; rw [okEq]
  refine ⟨by rw [g.size, g.objs, w.size], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i o c hi hk hc; rw [g.objs] at hi; rw [okEq] at hk
    exact (sf c).2 (w.closed i o c hi hk hc)
  · intro _ i o hi hk; rw [g.objs] at hi
    rcases g.new i hk with k | k
    · exact (w.tri m i o hi k).imp (g.grays i) fun H c hc => g.marked (H c hc)
    · exact .inl k
  · intro hm; rw [g.marking, m] at hm; cases hm
  · rw [g.cursor, g.objs]; exact w.curs
  · intro v hv; rw [g.syms] at hv; exact (sf v).2 (w.syms v hv)
  · simp only [sf]; exact w.three

theorem Grows.le {h h' : HD} (g : Grows h h') (m : h.marking = true) : h.Le h' := fun v hv => by
  refine hv.imp id fun hv => ?_
  rw [ok_iff] at hv ⊢; rw [g.objs, g.marking]
  obtain ⟨o, a, b, _⟩ := hv; exact ⟨o, a, b, .inl m⟩

@[inline] def barrier (h : HD) (v w : Val) : HD :=
  if h.marking then (h.shade v).shade w else h

/-- Changing an object: `f` may keep references the object has, and add `v` and `w`. -/
structure Changes (f : Obj → Obj) (v w : Val) : Prop where
  free : ∀ o, (f o).isFree = o.isFree
  child : ∀ o c, (f o).child c → o.child c ∨ c = v ∨ c = w

/-- `Array.modify`, kept out of line: inlined, a branch in `f` would delay the release of the old
heap record until after the change, and the change would then copy the object table. -/
@[noinline] def modify (a : Array Obj) (i : Nat) (f : Obj → Obj) : Array Obj := a.modify i f

@[inline] def write (h : HD) (i : Nat) (f : Obj → Obj) (v w : Val) : HD :=
  let h := h.barrier v w
  { h with objs := modify h.objs i f }

theorem barrier_spec (h : HD) (w : h.WF) (v u : Val) (hv : h.Safe v) (hu : h.Safe u) :
    (h.barrier v u).WF ∧ h.Le (h.barrier v u) ∧ (h.barrier v u).objs = h.objs ∧
    ((h.barrier v u).marking = true → (h.barrier v u).Marked v ∧ (h.barrier v u).Marked u) := by
  have lt : ∀ x, h.Safe x → x.isInt = false → x.idx < h.marks.size := fun x hx e => by
    rcases hx with k | k
    · rw [e] at k; cases k
    · rw [ok_iff] at k; obtain ⟨o, k, _⟩ := k
      rw [w.size]; exact (Array.getElem?_eq_some_iff.1 k).1
  unfold barrier; split
  · rename_i m
    have g1 := shade_grows h v
    have g2 := shade_grows (h.shade v) u
    have g := g1.trans g2
    refine ⟨g.wf m w, g.le m, g.objs, fun _ => ⟨g2.marked (shade_marked h v (lt v hv)), ?_⟩⟩
    exact shade_marked _ _ (by rw [g1.size]; exact lt u hu)
  · rename_i m; exact ⟨w, fun _ => id, rfl, fun m' => absurd m' m⟩

theorem write_ok (h : HD) (i j : Nat) (f : Obj → Obj) (v w : Val) (hf : Changes f v w) :
    (h.write i f v w).ok j = (h.barrier v w).ok j := by
  rw [Bool.eq_iff_iff, ok_iff, ok_iff]
  simp only [write, modify, mark, Array.getElem?_modify]
  by_cases e : i = j
  · subst e
    cases (h.barrier v w).objs[i]? <;> simp [hf.free]
  · simp [e]

theorem write_spec (h : HD) (wf : h.WF) (i : Nat) (f : Obj → Obj) (v w : Val)
    (hf : Changes f v w) (hv : h.Safe v) (hw : h.Safe w) :
    (h.write i f v w).WF ∧ h.Le (h.write i f v w) := by
  obtain ⟨bw, ble, bo, bm⟩ := barrier_spec h wf v w hv hw
  have sf : ∀ x, (h.write i f v w).Safe x ↔ (h.barrier v w).Safe x := fun x => by
    unfold Safe; rw [write_ok h i _ f v w hf]
  have old : ∀ (j : Nat) o', (h.write i f v w).objs[j]? = some o' → ∃ o, (h.barrier v w).objs[j]? = some o ∧
      ∀ c, o'.child c → o.child c ∨ (c = v ∨ c = w) := by
    intro j o' hj
    simp only [write, modify, Array.getElem?_modify] at hj
    split at hj
    · obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.1 hj; exact ⟨o, ho, hf.child o⟩
    · exact ⟨o', hj, fun c => .inl⟩
  refine ⟨⟨?_, ?_, ?_, bw.clear, ?_, ?_, ?_⟩, fun x hx => (sf x).2 (ble x hx)⟩
  · simpa [write, modify] using bw.size
  · intro j o' c hj hk hc
    obtain ⟨o, ho, H⟩ := old j o' hj
    rw [write_ok h i _ f v w hf] at hk
    rw [sf]
    rcases H c hc with k | rfl | rfl
    · exact bw.closed j o c ho hk k
    · exact ble _ hv
    · exact ble _ hw
  · intro m j o' hj hk
    obtain ⟨o, ho, H⟩ := old j o' hj
    refine (bw.tri m j o ho hk).imp id fun K c hc => ?_
    rcases H c hc with k | rfl | rfl
    · exact K c k
    · exact (bm m).1
    · exact (bm m).2
  · simpa [write, modify] using bw.curs
  · exact fun x hx => (sf x).2 (bw.syms x hx)
  · simp only [sf]; exact bw.three

/-! ## The collector -/

def shadeAll (h : HD) (a : Array Val) : HD := a.foldl shade h

theorem shadeList_spec (l : List Val) : ∀ h : HD,
    (∀ v ∈ l, v.isInt = false → v.idx < h.marks.size) →
    Grows h (l.foldl shade h) ∧ ∀ v ∈ l, (l.foldl shade h).Marked v := by
  induction l with
  | nil => exact fun h _ => ⟨.refl h, by simp⟩
  | cons a l ih =>
    intro h hl
    have g := shade_grows h a
    obtain ⟨g', m⟩ := ih (h.shade a) fun v hv => by rw [g.size]; exact hl v (.tail _ hv)
    refine ⟨g.trans g', fun v hv => ?_⟩
    rcases List.mem_cons.1 hv with rfl | hv
    · exact g'.marked (shade_marked h _ (hl _ (.head _)))
    · exact m v hv

theorem shadeAll_spec (a : Array Val) (h : HD) (ha : ∀ v ∈ a, v.isInt = false → v.idx < h.marks.size) :
    Grows h (h.shadeAll a) ∧ ∀ v ∈ a, (h.shadeAll a).Marked v := by
  unfold shadeAll; rw [← Array.foldl_toList]
  have := shadeList_spec a.toList h (by simpa using ha)
  simpa using this

/-- Mark the children of an object. -/
def scan (h : HD) : Obj → HD
  | .cons a d => (h.shade a).shade d
  | .sym _ v f p _ => ((h.shade v).shade f).shade p
  | .vec a | .record a => h.shadeAll a
  | .clos k c => (h.shadeAll k.ks).shadeAll c
  | .hash t => ((h.shadeAll t.keys).shadeAll t.vals).shade t.weak
  | .marker b _ => h.shade b
  | .str _ p | .buf _ p => h.shade p
  | _ => h

theorem scan_spec (h : HD) (o : Obj) (ho : ∀ c, o.child c → c.isInt = false → c.idx < h.marks.size) :
    Grows h (h.scan o) ∧ ∀ c, o.child c → (h.scan o).Marked c := by
  cases o <;> simp only [scan, Obj.child] at ho ⊢
  case cons a d =>
    have g1 := shade_grows h a
    have g2 := shade_grows (h.shade a) d
    refine ⟨g1.trans g2, ?_⟩
    rintro c (rfl | rfl)
    · exact g2.marked (shade_marked _ _ (ho _ (.inl rfl)))
    · exact shade_marked _ _ (by rw [g1.size]; exact ho _ (.inr rfl))
  case sym n v f p fl =>
    have g1 := shade_grows h v
    have g2 := shade_grows (h.shade v) f
    have g3 := shade_grows ((h.shade v).shade f) p
    refine ⟨(g1.trans g2).trans g3, ?_⟩
    rintro c (rfl | rfl | rfl)
    · exact g3.marked (g2.marked (shade_marked _ _ (ho _ (.inl rfl))))
    · exact g3.marked (shade_marked _ _ (by rw [g1.size]; exact ho _ (.inr (.inl rfl))))
    · exact shade_marked _ _ (by rw [g2.size, g1.size]; exact ho _ (.inr (.inr rfl)))
  case vec a => exact shadeAll_spec a h ho
  case record a => exact shadeAll_spec a h ho
  case clos k cs =>
    obtain ⟨g1, m1⟩ := shadeAll_spec k.ks h fun v hv => ho v (.inl hv)
    obtain ⟨g2, m2⟩ := shadeAll_spec cs (h.shadeAll k.ks) fun v hv => by
      rw [g1.size]; exact ho v (.inr hv)
    exact ⟨g1.trans g2, fun c hc => hc.elim (fun hc => g2.marked (m1 c hc)) (m2 c)⟩
  case hash t =>
    obtain ⟨g1, m1⟩ := shadeAll_spec t.keys h fun v hv => ho v (.inl hv)
    obtain ⟨g2, m2⟩ := shadeAll_spec t.vals (h.shadeAll t.keys) fun v hv => by
      rw [g1.size]; exact ho v (.inr (.inl hv))
    have g3 := shade_grows ((h.shadeAll t.keys).shadeAll t.vals) t.weak
    refine ⟨(g1.trans g2).trans g3, ?_⟩
    rintro c (hc | hc | rfl)
    · exact g3.marked (g2.marked (m1 c hc))
    · exact g3.marked (m2 c hc)
    · exact shade_marked _ _ (by rw [g2.size, g1.size]; exact ho _ (.inr (.inr rfl)))
  case marker b s =>
    exact ⟨shade_grows h b, fun c hc => by subst hc; exact shade_marked _ _ (ho _ rfl)⟩
  case str s p => exact ⟨shade_grows h p, fun c hc => by subst hc; exact shade_marked _ _ (ho _ rfl)⟩
  case buf b p => exact ⟨shade_grows h p, fun c hc => by subst hc; exact shade_marked _ _ (ho _ rfl)⟩
  all_goals exact ⟨.refl h, fun _ => False.elim⟩

/-- Take one grey object and mark its children. -/
def markStep (h : HD) (hg : h.grays.size ≠ 0) : HD :=
  let g := h.grays[h.grays.size - 1]'(by omega)
  if hi : g < h.objs.size then
    -- Read the object first: afterwards `h` is used up and `grays` can change in place.
    let o := h.objs[g]
    { h with grays := h.grays.pop }.scan o
  else { h with grays := h.grays.pop }

theorem markStep_spec (h : HD) (w : h.WF) (m : h.marking = true) (hg : h.grays.size ≠ 0) :
    (h.markStep hg).WF ∧ h.Le (h.markStep hg) := by
  -- Everything but the popped object `g` keeps the tri-colour invariant.
  have pop : ∀ x ∈ h.grays, x ∈ h.grays.pop ∨ x = h.grays[h.grays.size - 1]'(by omega) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.1 hx
    by_cases e : i = h.grays.size - 1
    · subst e; exact .inr rfl
    · exact .inl (Array.mem_iff_getElem.2 ⟨i, by simp; omega, by simp⟩)
  unfold markStep
  generalize hge : h.grays[h.grays.size - 1]'(by omega) = g at pop ⊢
  let h0 := { h with grays := h.grays.pop }
  have okAll : ∀ {i : Nat} {o : Obj}, h.objs[i]? = some o → o.isFree = false → h.ok i :=
    fun a b => ok_iff.2 ⟨_, a, b, .inl m⟩
  have key : ∀ h' : HD, Grows h0 h' →
      (∀ o, h.objs[g]? = some o → ∀ c, o.child c → h'.Marked c) → h'.WF ∧ h.Le h' := by
    intro h' gr hc
    have m' : h'.marking = true := gr.marking.trans m
    have okEq : ∀ i, h'.ok i = h.ok i := fun i => by
      rw [Bool.eq_iff_iff, ok_iff, ok_iff, gr.objs, gr.marking]; simp [h0, m]
    have sf : ∀ v, h'.Safe v ↔ h.Safe v := fun v => by unfold Safe; rw [okEq]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun v hv => (sf v).2 hv⟩
    · rw [gr.size, gr.objs]; exact w.size
    · intro i o c hi hk hc; rw [gr.objs] at hi; rw [okEq] at hk
      exact (sf c).2 (w.closed i o c hi hk hc)
    · intro _ i o hi hk; rw [gr.objs] at hi
      rcases gr.new i hk with k | k
      · rcases w.tri m i o hi k with k | k
        · rcases pop i k with k | rfl
          · exact .inl (gr.grays i k)
          · exact .inr (hc o hi)
        · exact .inr fun c hc => gr.marked (k c hc)
      · exact .inl k
    · intro hm; rw [m'] at hm; cases hm
    · rw [gr.cursor, gr.objs]; exact w.curs
    · intro v hv; rw [gr.syms] at hv; exact (sf v).2 (w.syms v hv)
    · simp only [sf]; exact w.three
  simp only
  split
  · rename_i hi
    have ho : ∀ c, (h.objs[g]).child c → c.isInt = false → c.idx < h0.marks.size := by
      intro c hc e
      have nf : (h.objs[g]).isFree = false := by
        revert hc; cases h.objs[g] <;> simp [Obj.child, Obj.isFree]
      have := w.closed g _ c (Array.getElem?_eq_getElem hi) (okAll (Array.getElem?_eq_getElem hi) nf) hc
      rcases this with k | k
      · rw [e] at k; cases k
      · obtain ⟨o, k, _⟩ := ok_iff.1 k
        show _ < h.marks.size
        rw [w.size]; exact (Array.getElem?_eq_some_iff.1 k).1
    obtain ⟨gr, mk⟩ := scan_spec h0 h.objs[g] ho
    refine key _ gr fun o e => ?_
    rw [Array.getElem?_eq_getElem hi] at e; cases e; exact mk
  · rename_i hi
    refine key _ (.refl h0) fun o e => ?_
    exact absurd (Array.getElem?_eq_some_iff.1 e).1 hi

/-- Begin a cycle.  Possible when the last one has swept everything. -/
def start (h : HD) : HD := { h with marking := true, grays := #[], fresh := 0 }

theorem start_spec (h : HD) (w : h.WF) (m : h.marking = false) (hc : h.cursor = h.objs.size) :
    h.start.WF ∧ h.Le h.start := by
  have mk : ∀ i, h.mark i = false := fun i => by
    by_cases hi : i < h.cursor
    · exact w.clear m i hi
    · exact Bits.get_of_size_le (by rw [w.size, ← hc]; omega)
  have okEq : ∀ i, h.start.ok i = h.ok i := fun i => by
    rw [Bool.eq_iff_iff, ok_iff, ok_iff]
    constructor
    · rintro ⟨o, a, b, _⟩
      exact ⟨o, a, b, .inr (.inl (by rw [hc]; exact (Array.getElem?_eq_some_iff.1 a).1))⟩
    · rintro ⟨o, a, b, _⟩; exact ⟨o, a, b, .inl rfl⟩
  have sf : ∀ v, h.start.Safe v ↔ h.Safe v := fun v => by unfold Safe; rw [okEq]
  refine ⟨⟨w.size, ?_, ?_, nofun, w.curs, fun v hv => (sf v).2 (w.syms v hv), ?_⟩, fun v => (sf v).2⟩
  · intro i o c hi hk hc; rw [okEq] at hk; exact (sf c).2 (w.closed i o c hi hk hc)
  · intro _ i o _ hk; exact absurd hk (by show ¬ h.mark i = true; simp [mk])
  · simp only [sf]; exact w.three

/-- Marking is complete: condemn everything not marked. -/
def finish (h : HD) : HD := { h with marking := false, cursor := 0, cycles := h.cycles + 1 }

theorem finish_spec (h : HD) (w : h.WF) (m : h.marking = true) (hg : h.grays.size = 0)
    (hs : ∀ v ∈ h.syms, h.Marked v) (h3 : h.Marked .nil ∧ h.Marked .t ∧ h.Marked .unbound) :
    h.finish.WF ∧ ∀ v, h.Safe v → h.Marked v → h.finish.Safe v := by
  have keep : ∀ v, h.Safe v → h.Marked v → h.finish.Safe v := by
    rintro v (a | a) (b | b)
    · exact .inl a
    · exact .inl a
    · exact .inl b
    · obtain ⟨o, x, y, _⟩ := ok_iff.1 a
      exact .inr (ok_iff.2 ⟨o, x, y, .inr (.inr b)⟩)
  refine ⟨⟨w.size, ?_, nofun, ?_, Nat.zero_le _, fun v hv => keep v (w.syms v hv) (hs v hv), ?_⟩, keep⟩
  · intro i o c hi hk hc
    obtain ⟨o', x, y, z⟩ := ok_iff.1 hk
    have mk : h.mark i = true :=
      z.elim nofun (·.elim (fun h => absurd h (Nat.not_lt_zero _)) id)
    have ok : h.ok i = true := ok_iff.2 ⟨o', x, y, .inl m⟩
    rcases w.tri m i o hi mk with k | k
    · have : h.grays = #[] := Array.eq_empty_of_size_eq_zero hg
      rw [this] at k; simp at k
    · exact keep c (w.closed i o c hi ok hc) (k c hc)
  · intro _ i hi; exact absurd hi (Nat.not_lt_zero i)
  · exact ⟨keep _ w.three.1 h3.1, keep _ w.three.2.1 h3.2.1, keep _ w.three.2.2 h3.2.2⟩

/-- Sweep the slot at the cursor. -/
@[inline] def sweepStep (h : HD) (hc : h.cursor < h.objs.size) : HD :=
  let i := h.cursor
  if h.mark i then { h with marks := Bits.set h.marks i false, cursor := i + 1 }
  else if h.objs[i].isFree then { h with cursor := i + 1 }
  else { h with objs := h.objs.set i (.free h.freeHd), freeHd := i, cursor := i + 1, used := h.used - 1 }

theorem sweepStep_spec (h : HD) (w : h.WF) (m : h.marking = false) (hc : h.cursor < h.objs.size) :
    (h.sweepStep hc).WF ∧ h.Le (h.sweepStep hc) := by
  -- Common part: what is ok stays ok, and objects only change by being freed.
  have key : ∀ h' : HD, h'.marks.size = h'.objs.size → h'.marking = false → h'.syms = h.syms →
      h'.cursor = h.cursor + 1 → h'.objs.size = h.objs.size →
      (∀ i, h.ok i = true → h'.ok i = true) → (∀ i, h'.ok i = true → h.ok i = true) →
      (∀ i, h'.ok i = true → h'.objs[i]? = h.objs[i]?) →
      (∀ i, i ≤ h.cursor → h'.mark i = false) → h'.WF ∧ h.Le h' := by
    intro h' s m' sy cu os up down same cl
    have le : h.Le h' := fun v hv => hv.imp id (up _)
    refine ⟨⟨s, ?_, ?_, ?_, by omega, ?_, ?_⟩, le⟩
    · intro i o c hi hk hc'; rw [same i hk] at hi; exact le c (w.closed i o c hi (down i hk) hc')
    · intro hm; rw [m'] at hm; cases hm
    · intro _ i hi; exact cl i (by omega)
    · intro v hv; rw [sy] at hv; exact le v (w.syms v hv)
    · exact ⟨le _ w.three.1, le _ w.three.2.1, le _ w.three.2.2⟩
  have hi : h.objs[h.cursor]? = some h.objs[h.cursor] := Array.getElem?_eq_getElem hc
  have hs := w.size
  unfold sweepStep
  simp only
  split
  · rename_i mk
    apply key <;> simp only [ok_iff, mark, Bits.get_set, Bits.size_set, m, hs]
    · rintro i ⟨o, a, b, c⟩; refine ⟨o, a, b, ?_⟩
      by_cases e : h.cursor = i
      · subst e; exact .inr (.inl (by omega))
      · simp only [e, false_and, ite_false]; exact c.imp id (.imp (by omega) id)
    · rintro i ⟨o, a, b, c⟩; refine ⟨o, a, b, ?_⟩
      by_cases e : h.cursor = i
      · subst e; exact .inr (.inr mk)
      · simp only [e, false_and, ite_false] at c; exact c.imp id (.imp (by omega) id)
    · intros; trivial
    · intro i hi'
      by_cases e : h.cursor = i
      · subst e; simp [hc]
      · simp only [e, false_and, ite_false]; exact w.clear m i (by omega)
  · rename_i mk
    have mk : h.mark h.cursor = false := by simpa using mk
    have cl : ∀ i, i ≤ h.cursor → h.mark i = false := fun i hi' => by
      by_cases e : i = h.cursor
      · rw [e]; exact mk
      · exact w.clear m i (by omega)
    have ne : ∀ {i o}, h.objs[i]? = some o → (h.marking = true ∨ i < h.cursor ∨ h.mark i = true) →
        i ≠ h.cursor := by
      rintro i o _ c rfl; simp [m, mk] at c
    split
    · rename_i fr
      apply key <;> (try simp only [ok_iff, hs, m]) <;> (try trivial)
      · rintro i ⟨o, a, b, c⟩; exact ⟨o, a, b, c.imp id (.imp (by omega) id)⟩
      · rintro i ⟨o, a, b, c⟩
        have : i ≠ h.cursor := by rintro rfl; rw [hi] at a; cases a; rw [fr] at b; cases b
        exact ⟨o, a, b, c.imp id (.imp (by omega) id)⟩
      · intros; trivial
    · apply key <;> (try simp only [ok_iff, hs, m, Array.size_set, Array.getElem?_set]) <;> (try trivial)
      · rintro i ⟨o, a, b, c⟩
        have n := ne a (c.imp (by simp) id)
        exact ⟨o, by simp [n.symm, a], b, c.imp id (.imp (by omega) id)⟩
      · rintro i ⟨o, a, b, c⟩
        by_cases e : h.cursor = i
        · simp only [e, ite_true] at a; cases a; simp [Obj.isFree] at b
        · simp only [e, ite_false] at a
          exact ⟨o, a, b, c.imp id (.imp (by omega) id)⟩
      · rintro i ⟨o, a, b, c⟩
        by_cases e : h.cursor = i
        · simp only [e, ite_true] at a; cases a; simp [Obj.isFree] at b
        · simp [e]

/-! ## Reachability: what the invariant is for -/

/-- `i` can be reached from the values `roots` through live objects. -/
inductive Reach (h : HD) (roots : Val → Prop) : Val → Prop
  | root {v} : roots v → Reach h roots v
  | step {v o c} : Reach h roots v → v.isInt = false → h.objs[v.idx]? = some o → o.child c → Reach h roots c

/-- Whatever the program can reach is safe... -/
theorem reach_safe {h : HD} (w : h.WF) {roots : Val → Prop} (hr : ∀ v, roots v → h.Safe v)
    {v : Val} (r : h.Reach roots v) : h.Safe v := by
  induction r with
  | root r => exact hr _ r
  | step _ e ho hc ih =>
    refine w.closed _ _ _ ho (ih.resolve_left ?_) hc
    rw [e]; nofun

/-- ...so a slot that the sweeper frees was out of reach. -/
theorem freed_unreachable {h : HD} (w : h.WF) (m : h.marking = false) (hc : h.cursor < h.objs.size)
    {roots : Val → Prop} (hr : ∀ v, roots v → h.Safe v)
    (freed : (h.sweepStep hc).objs[h.cursor]? ≠ h.objs[h.cursor]?) :
    ¬ h.Reach roots (.ref h.cursor) := by
  intro r
  have := (reach_safe w hr r).resolve_left (by simp)
  rw [Val.idx_ref, ok_iff] at this
  obtain ⟨o, _, _, k⟩ := this
  have mk : h.mark h.cursor = true := by simpa [m] using k
  exact freed (by simp [sweepStep, mk])

end HD
