import LeanElc.Semantics.Heap

namespace LeanElc

namespace Heap

/-- A heap footprint is a predicate on addresses: the cells a computation
may read or modify. -/
abbrev Footprint := Ptr → Prop

namespace Footprint

/-- Empty footprint. -/
def empty : Footprint := fun _ => False

/-- Single-address footprint. -/
def singleton (p : Ptr) : Footprint := fun q => q = p

/-- Union of two footprints. -/
def union (S T : Footprint) : Footprint := fun p => S p ∨ T p

/-- Footprint inclusion. -/
def Subset (S T : Footprint) : Prop := ∀ p, S p → T p

end Footprint

/-- Heap separation: two footprints are disjoint when no cell belongs to
both. -/
def Disjoint (S T : Footprint) : Prop := ∀ p, S p → T p → False

/-- Frame predicate for the functional heap: `h'` agrees with `h` on every
address outside the modification footprint `S`. -/
def Frame (h h' : Heap) (S : Footprint) : Prop :=
  ∀ p, ¬ S p → h[p]? = h'[p]?

theorem disjoint_empty_left (S : Footprint) : Disjoint Footprint.empty S :=
  fun _ hp _ => hp

theorem disjoint_empty_right (S : Footprint) : Disjoint S Footprint.empty :=
  fun _ _ hp => hp

theorem Disjoint.symm {S T : Footprint} (h : Disjoint S T) : Disjoint T S :=
  fun p hpT hpS => h p hpS hpT

theorem Disjoint.mono_left {S T S' : Footprint} (h : Disjoint S T)
    (hsub : Footprint.Subset S' S) : Disjoint S' T :=
  fun p hpS' hpT => h p (hsub p hpS') hpT

theorem Disjoint.mono_right {S T T' : Footprint} (h : Disjoint S T)
    (hsub : Footprint.Subset T' T) : Disjoint S T' :=
  fun p hpS hpT' => h p hpS (hsub p hpT')

theorem disjoint_singletons {p q : Ptr} (hpq : p ≠ q) :
    Disjoint (Footprint.singleton p) (Footprint.singleton q) := by
  intro r hpr hqr
  exact hpq (hpr.symm.trans hqr)

theorem frame_refl (h : Heap) (S : Footprint) : Frame h h S :=
  fun _ _ => rfl

theorem Frame.trans {h₁ h₂ h₃ : Heap} {S : Footprint}
    (h₁₂ : Frame h₁ h₂ S) (h₂₃ : Frame h₂ h₃ S) : Frame h₁ h₃ S :=
  fun p hp => (h₁₂ p hp).trans (h₂₃ p hp)

theorem Frame.mono {h h' : Heap} {S T : Footprint} (hf : Frame h h' S)
    (hsub : Footprint.Subset S T) : Frame h h' T :=
  fun p hpT => hf p (fun hpS => hpT (hsub p hpS))

/-- A successful heap lookup implies the address is in bounds. -/
theorem lt_of_getElem?_some {h : Heap} {p : Ptr} {o : Obj}
    (hp : h[p]? = some o) : p < h.size := by
  by_cases hlt : p < h.size
  · exact hlt
  · rw [Array.getElem?_eq_none (Nat.le_of_not_gt hlt)] at hp
    cases hp

/-- Updating one address only touches the singleton footprint `{p}`. -/
theorem frame_set! (h : Heap) (p : Ptr) (o : Obj) :
    Frame h (h.set! p o) (Footprint.singleton p) := by
  intro q hq
  have hqp : q ≠ p := fun h => hq h
  have hpq : p ≠ q := hqp.symm
  simp only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds, hpq, ite_false]

/-- A successful `set?` is framed by the singleton footprint `{p}`. -/
theorem frame_set? {h h' : Heap} {p : Ptr} {o : Obj}
    (hs : h.set? p o = some h') : Frame h h' (Footprint.singleton p) := by
  unfold Heap.set? at hs
  by_cases hp : p < h.size
  · simp only [hp, ite_true, Option.some.injEq] at hs
    subst hs
    exact frame_set! h p o
  · simp [hp] at hs

/-- Appending a fresh cell only touches its new address. -/
theorem frame_push (h : Heap) (o : Obj) :
    Frame h (Array.push h o) (Footprint.singleton h.size) := by
  intro q hq
  have hqn : q ≠ h.size := fun h => hq h
  rw [Array.getElem?_push]
  simp [hqn]

/-- One `alloc` step preserves all old cells and modifies only the fresh
pointer it returns. -/
theorem frame_alloc (h : Heap) (o : Obj) :
    Frame h (alloc h o).2 (Footprint.singleton (alloc h o).1) := by
  simp [alloc, push, frame_push]

/-- Reads outside a disjoint footprint are preserved by a framed
modification. -/
theorem Frame.read_eq_disjoint {h h' : Heap} {S T : Footprint}
    (hf : Frame h h' S) (hd : Disjoint S T) {p : Ptr} (hp : T p) :
    h[p]? = h'[p]? :=
  hf p (fun hpS => hd p hpS hp)

theorem Frame.get?_eq_disjoint {h h' : Heap} {S T : Footprint}
    (hf : Frame h h' S) (hd : Disjoint S T) {p : Ptr} (hp : T p) :
    h.get? p = h'.get? p :=
  hf.read_eq_disjoint hd hp

/-- A points-to fact outside the modification footprint survives a framed
update. -/
theorem Frame.pointsTo_of_disjoint {h h' : Heap} {S T : Footprint}
    (hf : Frame h h' S) (hd : Disjoint S T) {p : Ptr} {o : Obj}
    (hpT : T p) (hpt : h[p]? = some o) : h'[p]? = some o := by
  rw [← hf.read_eq_disjoint hd hpT]
  exact hpt

/-- Sequential heap modifications compose by taking the union of their
footprints. -/
theorem frame_union {h₁ h₂ h₃ : Heap} {S T : Footprint}
    (h₁₂ : Frame h₁ h₂ S) (h₂₃ : Frame h₂ h₃ T) :
    Frame h₁ h₃ (Footprint.union S T) := by
  intro p hp
  have hpS : ¬ S p := fun hS => hp (Or.inl hS)
  have hpT : ¬ T p := fun hT => hp (Or.inr hT)
  exact (h₁₂ p hpS).trans (h₂₃ p hpT)

end Heap

end LeanElc
