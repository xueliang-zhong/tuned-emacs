import LeanElc.Spec.HeapSep
import LeanElc.Lift.LResult

namespace LeanElc.Examples.Heap

open LeanElc

/-- Heap-tier lifted `setcar`: returns the stored value and the updated heap. -/
def setCarLift (h : Heap) (p : Ptr) (v : Val) : LResult Val × Heap :=
  match h.get? p with
  | some (.cons _ d) =>
      match h.set? p (.cons v d) with
      | some h' => (.ok v, h')
      | none => (.stuck (.badPointer p), h)
  | some _ => (.stuck (.badObject "setcar expects a cons"), h)
  | none => (.stuck (.badPointer p), h)

/-- Heap-tier lifted `car`. -/
def carLift (h : Heap) (p : Ptr) : LResult Val :=
  match h.get? p with
  | some (.cons a _) => .ok a
  | some _ => .stuck (.badObject "car expects a cons")
  | none => .stuck (.badPointer p)

/-- A small two-cell heap program: write the car of `p`, then read the car
of `q`. -/
def writeThenReadLift (h : Heap) (p q : Ptr) (v : Val) : LResult Val × Heap :=
  let (r, h') := setCarLift h p v
  match r with
  | .ok _ => (carLift h' q, h')
  | _ => (r, h')

theorem setCarLift_ok (h : Heap) (p : Ptr) (v old d : Val)
    (hp : h[p]? = some (.cons old d)) :
    setCarLift h p v = (.ok v, h.set! p (.cons v d)) ∧
    Heap.Frame h (h.set! p (.cons v d)) (Heap.Footprint.singleton p) := by
  have hlt : p < h.size := by
    by_cases hlt : p < h.size
    · exact hlt
    · have hn : h.size ≤ p := Nat.le_of_not_gt hlt
      rw [Array.getElem?_eq_none hn] at hp
      cases hp
  have hset : h.set? p (.cons v d) = some (h.set! p (.cons v d)) := by
    simp [Heap.set?, hlt]
  refine ⟨?_, Heap.frame_set! h p (.cons v d)⟩
  simp [setCarLift, Heap.get?, hp, hset]

/-- Reading a disjoint cell after the update yields the original car. -/
theorem writeThenReadLift_ok (h : Heap) (p q : Ptr)
    (v old d a b : Val)
    (hp : h[p]? = some (.cons old d))
    (hq : h[q]? = some (.cons a b))
    (hpq : p ≠ q) :
    writeThenReadLift h p q v = (.ok a, h.set! p (.cons v d)) ∧
    Heap.Frame h (h.set! p (.cons v d)) (Heap.Footprint.singleton p) ∧
    (h.set! p (.cons v d))[q]? = some (.cons a b) := by
  obtain ⟨hset, hframe⟩ := setCarLift_ok h p v old d hp
  have hdisj : Heap.Disjoint (Heap.Footprint.singleton p) (Heap.Footprint.singleton q) :=
    Heap.disjoint_singletons hpq
  have hq' : (h.set! p (.cons v d))[q]? = some (.cons a b) :=
    hframe.pointsTo_of_disjoint hdisj rfl hq
  have hcar : carLift (h.set! p (.cons v d)) q = .ok a := by
    unfold carLift Heap.get?
    rw [hq']
  refine ⟨?_, hframe, hq'⟩
  have hwr : writeThenReadLift h p q v =
      (carLift (h.set! p (.cons v d)) q, h.set! p (.cons v d)) := by
    unfold writeThenReadLift
    rw [hset]
  rw [hwr, hcar]

end LeanElc.Examples.Heap
