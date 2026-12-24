/-! Mark bits: a `ByteArray` read and written in place, with the two laws the collector needs. -/

namespace Bits

@[inline] def get (m : ByteArray) (i : Nat) : Bool := if h : i < m.size then m[i] != 0 else false
@[inline] def set (m : ByteArray) (i : Nat) (b : Bool) : ByteArray :=
  if h : i < m.size then m.set i (if b then 1 else 0) else m
@[inline] def push (m : ByteArray) (b : Bool) : ByteArray := m.push (if b then 1 else 0)

@[simp] theorem size_set (m i b) : (set m i b).size = m.size := by
  unfold set; split
  · obtain ⟨d⟩ := m; exact Array.size_set ..
  · rfl
@[simp] theorem size_push (m b) : (push m b).size = m.size + 1 := by simp [push]

theorem get_set (m : ByteArray) (i j : Nat) (b : Bool) :
    get (set m i b) j = if i = j ∧ i < m.size then b else get m j := by
  obtain ⟨d⟩ := m
  unfold get set
  simp only [ByteArray.size]
  by_cases hi : i < d.size
  · simp only [hi, dite_eq_left, and_true, ByteArray.set]
    by_cases e : i = j
    · subst e; cases b <;> simp [hi, ByteArray.getElem_eq_getElem_data]
    · simp only [e, ite_false, Array.size_set]
      split <;> simp [ByteArray.getElem_eq_getElem_data, Array.getElem_set, e]
  · simp [hi]

theorem get_push (m : ByteArray) (j : Nat) (b : Bool) :
    get (push m b) j = if j = m.size then b else get m j := by
  obtain ⟨d⟩ := m
  unfold get push
  simp only [ByteArray.push, ByteArray.size, Array.size_push]
  by_cases e : j = d.size
  · subst e; cases b <;> simp [ByteArray.getElem_eq_getElem_data]
  · by_cases hj : j < d.size
    · have : j < d.size + 1 := by omega
      simp [hj, this, e, ByteArray.getElem_eq_getElem_data, Array.getElem_push]
    · have : ¬ j < d.size + 1 := by omega
      simp [hj, this, e]

theorem get_of_size_le {m : ByteArray} {i : Nat} (h : m.size ≤ i) : get m i = false := by
  unfold get; rw [dite_eq_right]; omega

end Bits
