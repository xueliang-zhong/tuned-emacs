import Lemacs.Ops
/-!
# Buffers

A buffer is a gap buffer.  `text` is what it means; the type of every edit says what the text
is afterwards, for any position of the gap.  Positions here count from 0.
-/

namespace Buf

def text (b : Buf) : List Nat := b.pre.toList ++ b.post.toList.reverse
@[inline] def size (b : Buf) : Nat := b.pre.size + b.post.size
theorem size_eq (b : Buf) : b.size = b.text.length := by simp [size, text]

@[inline] def pt (b : Buf) : Nat := b.pre.size
@[inline] def zv (b : Buf) : Nat := b.size - b.hid

@[inline] def at_ (b : Buf) (i : Nat) : Nat :=
  if h : i < b.pre.size then b.pre[i] else b.post.getD (b.post.size - 1 - (i - b.pre.size)) 0

/-- Move the gap one character to the right or to the left. -/
def right (b : Buf) (h : b.post.size ≠ 0) : { b' : Buf // b'.text = b.text ∧ b'.pre.size = b.pre.size + 1 } :=
  match b, h with
  | { name, pre, post, begv, hid, marks, modified, file, live, track, log, tick, low, tail }, h =>
  have h : post.size ≠ 0 := h
  let c := post[post.size - 1]
  ⟨{ name, pre := pre.push c, post := post.pop, begv, hid, marks, modified, file, live, track, log, tick, low, tail }, by
    refine ⟨?_, by simp⟩
    obtain ⟨p⟩ := post
    simp only [text]
    rcases List.eq_nil_or_concat p with rfl | ⟨q, x, rfl⟩
    · simp at h
    · simp [c]⟩
def left (b : Buf) (h : b.pre.size ≠ 0) : { b' : Buf // b'.text = b.text ∧ b'.pre.size = b.pre.size - 1 } :=
  match b, h with
  | { name, pre, post, begv, hid, marks, modified, file, live, track, log, tick, low, tail }, h =>
  have h : pre.size ≠ 0 := h
  let c := pre[pre.size - 1]
  ⟨{ name, pre := pre.pop, post := post.push c, begv, hid, marks, modified, file, live, track, log, tick, low, tail }, by
    refine ⟨?_, by simp⟩
    obtain ⟨p⟩ := pre
    simp only [text]
    rcases List.eq_nil_or_concat p with rfl | ⟨q, x, rfl⟩
    · simp at h
    · simp [c]⟩

/-- Put the gap at `p`, or as near as the text allows.  The text stays the same. -/
def moveTo (b : Buf) (p : Nat) : { b' : Buf // b'.text = b.text ∧ b'.pre.size = min p b.text.length } :=
  if h : b.pre.size < p then
    if e : b.post.size ≠ 0 then
      let ⟨b1, h1, s1⟩ := b.right e
      have := size_eq b; have t1 := size_eq b1
      have dec : p - b1.pre.size < p - b.pre.size := by omega
      let ⟨b2, h2, s2⟩ := b1.moveTo p
      ⟨b2, h2.trans h1, by rw [s2, h1]⟩
    else ⟨b, rfl, by have := size_eq b; simp only [size] at this; omega⟩
  else if h' : p < b.pre.size then
    let ⟨b1, h1, s1⟩ := b.left (by omega)
    have dec : b1.pre.size - p < b.pre.size - p := by omega
    let ⟨b2, h2, s2⟩ := b1.moveTo p
    ⟨b2, h2.trans h1, by rw [s2, h1]⟩
  else ⟨b, rfl, by have := size_eq b; simp only [size] at this; omega⟩
termination_by (p - b.pre.size) + (b.pre.size - p)

/-- Insert at point; point ends up after the new text.  Markers after point move along. -/
def insert (b : Buf) (s : Array Nat) (advance : Bool := false) :
    { b' : Buf // b'.text = b.text.take b.pt ++ s.toList ++ b.text.drop b.pt ∧ b'.pt = b.pt + s.size } :=
  match b with
  | { name, pre, post, begv, hid, marks, modified := _, file, live, track, log, tick, low, tail } =>
    let p := pre.size
    let n := s.size
    ⟨{ name, pre := pre ++ s, post, begv, hid
       marks := marks.map fun m => if m < hole ∧ (2 * p < m ∨ (advance ∧ m = 2 * p)) then m + 2 * n else m
       modified := true, file, live, track, log := if track then log.push (p, 0, n) else log
       tick := tick + 1, low := min low p, tail := min tail post.size }, by simp [text, pt], by simp [pt]⟩

/-- Delete the `n` characters after point. -/
def deleteAfter (b : Buf) (n : Nat) :
    { b' : Buf // b'.text = b.text.take b.pt ++ b.text.drop (b.pt + n) ∧ b'.pt = b.pt } :=
  match b with
  | { name, pre, post, begv, hid, marks, modified := _, file, live, track, log, tick, low, tail } =>
    let p := pre.size
    let k := post.size - n
    ⟨{ name, pre, post := post.shrink k, begv, hid
       marks := marks.map fun m => if m ≤ 2 * p + 1 ∨ hole ≤ m then m else if m ≤ 2 * (p + n) + 1 then 2 * p + m % 2 else m - 2 * n
       modified := true, file, live, track, log := if track then log.push (p, min n post.size, 0) else log
       tick := tick + 1, low := min low p, tail := min tail k }, by
      simp only [text, pt, List.take_left', Array.length_toList, List.drop_append, List.drop_of_length_le,
        Nat.le_add_right, List.nil_append, k]
      simp [List.drop_reverse], rfl⟩

/-- Delete the text between two positions, in any order; point ends up there. -/
def delete (b : Buf) (i j : Nat) : Buf :=
  let a := min i j
  (((b.moveTo a).1).deleteAfter (max i j - a)).1

theorem delete_text (b : Buf) (i j : Nat) (hj : max i j ≤ b.text.length) :
    (b.delete i j).text = b.text.take (min i j) ++ b.text.drop (max i j) := by
  simp only [delete]
  have m := (b.moveTo (min i j)).2
  have d := (((b.moveTo (min i j)).1).deleteAfter (max i j - min i j)).2
  have p : (b.moveTo (min i j)).1.pt = min i j := by rw [pt, m.2]; omega
  rw [d.1, m.1, p, show min i j + (max i j - min i j) = max i j by omega]

def slice (b : Buf) (i j : Nat) : Array Nat :=
  let n := b.pre.size
  if j ≤ n then b.pre.extract i j
  else if i ≥ n then
    let z := b.post.size
    (b.post.extract (z - (j - n)) (z - (i - n))).reverse
  else b.pre.extract i n ++ (b.post.extract (b.post.size - (j - n)) b.post.size).reverse

/-- Start and end of the line around `i`, within the narrowed part. -/
def bol (b : Buf) : Nat → Nat
  | 0 => 0
  | i + 1 => if i + 1 ≤ b.begv ∨ b.at_ i = 10 then i + 1 else b.bol i
def eolFrom (b : Buf) : (fuel i : Nat) → Nat
  | 0, i => i
  | f + 1, i => if i ≥ b.zv ∨ b.at_ i = 10 then i else b.eolFrom f (i + 1)
def eol (b : Buf) (i : Nat) : Nat := b.eolFrom (b.size + 1 - i) i

end Buf
