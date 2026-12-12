/-
# String width boundaries: `tuned-jobs--truncate` and the padding helpers

`tuned-jobs--truncate` is used in the Jobs table and detail view:

```elisp
(defun tuned-jobs--truncate (text width)
  "Return TEXT cut to WIDTH columns, with an ellipsis when it is cut.
A non-positive WIDTH keeps nothing: the result is the empty string, not an
ellipsis that would be one column wider than the requested width."
  (cond
   ((<= (string-width text) width) text)
   ((<= width 0) "")
   (t (concat (truncate-string-to-width text (1- width)) "…"))))
```

The model counts a character's display width, not its `length`.  `string-width`
gives CJK characters two columns; the model knows the two characters used in
the counterexample below and treats every other character as one column.  The
upper bound only needs `1 ≤ charWidth c`.

For a positive `WIDTH` the result has at most `WIDTH` columns.  It does **not**
always have exactly `WIDTH`: a wide character that does not fit the remaining
columns is dropped, so `"中文中文中文"` at 6 is 5 columns, not 6.  The exact
statement is proved for narrow text, where every character is one column.

The old code used `(max 0 (1- width))` without the non-positive guard, so
`WIDTH = 0` returned `"…"`, one column.  `oldTruncate` keeps that behavior so
the historical counterexample stays checkable.

The two padding helpers share one contract:

```elisp
(defun tuned-completion--pad-right (string width)
  (concat string (make-string (max 0 (- width (string-width string))) ?\s)))
(defun tuned-gblame--pad (text width) ...)
```

They never truncate: a string already wider than `width` is returned
unchanged, so `width` is a lower bound on the result.  Short text is padded
to exactly `width` display columns.
-/

namespace Tuned.TextWidth

/-- The characters used by the counterexample are two columns wide; every
other character is one column.  `string-width` uses the whole East Asian
Width table; this is the part the boundary proofs need. -/
def charWidth (c : Char) : Nat :=
  if c = '中' ∨ c = '文' then 2 else 1

def textWidth : List Char → Nat
  | [] => 0
  | c :: rest => charWidth c + textWidth rest

/-- The ellipsis appended when a string is cut. -/
def ellipsis : Char := '…'

theorem charWidth_pos (c : Char) : 1 ≤ charWidth c := by
  unfold charWidth
  split <;> omega

theorem ellipsis_width : charWidth ellipsis = 1 := by
  decide

theorem textWidth_append (a b : List Char) :
    textWidth (a ++ b) = textWidth a + textWidth b := by
  induction a with
  | nil => simp [textWidth]
  | cons c rest ih => simp [textWidth, ih, Nat.add_assoc]

/-- Every character of `text` is one column. -/
def Narrow (text : List Char) : Prop := ∀ c, c ∈ text → charWidth c = 1

theorem textWidth_narrow {text : List Char} (h : Narrow text) :
    textWidth text = text.length := by
  induction text with
  | nil => simp [textWidth]
  | cons c rest ih =>
      have hc : charWidth c = 1 := h c (by simp)
      have hr : Narrow rest := fun x hx => h x (by simp [hx])
      simp [textWidth, hc, ih hr, Nat.add_comm]

theorem narrow_take {text : List Char} (h : Narrow text) (n : Nat) :
    Narrow (text.take n) := by
  intro c hc
  exact h c (List.mem_of_mem_take hc)

/-- Cut `text` to at most `n` columns, keeping whole characters.  A character
that does not fit is dropped.  (`truncate-string-to-width` may pad a wide
character instead; padding cannot exceed `n` columns either, so the upper
bound below is the same.) -/
def cutColumns : List Char → Nat → List Char
  | [], _ => []
  | c :: rest, n =>
      if charWidth c ≤ n then c :: cutColumns rest (n - charWidth c)
      else []

theorem cutColumns_width_le (text : List Char) (n : Nat) :
    textWidth (cutColumns text n) ≤ n := by
  induction text generalizing n with
  | nil => simp [cutColumns, textWidth]
  | cons c rest ih =>
      unfold cutColumns
      split
      · rename_i h
        simp [textWidth]
        have := ih (n - charWidth c)
        omega
      · simp [textWidth]

theorem cutColumns_prefix (text : List Char) (n : Nat) :
    cutColumns text n <+: text := by
  induction text generalizing n with
  | nil => simp [cutColumns]
  | cons c rest ih =>
      unfold cutColumns
      split
      · exact List.cons_prefix_cons.mpr ⟨rfl, ih _⟩
      · exact List.nil_prefix

theorem cutColumns_narrow_eq_take {text : List Char} (h : Narrow text) (n : Nat) :
    cutColumns text n = text.take n := by
  induction text generalizing n with
  | nil => simp [cutColumns]
  | cons c rest ih =>
      have hc : charWidth c = 1 := h c (by simp)
      have hr : Narrow rest := fun x hx => h x (by simp [hx])
      unfold cutColumns
      cases n with
      | zero => simp [hc]
      | succ k => simp [hc, ih hr k]

/-- The fixed `tuned-jobs--truncate`.  A non-positive target keeps nothing. -/
def truncate (text : List Char) (target : Nat) : List Char :=
  if textWidth text ≤ target then
    text
  else if target = 0 then
    []
  else
    cutColumns text (target - 1) ++ [ellipsis]

theorem truncate_short {text : List Char} {target : Nat}
    (h : textWidth text ≤ target) : truncate text target = text := by
  simp [truncate, h]

/-- A zero target returns the empty string, never an ellipsis. -/
theorem truncate_zero_empty (text : List Char) : truncate text 0 = [] := by
  unfold truncate
  by_cases h : textWidth text ≤ 0
  · have hw : textWidth text = 0 := by omega
    -- the first branch returns `text`; with width 0 it must be empty
    have hempty : text = [] := by
      cases text with
      | nil => rfl
      | cons c rest =>
          have := charWidth_pos c
          simp [textWidth] at hw
          omega
    subst hempty
    simp
  · simp [h]

/-- For a positive target, the result respects the target. -/
theorem truncate_width_le (text : List Char) {target : Nat} (hpos : 1 ≤ target) :
    textWidth (truncate text target) ≤ target := by
  unfold truncate
  by_cases h : textWidth text ≤ target
  · simp [h]
  · have hz : target ≠ 0 := by omega
    simp only [h, hz, ite_false]
    rw [textWidth_append]
    have hell : textWidth [ellipsis] = 1 := by simp [textWidth, ellipsis_width]
    rw [hell]
    have := cutColumns_width_le text (target - 1)
    omega

/-- Long narrow text is cut to exactly `target` columns.  The hypothesis is
necessary: a wide character can leave a column unused. -/
theorem truncate_narrow_long_width {text : List Char} (h : Narrow text)
    {target : Nat} (hlong : target < text.length) (hpos : 1 ≤ target) :
    textWidth (truncate text target) = target := by
  have htw : textWidth text = text.length := textWidth_narrow h
  have hnot : ¬ textWidth text ≤ target := by omega
  have hz : target ≠ 0 := by omega
  unfold truncate
  simp only [hnot, hz, ite_false]
  rw [textWidth_append]
  have hell : textWidth [ellipsis] = 1 := by simp [textWidth, ellipsis_width]
  rw [hell, cutColumns_narrow_eq_take h (target - 1)]
  have htake : Narrow (text.take (target - 1)) := narrow_take h (target - 1)
  have hlen : (text.take (target - 1)).length = target - 1 := by
    rw [List.length_take]
    omega
  rw [textWidth_narrow htake, hlen]
  omega

/-- For narrow text the cut keeps exactly the character prefix; the ellipsis
replaces the tail. -/
theorem truncate_narrow_prefix {text : List Char} (h : Narrow text) (target : Nat) :
    (truncate text target).take (target - 1) = text.take (target - 1) := by
  by_cases hshort : textWidth text ≤ target
  · rw [truncate_short hshort]
  · by_cases hz : target = 0
    · simp [truncate, hz]
    · have htw : textWidth text = text.length := textWidth_narrow h
      have hlt : target - 1 < text.length := by omega
      unfold truncate
      simp only [hshort, hz, ite_false]
      rw [cutColumns_narrow_eq_take h (target - 1)]
      rw [List.take_append_of_le_length]
      · rw [List.take_take]
        simp
      · rw [List.length_take]
        omega

/-- The old `tuned-jobs--truncate`: no non-positive guard. -/
def oldTruncate (text : List Char) (target : Nat) : List Char :=
  if textWidth text ≤ target then
    text
  else
    text.take (target - 1) ++ [ellipsis]

/-- The historical bug: at width 0 the old code returned the ellipsis. -/
theorem old_truncate_zero_width :
    textWidth (oldTruncate ['a', 'b', 'c'] 0) = 1 := by
  decide

theorem old_truncate_zero_violates_bound :
    ¬ textWidth (oldTruncate ['a', 'b', 'c'] 0) ≤ 0 := by
  decide

/-- The fixed code keeps nothing for the same input. -/
theorem truncate_zero_keeps_nothing :
    truncate ['a', 'b', 'c'] 0 = [] := by
  decide

/-- The exact-length claim fails for CJK text: six two-column characters at
target 6 give two characters plus the ellipsis, 5 columns, not 6. -/
theorem truncate_cjk_six_width :
    textWidth (truncate ['中', '中', '中', '中', '中', '中'] 6) = 5 := by
  decide

theorem truncate_cjk_six_is_short :
    textWidth (truncate ['中', '中', '中', '中', '中', '中'] 6) < 6 := by
  decide

/-- `tuned-completion--pad-right` and `tuned-gblame--pad`.  The pad is by
display width, as `string-width` is. -/
def padRight (text : List Char) (target : Nat) : List Char :=
  text ++ List.replicate (target - textWidth text) ' '

theorem space_width : charWidth ' ' = 1 := by
  decide

/-- Padding already-wide text does not truncate it. -/
theorem padRight_long_unchanged {text : List Char} {target : Nat}
    (h : target ≤ textWidth text) : padRight text target = text := by
  unfold padRight
  rw [show target - textWidth text = 0 by omega]
  simp

/-- Padding short text reaches exactly the target display width. -/
theorem padRight_short_width {text : List Char} {target : Nat}
    (h : textWidth text ≤ target) : textWidth (padRight text target) = target := by
  unfold padRight
  rw [textWidth_append]
  have hrep : textWidth (List.replicate (target - textWidth text) ' ') =
      target - textWidth text := by
    induction (target - textWidth text) with
    | zero => simp [textWidth]
    | succ k ih =>
        simp only [List.replicate_succ, textWidth, space_width, ih]
        omega
  rw [hrep]
  omega

/-- The result is never narrower than the requested width. -/
theorem padRight_at_least_target (text : List Char) (target : Nat) :
    target ≤ textWidth (padRight text target) := by
  by_cases h : textWidth text ≤ target
  · rw [padRight_short_width h]
    omega
  · rw [padRight_long_unchanged (by omega)]
    omega

/-- Padding appends only blanks; the original text is a prefix. -/
theorem padRight_prefix (text : List Char) (target : Nat) :
    text <+: padRight text target := by
  unfold padRight
  exact List.prefix_append _ _

end Tuned.TextWidth
