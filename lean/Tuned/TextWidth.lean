/-
# String width boundaries: `tuned-jobs--truncate` and the padding helpers

`tuned-jobs--truncate` is used in the Jobs table and detail view:

```elisp
(defun tuned-jobs--truncate (text width)
  "Return TEXT cut to WIDTH columns, with an ellipsis when it is cut."
  (if (<= (string-width text) width)
      text
    (concat (truncate-string-to-width text (max 0 (1- width))) "…")))
```

For every `WIDTH ≥ 1` the result has at most `WIDTH` columns: the prefix is
cut to `WIDTH - 1` columns and the ellipsis takes one.  At `WIDTH = 0` the
formula keeps the ellipsis: `(max 0 (1- 0))` is 0, so the result is `"…"`,
one column wider than requested.  The model below proves the upper bound for
`WIDTH ≥ 1` and the exact counterexample at 0.

The two padding helpers share one contract:

```elisp
(defun tuned-completion--pad-right (string width)
  (concat string (make-string (max 0 (- width (string-width string))) ?\s)))
(defun tuned-gblame--pad (text width) ...)
```

They never truncate: a string already wider than `width` is returned
unchanged, so `width` is a lower bound on the result.  That is the right
contract for a table column (the next cell starts after the widest content),
but it is not an exact-width contract.
-/

namespace Tuned.TextWidth

/-- One column per character.  The real code uses `string-width`, which also
counts wide CJK characters and combining marks; the boundary proofs below
only use that a prefix cut to `n` columns has at most `n` columns. -/
def width (text : List Char) : Nat := text.length

/-- The ellipsis appended when a string is cut. -/
def ellipsis : Char := '…'

/-- `tuned-jobs--truncate` in character form. -/
def truncate (text : List Char) (target : Nat) : List Char :=
  if text.length ≤ target then
    text
  else
    text.take (target - 1) ++ [ellipsis]

theorem truncate_short {text : List Char} {target : Nat}
    (h : text.length ≤ target) : truncate text target = text := by
  simp [truncate, h]

/-- For a positive target, the result respects the target. -/
theorem truncate_length_le {text : List Char} {target : Nat} (hpos : 1 ≤ target) :
    (truncate text target).length ≤ target := by
  unfold truncate
  by_cases h : text.length ≤ target
  · simp [h]
  · simp only [h, if_false]
    rw [List.length_append, List.length_take, List.length_singleton]
    omega

/-- The general upper bound, including the zero-width case: the result is at
most `max target 1`. -/
theorem truncate_length_le_max (text : List Char) (target : Nat) :
    (truncate text target).length ≤ max target 1 := by
  unfold truncate
  by_cases h : text.length ≤ target
  · simp [h]
    omega
  · simp only [h, if_false]
    rw [List.length_append, List.length_take, List.length_singleton]
    omega

/-- Long text is cut to exactly `target` columns, for a positive target. -/
theorem truncate_long_length {text : List Char} {target : Nat}
    (hlong : target < text.length) (hpos : 1 ≤ target) :
    (truncate text target).length = target := by
  have hnot : ¬ text.length ≤ target := by omega
  unfold truncate
  simp only [hnot, if_false]
  rw [List.length_append, List.length_take, List.length_singleton]
  have hlt : target - 1 < text.length := by omega
  rw [Nat.min_eq_left (by omega)]
  omega

/-- The cut keeps a prefix of the input; only the tail is replaced by the
ellipsis. -/
theorem truncate_prefix (text : List Char) (target : Nat) :
    (truncate text target).take (target - 1) = text.take (target - 1) := by
  unfold truncate
  by_cases h : text.length ≤ target
  · simp [h]
  · simp only [h, if_false]
    rw [List.take_append_of_le_length]
    · rw [List.take_take]
      simp
    · rw [List.length_take]
      omega

/-- The documented contract fails at `WIDTH = 0`: "abcdef" becomes "…", one
column, not zero. -/
theorem truncate_zero_exceeds_target :
    (truncate ['a', 'b', 'c'] 0).length = 1 := by
  decide

theorem truncate_zero_violates_bound :
    ¬ (truncate ['a', 'b', 'c'] 0).length ≤ 0 := by
  decide

/-- A short string is never touched, even at width zero. -/
theorem truncate_empty_at_zero : truncate [] 0 = [] := by
  decide

/-- `tuned-completion--pad-right` and `tuned-gblame--pad`. -/
def padRight (text : List Char) (target : Nat) : List Char :=
  text ++ List.replicate (target - text.length) ' '

/-- Padding already-wide text does not truncate it. -/
theorem padRight_long_unchanged {text : List Char} {target : Nat}
    (h : target ≤ text.length) : padRight text target = text := by
  unfold padRight
  rw [show target - text.length = 0 by omega]
  simp

/-- Padding short text reaches exactly the target. -/
theorem padRight_short_length {text : List Char} {target : Nat}
    (h : text.length ≤ target) : (padRight text target).length = target := by
  unfold padRight
  simp
  omega

/-- The result is never narrower than the requested width. -/
theorem padRight_at_least_target (text : List Char) (target : Nat) :
    target ≤ (padRight text target).length := by
  by_cases h : text.length ≤ target
  · rw [padRight_short_length h]
    omega
  · rw [padRight_long_unchanged (by omega)]
    omega

/-- Padding appends only blanks; the original text is a prefix. -/
theorem padRight_prefix (text : List Char) (target : Nat) :
    text <+: padRight text target := by
  unfold padRight
  exact List.prefix_append _ _

end Tuned.TextWidth
