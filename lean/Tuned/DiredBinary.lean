/-
# `tuned-dired-preview--binary-text-p`: the control-character ratio

```elisp
(let* ((total (length text))
       (limit (/ total 20))
       (controls 0) (pos 0))
  (and (> total 0)
       (progn
         (while (and (<= controls limit)
                     (string-match "[\x01-\x07\x0b\x0e-\x1f]" text pos))
           (setq controls (1+ controls) pos (match-end 0)))
         (> controls limit))))
```

The docstring says a text is binary when "more than one control character in
twenty" is not a tab, newline, return, form feed or backspace.  The code
compares the count with the *floor* of `total / 20` and stops counting at
`limit + 1`.  The model proves that this is exactly "more than 5 %", with
nothing lost to the rounding, and that stopping early does not change the
answer.
-/

namespace Tuned.DiredBinary

/-- The control characters counted when the loop has found `found` of them in
the text: it stops one past the limit. -/
def counted (total found : Nat) : Nat :=
  if found ≤ total / 20 + 1 then found else total / 20 + 1

/-- The Lisp's verdict, given the total length and the number of control
characters the text really contains. -/
def isBinary (total found : Nat) : Bool :=
  decide (0 < total) && decide (total / 20 < counted total found)

/-- Stopping early changes nothing: the verdict is "more than `limit`
control characters". -/
theorem early_stop_is_sound (total found : Nat) (h : 0 < total) :
    isBinary total found = true ↔ total / 20 < found := by
  unfold isBinary counted
  by_cases hf : found ≤ total / 20 + 1
  · simp [hf, h]
  · simp [hf, h]
    omega

/-- **The rule is exactly "more than one in twenty".** -/
theorem binary_iff_more_than_five_percent (total found : Nat) (h : 0 < total) :
    isBinary total found = true ↔ total < 20 * found := by
  rw [early_stop_is_sound total found h]
  omega

/-- Exactly one in twenty is still text. -/
theorem exactly_five_percent_is_text (k : Nat) (hk : 0 < k) :
    isBinary (20 * k) k = false := by
  have h := binary_iff_more_than_five_percent (20 * k) k (by omega)
  cases hv : isBinary (20 * k) k with
  | false => rfl
  | true =>
      have := h.1 hv
      omega

/-- One control character more than that is binary. -/
theorem just_over_five_percent_is_binary (k : Nat) (hk : 0 < k) :
    isBinary (20 * k) (k + 1) = true := by
  rw [binary_iff_more_than_five_percent (20 * k) (k + 1) (by omega)]
  omega

/-- A text shorter than twenty characters with a single control character is
binary (1 of 19 is more than a twentieth). -/
theorem short_text_one_control (total : Nat) (h0 : 0 < total) (h : total < 20) :
    isBinary total 1 = true := by
  rw [binary_iff_more_than_five_percent total 1 h0]
  omega

/-- No control characters: never binary. -/
theorem no_controls_is_text (total : Nat) : isBinary total 0 = false := by
  simp [isBinary, counted]

/-- An empty text is never binary. -/
theorem empty_is_text (found : Nat) : isBinary 0 found = false := by
  simp [isBinary]

end Tuned.DiredBinary
