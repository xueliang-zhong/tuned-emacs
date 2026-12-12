/-
# `tuned-dired-preview--binary-text-p`: the control-character ratio

```elisp
(defun tuned-dired-preview--binary-text-p (text)
  (or (and (string-search "\0" text) t)
      (let* ((total (length text))
             (limit (/ total 20))
             (controls 0) (pos 0))
        (and (> total 0)
             (progn
               (while (and (<= controls limit)
                           (string-match "[\x01-\x07\x0b\x0e-\x1f]" text pos))
                 (setq controls (1+ controls) pos (match-end 0)))
               (> controls limit))))))
```

A NUL byte is binary outright.  Otherwise the docstring says a text is
binary when "more than one control character in twenty" is not a tab,
newline, return, form feed or backspace.  The code compares the count with
the *floor* of `total / 20` and stops counting at `limit + 1`.  The model
proves that this is exactly "more than 5 %", with nothing lost to the
rounding, and that stopping early does not change the answer.  `binaryText`
adds the NUL clause; `binary_text_iff` is the whole predicate.

The old model had no NUL clause, so a text of NULs could be called text by
the model while the code calls it binary.  The gap is closed here.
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

/-- The whole predicate: a NUL byte is binary, or the control ratio is. -/
def binaryText (nul : Bool) (total found : Nat) : Bool :=
  nul || isBinary total found

/-- A NUL byte is binary whatever the rest of the text is. -/
theorem nul_is_binary (total found : Nat) :
    binaryText true total found = true := by
  simp [binaryText]

/-- Without a NUL the NUL clause adds nothing. -/
theorem no_nul_agrees (total found : Nat) :
    binaryText false total found = isBinary total found := by
  simp [binaryText]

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

/-- The complete verdict: a NUL byte, or more than one control in twenty. -/
theorem binary_text_iff (nul : Bool) (total found : Nat) (h : 0 < total) :
    binaryText nul total found = true ↔ nul = true ∨ total < 20 * found := by
  unfold binaryText
  rw [Bool.or_eq_true]
  constructor
  · rintro (hn | hr)
    · exact Or.inl hn
    · exact Or.inr ((binary_iff_more_than_five_percent total found h).1 hr)
  · rintro (hn | hr)
    · exact Or.inl hn
    · exact Or.inr ((binary_iff_more_than_five_percent total found h).2 hr)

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
