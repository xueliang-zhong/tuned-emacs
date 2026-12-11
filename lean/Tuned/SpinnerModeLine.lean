/-
# Mode-line slot layout in `tuned-spinner`

The mode-line slot is built by `tuned-spinner--slot-draw`:

```elisp
(let* ((label (or (plist-get tuned-spinner--slot :label) ""))
       (width (max (string-width label)
                   (or (plist-get tuned-spinner--slot :width) 0))))
  (setq tuned-spinner--slot (plist-put tuned-spinner--slot :width width))
  (setq tuned-spinner-mode-line
        (concat " " (tuned-spinner-mode-line-frame frame) " "
                (string-replace "%" "%%" label)
                (tuned-spinner--hard-blanks
                 (make-string (- width (string-width label)) ?\s))
                " ")))
```

The two properties that keep the mode line still are proved here:

* the stored label width never decreases, so changing "Staging" to
  "Refreshing" cannot make the slot narrower;
* every frame is padded to the widest frame (`tuned-spinner--slot-pixel-width`),
  so a frame of another width cannot move the text after it.

`tuned-spinner--hard-blanks` also turns every space into a no-break space so
`mode-line-compact` cannot collapse a frame.  The `%` escaping is proved safe
for the mode-line construct language: every `%` in the output begins a `%%`
pair, which the mode line displays as one literal percent.
-/

namespace Tuned.SpinnerModeLine

/-! ## The label width and the stored width -/

/-- `(max (string-width label) (plist-get slot :width))`. -/
def nextWidth (labelWidth oldWidth : Nat) : Nat := max labelWidth oldWidth

theorem nextWidth_ge_label (labelWidth oldWidth : Nat) :
    labelWidth ≤ nextWidth labelWidth oldWidth :=
  Nat.le_max_left _ _

theorem nextWidth_ge_old (labelWidth oldWidth : Nat) :
    oldWidth ≤ nextWidth labelWidth oldWidth :=
  Nat.le_max_right _ _

/-- A label can never make the slot narrower than it was. -/
theorem slot_never_narrows (oldWidth newLabelWidth : Nat) :
    oldWidth ≤ nextWidth newLabelWidth oldWidth :=
  nextWidth_ge_old _ _

/-- Updating the width is monotone in the old width: a wider previous state
stays at least as wide. -/
theorem nextWidth_mono (labelWidth : Nat) {a b : Nat} (h : a ≤ b) :
    nextWidth labelWidth a ≤ nextWidth labelWidth b := by
  unfold nextWidth
  omega

/-- Two consecutive label changes.  The width after the second is at least
the width after the first, and is the maximum of all three numbers. -/
theorem nextWidth_twice (first second old : Nat) :
    nextWidth second (nextWidth first old) =
      max second (max first old) := by
  unfold nextWidth
  omega

/-- The rendered label area is exactly as wide as the stored width. -/
theorem label_area_exact (labelWidth oldWidth : Nat) :
    labelWidth + (nextWidth labelWidth oldWidth - labelWidth) =
      nextWidth labelWidth oldWidth := by
  have h := nextWidth_ge_label labelWidth oldWidth
  omega

/-- The label is never truncated: its own width is a lower bound on the area
that holds it and its padding. -/
theorem label_never_truncated (labelWidth oldWidth : Nat) :
    labelWidth ≤ nextWidth labelWidth oldWidth :=
  nextWidth_ge_label _ _

/-! ## Padding a frame to the widest frame -/

/-- `tuned-spinner--slot-pixel-width`: the maximum of all style frame widths. -/
def slotPixels (frameWidths : List Nat) : Nat :=
  frameWidths.foldr max 0

theorem frameWidth_le_slotPixels {w : Nat} {ws : List Nat} (h : w ∈ ws) :
    w ≤ slotPixels ws := by
  induction ws with
  | nil => simp at h
  | cons x xs ih =>
      simp only [List.mem_cons] at h
      simp only [slotPixels, List.foldr]
      rcases h with rfl | h
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

/-- The number of pixels the slot adds after `frameWidth`. -/
def padPixels (slotWidth frameWidth : Nat) : Nat := slotWidth - frameWidth

/-- A padded frame is exactly as wide as the widest frame. -/
theorem padded_frame_width {frameWidth slotWidth : Nat}
    (h : frameWidth ≤ slotWidth) :
    frameWidth + padPixels slotWidth frameWidth = slotWidth := by
  unfold padPixels
  omega

/-- Padding never changes the content; it only appends blanks. -/
def padBy (n : Nat) (padding : List Char) : List Char :=
  padding ++ List.replicate n ' '

theorem padBy_length (n : Nat) (padding : List Char) :
    (padBy n padding).length = padding.length + n := by
  simp [padBy]

theorem padBy_prefix (n : Nat) (padding : List Char) :
    padding <+: padBy n padding := by
  simp [padBy, List.prefix_append]

/-! ## `%` escaping for mode-line constructs -/

/-- `(string-replace "%" "%%" label)` as a character-level function. -/
def escapePercent : List Char → List Char
  | [] => []
  | '%' :: rest => '%' :: '%' :: escapePercent rest
  | c :: rest => c :: escapePercent rest

/-- A mode-line string is safe when every `%` is part of a `%%` pair.  The
scanner consumes pairs, because `%%` is how the mode line spells one literal
percent. -/
def modeLineSafe : List Char → Bool
  | [] => true
  | '%' :: '%' :: rest => modeLineSafe rest
  | '%' :: _ => false
  | _ :: rest => modeLineSafe rest

theorem escapePercent_safe (xs : List Char) :
    modeLineSafe (escapePercent xs) = true := by
  induction xs with
  | nil => rfl
  | cons c rest ih =>
      by_cases hc : c = '%'
      · subst hc
        simp [escapePercent, modeLineSafe, ih]
      · simp [escapePercent, modeLineSafe, hc, ih]

/-- Number of percents in a string. -/
def countPercent : List Char → Nat
  | [] => 0
  | c :: rest => (if c = '%' then 1 else 0) + countPercent rest

theorem escapePercent_length (xs : List Char) :
    (escapePercent xs).length = xs.length + countPercent xs := by
  induction xs with
  | nil => simp [escapePercent, countPercent]
  | cons c rest ih =>
      by_cases hc : c = '%'
      · subst hc
        simp [escapePercent, countPercent, ih]
        omega
      · rw [show escapePercent (c :: rest) = c :: escapePercent rest by
              simp [escapePercent, hc]]
        simp [countPercent, hc, ih]
        omega

/-- Escaping leaves text without a percent unchanged. -/
theorem escapePercent_eq_self_of_no_percent (xs : List Char)
    (h : countPercent xs = 0) : escapePercent xs = xs := by
  induction xs with
  | nil => rfl
  | cons c rest ih =>
      have hc : c ≠ '%' := by
        intro hc
        subst hc
        simp [countPercent] at h
      have hrest : countPercent rest = 0 := by
        simpa [countPercent, hc] using h
      simp [escapePercent, hc, ih hrest]

end Tuned.SpinnerModeLine
