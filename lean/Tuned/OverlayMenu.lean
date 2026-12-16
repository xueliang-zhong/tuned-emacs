import Tuned.TextWidth

/-
# The terminal completion menu, drawn over the text

A terminal has no child frame in this configuration, so the menu is overlays
on the screen lines next to point.  What the user needs:

* no line of the buffer moves down because the menu opened;
* a covered line keeps its text on both sides of the menu, at its columns;
* a covered line does not get wider than the window, so it does not wrap;
* the menu stays inside the window.

```elisp
(defun tuned-completion--compose (text column row)
  (let ((width (string-width text))
        (end (+ column (string-width row))))
    (concat (truncate-string-to-width text column 0 ?\s)
            row
            (if (> width end)
                (truncate-string-to-width text width end ?\s)
              ""))))

(defun tuned-completion--side (wanted row below)
  (let ((above (and (> wanted below) (> row below))))
    (cons above (max 1 (min wanted (if above row below))))))
```

Widths are display columns, as in `Tuned.TextWidth`.  `--visible-text` is
modelled by `expand`: invisible characters are dropped and tabs become spaces
up to the next stop, counted from the column where the screen line starts.
-/

namespace Tuned.OverlayMenu

open Tuned.TextWidth

def spaces (n : Nat) : List Char := List.replicate n ' '

theorem textWidth_spaces (n : Nat) : textWidth (spaces n) = n := by
  induction n with
  | zero => rfl
  | succ k ih =>
      have h : charWidth ' ' = 1 := by decide
      have e : spaces (k + 1) = ' ' :: spaces k := by
        simp [spaces, List.replicate_succ]
      rw [e]
      simp [textWidth, h, ih]
      omega

/-- `(truncate-string-to-width text n 0 ?\s)`: the first `n` columns, with
spaces where a wide character or the end of the text leaves some unused. -/
def left (text : List Char) (n : Nat) : List Char :=
  cutColumns text n ++ spaces (n - textWidth (cutColumns text n))

theorem left_width (text : List Char) (n : Nat) : textWidth (left text n) = n := by
  have h := cutColumns_width_le text n
  simp [left, textWidth_append, textWidth_spaces]
  omega

/-- `(truncate-string-to-width text width n ?\s)`: the text after column `n`,
with spaces for the half of a wide character that column `n` cuts. -/
def dropColumns : List Char → Nat → List Char
  | [], _ => []
  | c :: rest, n =>
      if n = 0 then c :: rest
      else if charWidth c ≤ n then dropColumns rest (n - charWidth c)
      else spaces (charWidth c - n) ++ rest

theorem dropColumns_width (text : List Char) (n : Nat) :
    textWidth (dropColumns text n) = textWidth text - n := by
  induction text generalizing n with
  | nil => simp [dropColumns, textWidth]
  | cons c rest ih =>
      unfold dropColumns
      split
      · subst_vars; simp
      · split
        · simp [textWidth, ih]; omega
        · simp [textWidth, textWidth_append, textWidth_spaces]; omega

def compose (text : List Char) (column : Nat) (row : List Char) : List Char :=
  left text column ++ row ++
    (if column + textWidth row < textWidth text then
      dropColumns text (column + textWidth row)
    else [])

/-- A covered line is as wide as it was, or ends where the menu ends. -/
theorem compose_width (text : List Char) (column : Nat) (row : List Char) :
    textWidth (compose text column row)
      = max (textWidth text) (column + textWidth row) := by
  unfold compose
  split
  · simp [textWidth_append, left_width, dropColumns_width]; omega
  · simp [textWidth_append, left_width]; omega

/-- So a line that fitted the window still fits, and does not wrap. -/
theorem compose_fits {text row : List Char} {column window : Nat}
    (ht : textWidth text ≤ window) (hm : column + textWidth row ≤ window) :
    textWidth (compose text column row) ≤ window := by
  rw [compose_width]; omega

/-- The menu row starts at exactly `column`, after the line's own text. -/
theorem compose_row_at_column (text : List Char) (column : Nat) (row : List Char) :
    ∃ before after, compose text column row = before ++ row ++ after ∧
      textWidth before = column ∧ cutColumns text column <+: before := by
  refine ⟨left text column, _, rfl, left_width _ _, ?_⟩
  exact List.prefix_append _ _

/-- The column the menu is drawn at: the word's, pulled left to fit. -/
def clamp (wanted limit width : Nat) : Nat := min wanted (limit - width)

theorem clamp_fits (wanted limit width : Nat) (h : width ≤ limit) :
    clamp wanted limit width + width ≤ limit := by
  unfold clamp; omega

theorem clamp_keeps_a_word_that_fits {wanted limit width : Nat}
    (h : wanted + width ≤ limit) : clamp wanted limit width = wanted := by
  unfold clamp; omega

/-- The screen lines from the first covered one: each menu row replaces one
line, and a row with no line left is added after the end of the buffer. -/
def cover (column : Nat) : List (List Char) → List (List Char) → List (List Char)
  | lines, [] => lines
  | [], row :: rows => (spaces column ++ row) :: cover column [] rows
  | line :: lines, row :: rows =>
      compose line column row :: cover column lines rows

theorem cover_length (column : Nat) (lines rows : List (List Char)) :
    (cover column lines rows).length = max lines.length rows.length := by
  induction rows generalizing lines with
  | nil => simp [cover]
  | cons row rows ih =>
      cases lines with
      | nil => simp [cover, ih]
      | cons line lines => simp [cover, ih]

/-- The menu drawn from line `first` of the buffer. -/
def draw (column first : Nat) (lines rows : List (List Char)) : List (List Char) :=
  lines.take first ++ cover column (lines.drop first) rows

/-- The point of the whole design: where there is text to cover, the buffer
shows the same number of lines, so nothing is pushed down. -/
theorem draw_moves_nothing (column first : Nat) (lines rows : List (List Char))
    (h : first + rows.length ≤ lines.length) :
    (draw column first lines rows).length = lines.length := by
  simp [draw, cover_length]; omega

/-- Lines are added only past the end, where there is nothing to move. -/
theorem draw_length (column first : Nat) (lines rows : List (List Char))
    (h : first ≤ lines.length) :
    (draw column first lines rows).length
      = max lines.length (first + rows.length) := by
  simp [draw, cover_length]; omega

theorem cover_after (column : Nat) (lines rows : List (List Char))
    (h : rows.length ≤ lines.length) :
    (cover column lines rows).drop rows.length = lines.drop rows.length := by
  induction rows generalizing lines with
  | nil => simp [cover]
  | cons row rows ih =>
      cases lines with
      | nil => simp at h
      | cons line lines =>
          simp [cover]
          exact ih lines (by simpa using h)

/-- Lines before the menu are untouched. -/
theorem draw_before (column first : Nat) (lines rows : List (List Char))
    (h : first ≤ lines.length) :
    (draw column first lines rows).take first = lines.take first := by
  unfold draw
  rw [List.take_append_of_le_length (by simp; omega)]
  rw [List.take_take, Nat.min_self]


/-- Lines after the menu are untouched. -/
theorem draw_after (column first : Nat) (lines rows : List (List Char))
    (h : first + rows.length ≤ lines.length) :
    (draw column first lines rows).drop (first + rows.length)
      = lines.drop (first + rows.length) := by
  have hl : (lines.take first).length = first := by simp; omega
  have hr : rows.length ≤ (lines.drop first).length := by simp; omega
  unfold draw
  rw [List.drop_append, hl]
  rw [List.drop_of_length_le (by omega), List.nil_append]
  have e : first + rows.length - first = rows.length := by omega
  rw [e, cover_after column _ _ hr, List.drop_drop]

/-- `tuned-completion--side`: (above, rows). -/
def side (wanted row below : Int) : Bool × Int :=
  let above := decide (below < wanted) && decide (below < row)
  (above, max 1 (min wanted (if above then row else below)))

/-- With a line free on either side of point, the menu stays in the window. -/
theorem side_fits (wanted row below : Int) (_hr : 0 ≤ row) (_hb : 0 ≤ below)
    (_hw : 0 < wanted) (_room : 0 < row ∨ 0 < below) :
    (side wanted row below).2 ≤
      if (side wanted row below).1 then row else below := by
  by_cases h1 : below < wanted <;> by_cases h2 : below < row <;>
    simp [side, h1, h2] <;> omega

theorem side_rows (wanted row below : Int) (_hw : 0 < wanted) :
    0 < (side wanted row below).2 ∧ (side wanted row below).2 ≤ wanted := by
  simp only [side]; omega

/-- A menu that fits below point is drawn there, whole. -/
theorem side_below (wanted row below : Int) (hw : 0 < wanted)
    (h : wanted ≤ below) : side wanted row below = (false, wanted) := by
  have h1 : ¬ below < wanted := by omega
  simp [side, h1]; omega

/-- A character of the buffer and whether it is invisible. -/
abbrev Seen := Char × Bool

/-- Spaces up to the next tab stop. -/
def stop (tab column : Nat) : Nat := tab - column % tab

def expand (tab : Nat) : Nat → List Seen → List Char
  | _, [] => []
  | column, (c, hidden) :: rest =>
      if hidden then expand tab column rest
      else if c = '\t' then
        spaces (stop tab column) ++ expand tab (column + stop tab column) rest
      else c :: expand tab (column + charWidth c) rest

theorem expand_has_no_tab (tab column : Nat) (text : List Seen) :
    '\t' ∉ expand tab column text := by
  induction text generalizing column with
  | nil => simp [expand]
  | cons head rest ih =>
      obtain ⟨c, hidden⟩ := head
      unfold expand
      split
      · exact ih _
      · split
        · simp [spaces, ih, List.mem_replicate]
        · rename_i h
          simp [ih, Ne.symm h]

/-- A tab ends on a multiple of the tab width and takes at least a column. -/
theorem stop_reaches_a_tab_stop (tab column : Nat) (h : 0 < tab) :
    0 < stop tab column ∧ (column + stop tab column) % tab = 0 := by
  have hm := Nat.mod_lt column h
  have hd := Nat.div_add_mod column tab
  unfold stop
  refine ⟨by omega, ?_⟩
  have e : column + (tab - column % tab) = tab * (column / tab) + tab := by omega
  rw [e, Nat.add_mod_right, Nat.mul_mod_right]

end Tuned.OverlayMenu
