/-
# Org Babel results: the last lines and the fixed-width text

`tuned-org-babel--tail` walks back from the end of the output buffer, so it
sees the last `count` lines without copying the whole buffer.  A trailing
newline is not an extra result line.  The model keeps the lines that the
walk visits and states the two properties the live redraw relies on: it
returns no more than `count` lines, and what it returns is a suffix of the
output (nothing is invented, reordered or duplicated).

`tuned-org-babel--format-lines` writes each line as `: text`, or just `:` for
an empty line, with a newline after every line.  `parseFormat` is the reader
for that shape; the round-trip theorem says the fixed-width block reads back
to exactly the lines that were written, empty lines included.
-/

namespace Tuned.OrgBabelOutput

/-- Split at newlines.  Unlike `String.splitOn`, the empty text is not a
line: `--tail` returns nil for an empty buffer before it looks. -/
def splitLines : List Char → List (List Char)
  | [] => [[]]
  | '\n' :: rest => [] :: splitLines rest
  | c :: rest =>
      match splitLines rest with
      | [] => [[c]]
      | line :: lines => (c :: line) :: lines

/-- Drop one trailing newline, the one `--tail` discounts. -/
def trimNewline (text : List Char) : List Char :=
  match text.reverse with
  | '\n' :: rest => rest.reverse
  | _ => text

/-- The lines `--tail` keeps, oldest first. -/
def tail (text : List Char) (count : Nat) : List (List Char) :=
  if text.isEmpty then []
  else
    let lines := splitLines (trimNewline text)
    let keep := min count lines.length
    lines.drop (lines.length - keep)

theorem tail_length_le (text : List Char) (count : Nat) :
    (tail text count).length ≤ count := by
  unfold tail
  split
  · simp
  · simp only [List.length_drop]
    omega

theorem splitLines_ne_nil : ∀ text : List Char, splitLines text ≠ []
  | [] => by simp [splitLines]
  | '\n' :: rest => by simp [splitLines]
  | c :: rest => by
      have ih := splitLines_ne_nil rest
      by_cases hc : c = '\n'
      · subst c
        simp [splitLines]
      · rw [splitLines.eq_3 c rest hc]
        cases h : splitLines rest with
        | nil => exact absurd h ih
        | cons line lines => simp

/-- What the walk returns is a suffix of the output: no line is invented,
reordered or duplicated. -/
theorem tail_is_suffix (text : List Char) (count : Nat) :
    ∃ pre, splitLines (trimNewline text) = pre ++ tail text count := by
  unfold tail
  split
  · rename_i h
    have htext : text = [] := by simpa using h
    subst text
    exact ⟨[[]], by simp [trimNewline, splitLines]⟩
  · let lines := splitLines (trimNewline text)
    let keep := min count lines.length
    refine ⟨lines.take (lines.length - keep), ?_⟩
    exact (List.take_append_drop (l := lines) (i := lines.length - keep)).symm

/-- When there is a line to show, the last line is the output's last line. -/
theorem tail_keeps_the_last (text : List Char) (count : Nat)
    (hcount : 0 < count) (hne : trimNewline text ≠ []) :
    (tail text count).getLast? = (splitLines (trimNewline text)).getLast? := by
  unfold tail
  have htext : text.isEmpty = false := by
    cases text with
    | nil => simp [trimNewline] at hne
    | cons _ _ => rfl
  rw [htext]
  simp
  have hlines : splitLines (trimNewline text) ≠ [] := splitLines_ne_nil (trimNewline text)
  have hkeep : 0 < min count (splitLines (trimNewline text)).length := by
    simp [Nat.lt_min, hcount, List.length_pos_iff.mpr hlines]
  have hnot : ¬ (splitLines (trimNewline text)).length ≤
      (splitLines (trimNewline text)).length -
        min count (splitLines (trimNewline text)).length := by
    omega
  rw [List.getLast?_drop]
  simp [hnot]

/-! ## The fixed-width result block -/

/-- The chunk a formatted line becomes when split at its newline. -/
def chunk (line : List Char) : List Char :=
  if line.isEmpty then [':'] else ':' :: ' ' :: line

/-- One line of `#+RESULTS:` text. -/
def formatLine (line : List Char) : List Char :=
  if line.isEmpty then [':', '\n']
  else ':' :: ' ' :: (line ++ ['\n'])

def formatLines : List (List Char) → List Char
  | [] => []
  | line :: rest => formatLine line ++ formatLines rest

/-- The inverse of `formatLines`, for text in the shape it writes: the last
newline leaves an empty final chunk, which is dropped. -/
def parseFormat (text : List Char) : Option (List (List Char)) :=
  match (splitLines text).reverse with
  | [] => some []
  | [] :: chunks => (chunks.reverse).mapM parseChunk
  | _ => none
where
  /-- One fixed-width line: `": "` or a lone `":"`. -/
  parseChunk : List Char → Option (List Char)
    | ':' :: ' ' :: rest => some rest
    | [':'] => some []
    | _ => none

theorem formatLine_eq_chunk (line : List Char) :
    formatLine line = chunk line ++ ['\n'] := by
  by_cases h : line.isEmpty
  · simp [formatLine, chunk, h]
  · simp [formatLine, chunk, h]

theorem splitLines_append_newline (head rest : List Char)
    (h : ∀ c ∈ head, c ≠ '\n') :
    splitLines (head ++ '\n' :: rest) = head :: splitLines rest := by
  induction head with
  | nil => simp [splitLines]
  | cons c cs ih =>
      have hc : c ≠ '\n' := h c (by simp)
      have hcs : ∀ x ∈ cs, x ≠ '\n' := by
        intro x hx
        exact h x (by simp [hx])
      rw [List.cons_append]
      rw [splitLines.eq_3 c (cs ++ '\n' :: rest) hc]
      rw [ih hcs]

theorem splitLines_formatLine_append (line rest : List Char)
    (h : ∀ c ∈ line, c ≠ '\n') :
    splitLines (formatLine line ++ rest) = chunk line :: splitLines rest := by
  rw [formatLine_eq_chunk, List.append_assoc]
  apply splitLines_append_newline
  intro c hc
  by_cases hempty : line.isEmpty
  · have hc' : c = ':' := by simpa [chunk, hempty] using hc
    subst c
    simp
  · have hmem : c = ':' ∨ c = ' ' ∨ c ∈ line := by
      simpa [chunk, hempty] using hc
    rcases hmem with rfl | rfl | hc'
    · simp
    · simp
    · exact h c hc'

theorem splitLines_formatLines (lines : List (List Char))
    (h : ∀ line ∈ lines, ∀ c ∈ line, c ≠ '\n') :
    splitLines (formatLines lines) = lines.map chunk ++ [[]] := by
  induction lines with
  | nil => simp [formatLines, splitLines]
  | cons line rest ih =>
      have hline : ∀ c ∈ line, c ≠ '\n' := h line (by simp)
      have hrest : ∀ l ∈ rest, ∀ c ∈ l, c ≠ '\n' := by
        intro l hl c hc
        exact h l (by simp [hl]) c hc
      simp [formatLines, splitLines_formatLine_append line _ hline, ih hrest]

/-- **The fixed-width block reads back to the lines it was written from.** -/
theorem parseFormat_formatLines (lines : List (List Char))
    (h : ∀ line ∈ lines, ∀ c ∈ line, c ≠ '\n') :
    parseFormat (formatLines lines) = some lines := by
  unfold parseFormat
  rw [splitLines_formatLines lines h]
  have hrev : (lines.map chunk ++ [[]]).reverse = [[]] ++ (lines.map chunk).reverse := by
    simp
  rw [hrev]
  simp only [List.cons_append, List.nil_append]
  rw [List.reverse_reverse]
  have hmap : ∀ ls : List (List Char),
      (ls.map chunk).mapM parseFormat.parseChunk = some ls := by
    intro ls
    induction ls with
    | nil => rfl
    | cons line rest ih =>
        by_cases hempty : line.isEmpty
        · have hline : line = [] := by simpa using hempty
          subst line
          simp [chunk, parseFormat.parseChunk, ih]
        · have hfalse : line.isEmpty = false := by simpa using hempty
          simp [chunk, hfalse, parseFormat.parseChunk, ih]
  exact hmap lines

/-- Every non-empty line starts with `": "`; an empty one is just `":"`. -/
theorem formatLine_shape (line : List Char) :
    formatLine line =
      (if line.isEmpty then [':', '\n']
       else ':' :: ' ' :: (line ++ ['\n'])) := by
  rfl

end Tuned.OrgBabelOutput
