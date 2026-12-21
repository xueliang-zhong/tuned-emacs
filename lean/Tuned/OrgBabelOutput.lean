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

/-! ## The tail, stated from what the program printed -/

/-- Complete lines, each ended by a newline. -/
def printed (lines : List (List Char)) : List Char :=
  lines.flatMap fun line => line ++ ['\n']

def NoNewline (line : List Char) : Prop := ∀ c ∈ line, c ≠ '\n'

theorem splitLines_single (line : List Char) (h : NoNewline line) :
    splitLines line = [line] := by
  induction line with
  | nil => simp [splitLines]
  | cons c cs ih =>
      have hc : c ≠ '\n' := h c (by simp)
      rw [splitLines.eq_3 c cs hc, ih (fun x hx => h x (by simp [hx]))]

theorem splitLines_printed_append (lines : List (List Char))
    (h : ∀ line ∈ lines, NoNewline line) (rest : List Char) :
    splitLines (printed lines ++ rest) = lines ++ splitLines rest := by
  induction lines with
  | nil => simp [printed]
  | cons line more ih =>
      have hline := h line (by simp)
      have hmore := ih (fun l hl => h l (by simp [hl]))
      simp only [printed, List.flatMap_cons, List.append_assoc, List.cons_append,
        List.nil_append] at hmore ⊢
      rw [splitLines_append_newline line _ hline, hmore]

theorem trimNewline_append (text : List Char) : trimNewline (text ++ ['\n']) = text := by
  simp [trimNewline]

theorem trimNewline_of_last (text : List Char) (c : Char) (hc : c ≠ '\n') :
    trimNewline (text ++ [c]) = text ++ [c] := by
  unfold trimNewline
  rw [List.reverse_append]
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
  split
  · rename_i heq
    injection heq with h1 _
    exact absurd h1 hc
  · rfl

/-- **Finished output**: the tail is exactly the last `count` lines printed,
empty lines included. -/
theorem tail_printed (lines : List (List Char)) (count : Nat)
    (hne : lines ≠ []) (h : ∀ line ∈ lines, NoNewline line) :
    tail (printed lines) count = lines.drop (lines.length - count) := by
  have split : lines = lines.dropLast ++ [lines.getLast hne] :=
    (List.dropLast_concat_getLast hne).symm
  generalize hinit : lines.dropLast = init at split
  generalize hlast : lines.getLast hne = last at split
  subst split
  have hp : printed (init ++ [last]) = (printed init ++ last) ++ ['\n'] := by
    simp [printed]
  have hs : splitLines (printed init ++ last) = init ++ [last] := by
    rw [splitLines_printed_append _ (fun l hl => h l (by simp [hl])),
      splitLines_single _ (h last (by simp))]
  have hempty : (printed (init ++ [last])).isEmpty = false := by
    rw [hp]; simp
  unfold tail
  rw [hempty, hp, trimNewline_append, hs]
  simp only [Bool.false_eq_true, ite_false]
  congr 1
  omega

/-- **Live output**, the last line still being written: it counts as a line. -/
theorem tail_partial (lines : List (List Char)) (part : List Char) (count : Nat)
    (hne : part ≠ []) (hpart : NoNewline part)
    (h : ∀ line ∈ lines, NoNewline line) :
    tail (printed lines ++ part) count =
      (lines ++ [part]).drop ((lines ++ [part]).length - count) := by
  have split : part = part.dropLast ++ [part.getLast hne] :=
    (List.dropLast_concat_getLast hne).symm
  have hc : part.getLast hne ≠ '\n' := hpart _ (List.getLast_mem hne)
  have htrim : trimNewline (printed lines ++ part) = printed lines ++ part := by
    rw [split, ← List.append_assoc]
    exact trimNewline_of_last _ _ hc
  have hempty : (printed lines ++ part).isEmpty = false := by
    cases part with
    | nil => exact absurd rfl hne
    | cons _ _ => simp
  unfold tail
  rw [hempty, htrim, splitLines_printed_append _ h, splitLines_single _ hpart]
  simp only [Bool.false_eq_true, ite_false]
  congr 1
  omega

end Tuned.OrgBabelOutput
