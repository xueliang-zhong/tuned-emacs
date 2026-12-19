/-
# Mathematics in Markdown

The Lisp is `../../lisp/tuned-markdown-math.el`.

A paragraph is cut into plain text and formulas, and a formula into tokens;
the Lisp then changes only how a token is *shown*.

## Goals

* M1 The pieces are the paragraph, cut: nothing is lost, repeated or moved, so
  formulas never overlap and never reach outside the text.
* M2 The same for the tokens of a formula.
* M3 A formula is closed by the delimiter that opened it.
* M4 A dollar sign used as money does not open a formula: an inline `$` body
  is not empty, does not start or end with a blank, and its closing `$` is
  not followed by a digit.
* M5 Inline code is never a formula, and an inline `$` formula does not run
  into it.
* M7 A root is drawn with its bar only over a braced, non-empty radicand,
  and the radicand drawn is what is between the braces.
* M8 A subscript and a superscript share a column only when neither holds a
  script of its own: every piece shown in the column is one step deep.
* M9 An image of text is never narrower than that text, the enlarged
  infinity sign included, so no glyph is cut off at its right edge.
* M10 The arrow over a vector never touches the capitals under it, at any
  font size.
* M11 In an Org buffer, formulas are read only on the lines inside a
  `#+begin_src markdown` block, never on a block's own first or last line.
* M12 Whether a line is inside such a block depends only on the nearest block
  line above it, so the Lisp needs one backward search, not a walk from the
  top of the buffer.
* M13 In an `aligned` environment each column is as wide as its widest
  cell, a column starts after the one before it ends, a right-aligned cell
  ends where its column ends, and no cell leaves its column.
* M14 The group of `\underbrace` ends at the brace that matches its opening
  one, not at the first closing brace.
* M15 In its image the body and the label stay inside the width, and the
  brace lies under the body and above the label.
* M16 Every arrow command has one glyph, and a `long` or capitalised arrow
  is never drawn as the short single one.
* M6 Cutting a `cases` body into cells loses no token, and cuts only at `&`
  and `\\`.
-/

namespace Tuned.MarkdownMath

def blank (c : Char) : Bool := c == ' ' || c == '\t' || c == '\n'

/-- Cut `s` at the first `close` that is not escaped: the text before it and
the text after it. -/
def find (close : List Char) : List Char → Option (List Char × List Char)
  | [] => none
  | '\\' :: d :: r =>
    if close.isPrefixOf ('\\' :: d :: r) then some ([], ('\\' :: d :: r).drop close.length)
    else (find close r).map fun p => ('\\' :: d :: p.1, p.2)
  | c :: r =>
    if close.isPrefixOf (c :: r) then some ([], (c :: r).drop close.length)
    else (find close r).map fun p => (c :: p.1, p.2)

theorem prefix_drop (close s : List Char) (h : close.isPrefixOf s = true) :
    s = close ++ s.drop close.length := by
  obtain ⟨u, hu⟩ := List.isPrefixOf_iff_prefix.mp h
  rw [← hu]; simp

theorem find_split (close s b t : List Char) (h : find close s = some (b, t)) :
    s = b ++ close ++ t := by
  induction s using find.induct close generalizing b t with
  | case1 => simp [find] at h
  | case2 d r hp =>
    simp only [find, ite_eq_left hp, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simpa using prefix_drop _ _ hp
  | case3 d r hp ih =>
    simp only [find, ite_eq_right hp, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨⟨b', t'⟩, hf, rfl, rfl⟩ := h
    simp [ih _ _ hf]
  | case4 c r hn hp =>
    rw [find.eq_3 close c r hn, ite_eq_left hp] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simpa using prefix_drop _ _ hp
  | case5 c r hn hp ih =>
    rw [find.eq_3 close c r hn, ite_eq_right hp] at h
    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨⟨b', t'⟩, hf, rfl, rfl⟩ := h
    simp [ih _ _ hf]

/-- The body and the rest of an inline `$` formula, `s` being what follows the
opening sign. -/
def inline (s : List Char) : Option (List Char × List Char) :=
  match find ['$'] s with
  | none => none
  | some (b, t) =>
    if b.isEmpty || b.head?.any blank || b.getLast?.any blank
        || t.head?.any Char.isDigit || b.contains '`' then none
    else some (b, t)

/-- The formula that starts here: opening delimiter, body, closing delimiter
and the text after it. -/
def opening : List Char → Option (List Char × List Char × List Char × List Char)
  | '\\' :: '[' :: r => (find ['\\', ']'] r).map fun (b, t) => (['\\', '['], b, ['\\', ']'], t)
  | '\\' :: '(' :: r => (find ['\\', ')'] r).map fun (b, t) => (['\\', '('], b, ['\\', ')'], t)
  | '$' :: '$' :: r =>
    match find ['$', '$'] r with
    | some (b, t) => if b.isEmpty then none else some (['$', '$'], b, ['$', '$'], t)
    | none => none
  | '$' :: r => (inline r).map fun (b, t) => (['$'], b, ['$'], t)
  | _ => none

inductive Piece
  | text (s : List Char)
  | math (opener body closer : List Char)
  deriving Repr, DecidableEq

def Piece.chars : Piece → List Char
  | .text s => s
  | .math o b c => o ++ b ++ c

/-- How much of `s` is one run of backticks, or an inline code span, or an
escaped character, or a dollar sign that opens nothing: text, taken whole. -/
def skip : List Char → Nat
  | '\\' :: _ :: _ => 2
  | '$' :: '$' :: _ => 2
  | '`' :: r =>
    let run := '`' :: r.takeWhile (· == '`')
    let after := r.dropWhile (· == '`')
    match find run after with
    | some (b, _) => run.length + b.length + run.length
    | none => run.length
  | _ => 1

def scanAux : Nat → List Char → List Piece
  | 0, s => [.text s]
  | _ + 1, [] => []
  | n + 1, c :: r =>
    match opening (c :: r) with
    | some (o, b, cl, t) => .math o b cl :: scanAux n t
    | none =>
      let k := max 1 (skip (c :: r))
      .text ((c :: r).take k) :: scanAux n ((c :: r).drop k)

def scan (s : List Char) : List Piece := scanAux s.length s

theorem inline_split (s b t : List Char) (h : inline s = some (b, t)) :
    s = b ++ ['$'] ++ t := by
  unfold inline at h
  split at h
  · simp at h
  · rename_i hf
    split at h
    · simp at h
    · injection h with h; injection h with hb ht
      subst hb ht; exact find_split _ _ _ _ hf

/-- M3, and the formula is a prefix of the text. -/
theorem opening_split (s o b c t : List Char) (h : opening s = some (o, b, c, t)) :
    s = o ++ b ++ c ++ t ∧
      (o = ['$'] ∧ c = ['$'] ∨ o = ['$', '$'] ∧ c = ['$', '$'] ∨
       o = ['\\', '['] ∧ c = ['\\', ']'] ∨ o = ['\\', '('] ∧ c = ['\\', ')']) := by
  unfold opening at h
  split at h
  · simp only [Option.map_eq_some_iff] at h
    obtain ⟨⟨b', t'⟩, hf, he⟩ := h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl, rfl⟩ := he
    exact ⟨by rw [find_split _ _ _ _ hf]; simp, by simp⟩
  · simp only [Option.map_eq_some_iff] at h
    obtain ⟨⟨b', t'⟩, hf, he⟩ := h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl, rfl⟩ := he
    exact ⟨by rw [find_split _ _ _ _ hf]; simp, by simp⟩
  · split at h
    · rename_i hf
      split at h
      · simp at h
      · injection h with h; simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        exact ⟨by rw [find_split _ _ _ _ hf]; simp, by simp⟩
    · simp at h
  · simp only [Option.map_eq_some_iff] at h
    obtain ⟨⟨b', t'⟩, hf, he⟩ := h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl, rfl⟩ := he
    exact ⟨by rw [inline_split _ _ _ hf]; simp, by simp⟩
  · simp at h

/-- M1. -/
theorem scanAux_chars (n : Nat) (s : List Char) :
    (scanAux n s).flatMap Piece.chars = s := by
  induction n generalizing s with
  | zero => simp [scanAux, Piece.chars]
  | succ n ih =>
    cases s with
    | nil => simp [scanAux]
    | cons c r =>
      simp only [scanAux]
      split
      · rename_i o b cl t h
        simp only [List.flatMap_cons, Piece.chars, ih]
        exact (opening_split _ _ _ _ _ h).1.symm
      · simp only [List.flatMap_cons, Piece.chars, ih, List.take_append_drop]

theorem scan_chars (s : List Char) : (scan s).flatMap Piece.chars = s :=
  scanAux_chars _ _

/-- M4. -/
theorem inline_not_money (s b t : List Char) (h : inline s = some (b, t)) :
    b ≠ [] ∧ b.head?.any blank = false ∧ b.getLast?.any blank = false ∧
      t.head?.any Char.isDigit = false ∧ b.contains '`' = false := by
  unfold inline at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · rename_i hc
      injection h with h; injection h with hb ht
      subst hb ht
      simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, List.isEmpty_eq_false_iff] at hc
      exact ⟨hc.1.1.1.1, hc.1.1.1.2, hc.1.1.2, hc.1.2, hc.2⟩

/-- M5: a backtick opens no formula. -/
theorem code_opens_nothing (r : List Char) : opening ('`' :: r) = none := by
  rfl

/-- The length of the token at the front: a control word, an escaped
character, a run of blanks, or one character. -/
def tokenLength : List Char → Nat
  | '\\' :: c :: r => if c.isAlpha then 2 + (r.takeWhile Char.isAlpha).length else 2
  | c :: r => if blank c then 1 + (r.takeWhile blank).length else 1
  | [] => 1

def tokensAux : Nat → List Char → List (List Char)
  | 0, s => if s.isEmpty then [] else [s]
  | _ + 1, [] => []
  | n + 1, c :: r =>
    let k := max 1 (tokenLength (c :: r))
    (c :: r).take k :: tokensAux n ((c :: r).drop k)

def tokens (s : List Char) : List (List Char) := tokensAux s.length s

/-- M2. -/
theorem tokensAux_flatten (n : Nat) (s : List Char) : (tokensAux n s).flatten = s := by
  induction n generalizing s with
  | zero => cases s <;> simp [tokensAux]
  | succ n ih =>
    cases s with
    | nil => simp [tokensAux]
    | cons c r => simp only [tokensAux, List.flatten_cons, ih, List.take_append_drop]

theorem tokens_flatten (s : List Char) : (tokens s).flatten = s := tokensAux_flatten _ _

/-- A token that ends a cell. -/
def separator (t : String) : Bool := t == "&" || t == "\\\\"

/-- The first cell, then each later cell with the separator before it.  `d`
counts the braces that are open: a separator inside them does not cut. -/
def cut : Nat → List String → List String × List (String × List String)
  | _, [] => ([], [])
  | d, t :: r =>
    let next := cut (if t == "{" then d + 1 else if t == "}" then d - 1 else d) r
    if d == 0 && separator t then ([], (t, next.1) :: next.2)
    else (t :: next.1, next.2)

/-- M6: nothing is lost. -/
theorem cut_join (d : Nat) (ts : List String) :
    (cut d ts).1 ++ (cut d ts).2.flatMap (fun p => p.1 :: p.2) = ts := by
  induction ts generalizing d with
  | nil => simp [cut]
  | cons t r ih =>
    simp only [cut]
    split <;> simp [ih]

/-- M6: only separators cut. -/
theorem cut_separators (d : Nat) (ts : List String) :
    ∀ p ∈ (cut d ts).2, separator p.1 = true := by
  induction ts generalizing d with
  | nil => simp [cut]
  | cons t r ih =>
    simp only [cut]
    split
    · rename_i h
      simp only [Bool.and_eq_true] at h
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact h.2
      · exact ih _ p hp
    · exact ih _

/-- What `string-trim` removes. -/
def space (c : Char) : Bool := c == ' ' || c == '\t' || c == '\n' || c == '\r'

def trimmed (s : List Char) : List Char :=
  ((s.dropWhile space).reverse.dropWhile space).reverse

/-- The radicand under the bar, from the source after `\sqrt`. -/
def radicand (s : List Char) : Option (List Char) :=
  match trimmed s with
  | '{' :: r =>
    match r.reverse with
    | '}' :: m => if m.isEmpty then none else some m.reverse
    | _ => none
  | _ => none

/-- M7. -/
theorem radicand_spec (s b : List Char) (h : radicand s = some b) :
    trimmed s = '{' :: b ++ ['}'] ∧ b ≠ [] := by
  unfold radicand at h
  split at h
  · rename_i r hr
    split at h
    · rename_i m hm
      split at h
      · simp at h
      · rename_i hne
        injection h with h
        subst h
        have hr' : r = ('}' :: m).reverse := by rw [← hm]; simp
        refine ⟨by rw [hr, hr']; simp, ?_⟩
        intro h0
        apply hne
        simpa using h0
    · simp at h
  · simp at h

/-! ## Two scripts in one column -/

/-- An edit as the walk records it: `shown` is `none` for a drawing, such as
a stacked pair, and `depth` counts the scripts it is in. -/
structure Ed where
  start : Nat
  stop : Nat
  shown : Option (List Char)
  depth : Nat

def slice (body : List Char) (a z : Nat) : List Char := (body.drop a).take (z - a)

/-- A piece that may stand in a column one step below depth `d`. -/
def flat (d : Nat) (e : Ed) : Bool :=
  e.shown == some [] || (e.shown.isSome && e.depth == d + 1)

def columnAux (body : List Char) (d to : Nat) : Nat → List Ed → Option (List Char)
  | pos, [] => some (slice body pos to)
  | pos, e :: es =>
    if flat d e then
      (columnAux body d to e.stop es).map fun r =>
        slice body pos e.start ++ e.shown.getD [] ++ r
    else none

/-- What `from..to` shows with the edits `es`, in order, if it can stand in a
column. -/
def column (body : List Char) (fr to d : Nat) (es : List Ed) : Option (List Char) :=
  (columnAux body d to fr es).map trimmed

theorem columnAux_flat (body : List Char) (d to : Nat) (es : List Ed) :
    ∀ pos r, columnAux body d to pos es = some r → ∀ e ∈ es, flat d e = true := by
  induction es with
  | nil => simp
  | cons e es ih =>
    intro pos r h
    simp only [columnAux] at h
    split at h
    · rename_i hf
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨r', hr, -⟩ := h
      intro e' he'
      rcases List.mem_cons.mp he' with rfl | he'
      · exact hf
      · exact ih _ _ hr e' he'
    · simp at h

/-- M8. -/
theorem column_flat (body : List Char) (fr to d : Nat) (es : List Ed) (r : List Char)
    (h : column body fr to d es = some r) : ∀ e ∈ es, flat d e = true := by
  unfold column at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨r', hr, -⟩ := h
  exact columnAux_flat body d to es fr r' hr

/-! ## Widths -/

/-- The width of a text in tenths of a column; the infinity sign is drawn
`k` tenths wide per column.  `w` is the width of a character. -/
def tenths (w : Char → Nat) (k : Nat) : List Char → Nat
  | [] => 0
  | c :: r => (if c == '∞' then k * w c else 10 * w c) + tenths w k r

/-- `num / 1000` of `unit` per tenth of a column, rounded up. -/
def cover (num unit t : Nat) : Nat := (num * unit * t + 999) / 1000

theorem cover_ge (num unit t : Nat) : num * unit * t ≤ 1000 * cover num unit t := by
  unfold cover
  generalize num * unit * t = x
  omega

/-- The width of two scripts stacked in text of `size` pixels: a column of
it is taken as 0.62 of its size, and 3 pixels are spare. -/
def stackWidth (w : Char → Nat) (k size : Nat) (sub sup : List Char) : Nat :=
  3 + cover 62 size (max (tenths w k sub) (tenths w k sup))

/-- M9 for stacked scripts: each row fits. -/
theorem stack_wide_enough (w : Char → Nat) (k size : Nat) (sub sup : List Char) :
    62 * size * tenths w k sub ≤ 1000 * (stackWidth w k size sub sup - 3) ∧
      62 * size * tenths w k sup ≤ 1000 * (stackWidth w k size sub sup - 3) := by
  have hc := cover_ge 62 size (max (tenths w k sub) (tenths w k sup))
  have h1 : 62 * size * tenths w k sub ≤
      62 * size * max (tenths w k sub) (tenths w k sup) :=
    Nat.mul_le_mul_left _ (Nat.le_max_left _ _)
  have h2 : 62 * size * tenths w k sup ≤
      62 * size * max (tenths w k sub) (tenths w k sup) :=
    Nat.mul_le_mul_left _ (Nat.le_max_right _ _)
  unfold stackWidth
  generalize cover 62 size (max (tenths w k sub) (tenths w k sup)) = c at *
  generalize 62 * size * max (tenths w k sub) (tenths w k sup) = m at *
  generalize 62 * size * tenths w k sub = a at *
  generalize 62 * size * tenths w k sup = b at *
  omega

/-- The width of a root over a text, in columns of `column` pixels: the sign
takes a column, the text 1.04 of its own, and 4 pixels are spare. -/
def rootWidth (w : Char → Nat) (k column : Nat) (text : List Char) : Nat :=
  column + 4 + cover 104 column (tenths w k text)

/-- M9 for a root: the bar reaches past the text. -/
theorem root_wide_enough (w : Char → Nat) (k column : Nat) (text : List Char) :
    104 * column * tenths w k text ≤ 1000 * (rootWidth w k column text - column - 4) := by
  have := cover_ge 104 column (tenths w k text)
  unfold rootWidth
  generalize cover 104 column (tenths w k text) = c at *
  generalize 104 * column * tenths w k text = a at *
  omega

/-- An infinity sign is never narrower than a column. -/
theorem tenths_ge (w : Char → Nat) (k : Nat) (hk : 10 ≤ k) (s : List Char) :
    10 * (s.map w).sum ≤ tenths w k s := by
  induction s with
  | nil => simp [tenths]
  | cons c r ih =>
    simp only [tenths, List.map_cons, List.sum_cons]
    have : 10 * w c ≤ (if c == '∞' then k * w c else 10 * w c) := by
      split
      · exact Nat.mul_le_mul_right _ hk
      · exact Nat.le_refl _
    omega

/-! ## The arrow of a vector -/

/-- Rounded `p` hundredths of a line of `line` pixels. -/
def part (p line : Nat) : Nat := (p * line + 50) / 100

/-- The arrow sits `head` pixels down and its head reaches `head` up and down. -/
def head (line : Nat) : Nat := max 2 (part 11 line)
def room (line : Nat) : Nat := max (part 18 line) 5
def letters (line : Nat) : Nat := part 78 line
def baseline (line : Nat) : Nat := room line + letters line

/-- M10: the bottom of the arrow is above the capitals, taken as 0.72 of the
letters' size, rounded up. -/
theorem arrow_clears (line : Nat) :
    head line + head line < baseline line - (72 * letters line + 99) / 100 := by
  unfold baseline room letters head part
  omega

/-! ## Markdown blocks in Org -/

/-- What a line of an Org buffer is to the blocks. -/
inductive Kind
  | markdown  -- `#+begin_src markdown` or `#+begin_src md`
  | other     -- any other `#+begin_`
  | close     -- any `#+end_`
  | plain
  deriving DecidableEq, Repr

def lower (c : Char) : Char := c.toLower

def tab (c : Char) : Bool := c == ' ' || c == '\t'

def kind (line : List Char) : Kind :=
  let s := (line.dropWhile tab).map lower
  if "#+end_".toList.isPrefixOf s then .close
  else if "#+begin_".toList.isPrefixOf s then
    let rest := s.drop 8
    let name := rest.takeWhile (!tab ·)
    let lang := ((rest.drop name.length).dropWhile tab).takeWhile (!tab ·)
    if name == "src".toList && (lang == "markdown".toList || lang == "md".toList)
    then .markdown else .other
  else .plain

/-- Inside a markdown block after `line`, having been `inside` before it. -/
def step (inside : Bool) (line : List Char) : Bool :=
  match kind line with
  | .markdown => true
  | .other => false
  | .close => false
  | .plain => inside

/-- Which lines may hold a formula, starting `inside` or not. -/
def marks : Bool → List (List Char) → List Bool
  | _, [] => []
  | inside, l :: r => (kind l == .plain && inside) :: marks (step inside l) r

def delimiter (line : List Char) : Bool := kind line != .plain

/-- M11: a marked line is no block line, and the line count is kept. -/
theorem marks_plain (inside : Bool) (ls : List (List Char)) :
    (marks inside ls).length = ls.length ∧
      (ls.zip (marks inside ls)).all (fun p => !p.2 || kind p.1 == .plain) = true := by
  induction ls generalizing inside with
  | nil => simp [marks]
  | cons l r ih =>
    obtain ⟨h1, h2⟩ := ih (step inside l)
    refine ⟨by simp [marks, h1], ?_⟩
    simp only [marks, List.zip_cons_cons, List.all_cons, h2, Bool.and_true]
    cases h : kind l <;> simp [h]

/-- M12: after any lines, being inside depends on the last block line only. -/
theorem run_last (inside : Bool) (ls : List (List Char)) :
    ls.foldl step inside =
      ((ls.filter delimiter).getLast?.map (fun d => kind d == .markdown)).getD inside := by
  induction ls generalizing inside with
  | nil => simp
  | cons l r ih =>
    rw [List.foldl_cons, ih]
    by_cases hd : delimiter l = true
    · rw [List.filter_cons_of_pos hd, List.getLast?_cons]
      cases hr : (r.filter delimiter).getLast? with
      | some d => simp
      | none =>
        simp only [Option.map_none, Option.getD_none, Option.getD_some, Option.map_some]
        unfold delimiter at hd
        unfold step
        cases h : kind l <;> simp_all
    · rw [List.filter_cons_of_neg hd]
      have : step inside l = inside := by
        unfold delimiter at hd
        unfold step
        cases h : kind l <;> simp_all
      rw [this]

/-! ## The columns of `aligned` -/

/-- Two rows of widths, column by column, the wider of each. -/
def mergeMax : List Nat → List Nat → List Nat
  | [], b => b
  | a, [] => a
  | x :: a, y :: b => max x y :: mergeMax a b

theorem mergeMax_getD (a b : List Nat) (j : Nat) :
    (mergeMax a b).getD j 0 = max (a.getD j 0) (b.getD j 0) := by
  induction a generalizing b j with
  | nil => simp [mergeMax]
  | cons x a ih =>
    cases b with
    | nil => simp [mergeMax]
    | cons y b =>
      cases j with
      | zero => simp [mergeMax]
      | succ j => simp only [mergeMax, List.getD_cons_succ]; exact ih b j

/-- The width of each column: the widest of its cells. -/
def columnWidths (rows : List (List Nat)) : List Nat := rows.foldl mergeMax []

theorem foldl_mergeMax_ge (rows : List (List Nat)) (acc : List Nat) (j : Nat) :
    acc.getD j 0 ≤ (rows.foldl mergeMax acc).getD j 0 ∧
      ∀ row ∈ rows, row.getD j 0 ≤ (rows.foldl mergeMax acc).getD j 0 := by
  induction rows generalizing acc with
  | nil => simp
  | cons row rows ih =>
    obtain ⟨h1, h2⟩ := ih (mergeMax acc row)
    rw [mergeMax_getD] at h1
    refine ⟨by simp only [List.foldl_cons]; omega, ?_⟩
    intro r hr
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hr with rfl | hr
    · omega
    · exact h2 r hr

/-- M13: no cell is wider than its column. -/
theorem cell_le_column (rows : List (List Nat)) (row : List Nat) (h : row ∈ rows)
    (j : Nat) : row.getD j 0 ≤ (columnWidths rows).getD j 0 :=
  (foldl_mergeMax_ge rows [] j).2 row h

/-- The space after column `i`: one column after a right-aligned one, so that
`=` follows its left side, and three between pairs.  Widths are in tenths of
a column. -/
def gap (i : Nat) : Nat := if i % 2 = 0 then 10 else 30

/-- Where each column starts, the first at `at`. -/
def starts : List Nat → Nat → Nat → List Nat
  | [], _, _ => []
  | c :: cs, pos, i => pos :: starts cs (pos + c + gap i) (i + 1)

theorem starts_length (cs : List Nat) (pos i : Nat) :
    (starts cs pos i).length = cs.length := by
  induction cs generalizing pos i with
  | nil => simp [starts]
  | cons c cs ih => simp [starts, ih]

/-- M13: a column starts after the one before it ends. -/
theorem starts_apart (cs : List Nat) (pos i j : Nat) (hj : j + 1 < cs.length) :
    (starts cs pos i).getD j 0 + cs.getD j 0 + gap (i + j) =
      (starts cs pos i).getD (j + 1) 0 := by
  induction cs generalizing pos i j with
  | nil => simp at hj
  | cons c cs ih =>
    cases cs with
    | nil => simp at hj
    | cons c' cs' =>
      cases j with
      | zero => simp [starts]
      | succ j =>
        have := ih (pos + c + gap i) (i + 1) j (by simp at hj ⊢; omega)
        simp only [starts, List.getD_cons_succ] at this ⊢
        rw [show i + (j + 1) = i + 1 + j by omega]
        exact this

/-- Where a cell of width `w` starts in column `j`, which starts at `s` and is
`c` wide: even columns are right-aligned, odd ones left-aligned. -/
def cellX (j s c w : Nat) : Nat := if j % 2 = 0 then s + c - w else s

/-- M13: a cell stays in its column, and a right-aligned one ends with it. -/
theorem cell_in_column (j s c w : Nat) (hw : w ≤ c) :
    s ≤ cellX j s c w ∧ cellX j s c w + w ≤ s + c ∧
      (j % 2 = 0 → cellX j s c w + w = s + c) := by
  unfold cellX
  split <;> omega

/-! ## Braced groups and the brace under a formula -/

/-- How many tokens of `ts`, read with `d` braces already open, end with the
brace that closes the first of them. -/
def groupEnd : Nat → List String → Option Nat
  | _, [] => none
  | d, t :: r =>
    if t == "}" && d == 1 then some 1
    else
      let d' := if t == "{" then d + 1 else if t == "}" then d - 1 else d
      (groupEnd d' r).map (· + 1)

def depth (d : Nat) (t : String) : Nat :=
  if t == "{" then d + 1 else if t == "}" then d - 1 else d

/-- M14: the group ends in a closing brace met with one brace open. -/
theorem groupEnd_closes (d : Nat) (ts : List String) (n : Nat)
    (h : groupEnd d ts = some n) :
    0 < n ∧ ts[n - 1]? = some "}" ∧ (ts.take (n - 1)).foldl depth d = 1 := by
  induction ts generalizing d n with
  | nil => simp [groupEnd] at h
  | cons t r ih =>
    simp only [groupEnd] at h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      injection h with h
      subst h
      simp [hc.1, hc.2]
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨m, hm, rfl⟩ := h
      obtain ⟨h0, h1, h2⟩ := ih _ _ hm
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      refine ⟨by omega, ?_, ?_⟩
      · simpa using h1
      · simpa [depth] using h2

structure Under where
  width : Nat
  bodyX : Nat
  labelX : Nat
  height : Nat
  baseline : Nat
  braceTop : Nat
  braceHeight : Nat
  labelBaseline : Nat

/-- The picture of a body over a brace over its label, in lines of `line`
pixels and columns of `column`; the widths are in tenths of a column, and the
label is written three quarters the size. -/
def under (line column body label : Nat) : Under :=
  let bw := (column * body + 9) / 10
  let lw := (75 * column * label + 999) / 1000
  let width := max bw lw + 4
  let braceHeight := max 4 ((30 * line + 50) / 100)
  let labelBaseline := line + braceHeight + (70 * line + 50) / 100
  { width := width, bodyX := (width - bw) / 2, labelX := (width - lw) / 2,
    height := labelBaseline + (25 * line) / 100 + 2,
    baseline := (78 * line + 50) / 100, braceTop := line,
    braceHeight := braceHeight, labelBaseline := labelBaseline }

/-- M15: neither row leaves the picture. -/
theorem under_wide_enough (line column body label : Nat) :
    let u := under line column body label
    u.bodyX + (column * body + 9) / 10 ≤ u.width ∧
      u.labelX + (75 * column * label + 999) / 1000 ≤ u.width := by
  simp only [under]
  generalize (column * body + 9) / 10 = a
  generalize (75 * column * label + 999) / 1000 = b
  omega

/-- M15: from top to bottom: body, brace, label. -/
theorem under_stacked (line column body label : Nat) (h : 3 ≤ line) :
    let u := under line column body label
    u.baseline < u.braceTop ∧ u.braceTop + u.braceHeight < u.labelBaseline ∧
      u.labelBaseline < u.height := by
  simp only [under]
  omega

/-! ## Arrows -/

def arrows : List (String × Char) :=
  [("to", '→'), ("rightarrow", '→'), ("gets", '←'),
   ("leftarrow", '←'), ("leftrightarrow", '↔'), ("Rightarrow", '⇒'),
   ("Leftarrow", '⇐'), ("Leftrightarrow", '⇔'), ("longrightarrow", '⟶'),
   ("longleftarrow", '⟵'), ("longleftrightarrow", '⟷'), ("Longrightarrow", '⟹'),
   ("Longleftarrow", '⟸'), ("Longleftrightarrow", '⟺'), ("implies", '⟹'),
   ("impliedby", '⟸'), ("iff", '⟺'), ("mapsto", '↦'),
   ("longmapsto", '⟼'), ("hookrightarrow", '↪'), ("hookleftarrow", '↩'),
   ("twoheadrightarrow", '↠'), ("rightsquigarrow", '⇝'), ("leadsto", '⇝'),
   ("uparrow", '↑'), ("downarrow", '↓'), ("updownarrow", '↕'),
   ("Uparrow", '⇑'), ("Downarrow", '⇓'), ("nearrow", '↗'),
   ("searrow", '↘'), ("swarrow", '↙'), ("nwarrow", '↖')]

/-- M16: no command is listed twice. -/
theorem arrows_once : (arrows.map (·.1)).Nodup := by decide

/-- M16: none of the long or double arrows looks like a short one. -/
theorem arrows_distinct :
    ∀ p ∈ arrows, p.1 ∈ ["Rightarrow", "Leftarrow", "longrightarrow",
        "longleftarrow", "Longrightarrow", "Longleftarrow", "implies"] →
      p.2 ≠ '→' ∧ p.2 ≠ '←' := by decide

end Tuned.MarkdownMath
