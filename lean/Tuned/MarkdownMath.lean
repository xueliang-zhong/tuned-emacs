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

end Tuned.MarkdownMath
