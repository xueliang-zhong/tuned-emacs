/-
# `tuned-ivy-orderless-re-builder`: the `!` of an ivy query

```elisp
(defun tuned-ivy-orderless-re-builder (str)
  ...
  (dolist (word words)
    (let* ((len (length word))
           (bang (and (> len 1)
                      (cond ((eq (aref word 0) ?!) 'prefix)
                            ((eq (aref word (1- len)) ?!) 'suffix))))
           (core (cond ((eq bang 'prefix) (substring word 1))
                       ((eq bang 'suffix) (substring word 0 -1))
                       (t word))))
      (dolist (re (cdr (orderless-compile core)))
        (push (cons re (not bang)) matchers))))
  (or (nreverse matchers) ""))
```

The wrapper compiles each word without its bang and marks every regexp from
that word with `(not bang)`: a plain word gets `t`, a word with a `!` gets
`nil`, ivy's negative matcher.  `orderless-without-literal` was the first
attempt, but its regexp is anchored to the whole string (`\`` ... `\'`), so a
line of a swiper buffer can never satisfy it; `ivy--re-filter` applies a
negative matcher to a whole candidate and `swiper-isearch` applies it to one
line.  `orderless-compile core` may return several regexps for one word; the
model keeps one literal per word, which is enough for the polarity question
because every regexp from a word gets the same `(not bang)`.

The model states a condition as a literal text and whether it must or must
not occur.  `negated` is the cdr of ivy's `(RE . MATCH-P)` matcher:
`ivy--re-filter` applies a negative regexp to whole candidates, and
`swiper-isearch` applies it to one line.  A positive component in orderless
also matches as a regexp, which only widens a match; the model takes the
literal part, which is enough for the polarity question the wrapper answers.
A word carries at most one `!`, at either end; repeated bangs (`!!foo`) and
the other affix dispatchers are outside the model.
-/

namespace Tuned.IvyOrderless

abbrev Str := List Char

/-- The suffix after the first occurrence of `needle`, or `none` when `needle`
does not occur. -/
def afterFirst (needle haystack : Str) : Option Str :=
  match List.isPrefixOf? needle haystack with
  | some rest => some rest
  | none =>
    match haystack with
    | [] => none
    | _ :: rest => afterFirst needle rest

/-- `needle` occurs in `haystack`. -/
def contains (needle haystack : Str) : Bool := (afterFirst needle haystack).isSome

/-- One condition of a query: a literal that must occur, or must not. -/
structure Condition where
  text : Str
  negated : Bool
  deriving DecidableEq, Repr

/-- Whether one condition holds of a candidate. -/
def holds (cond : Condition) (candidate : Str) : Bool :=
  contains cond.text candidate != cond.negated

/-- An ivy list's filter: every condition of the query holds. -/
def satisfies (conditions : List Condition) (candidate : Str) : Bool :=
  conditions.all fun cond => holds cond candidate

/-- One affix dispatch: a leading or trailing `!` is removed and says that the
rest is negated. -/
def stripBang (raw : Str) : Str × Bool :=
  match raw with
  | '!' :: rest => (rest, true)
  | _ =>
    match raw.reverse with
    | '!' :: rest => (rest.reverse, true)
    | _ => (raw, false)

/-- The condition a raw word compiles to.  orderless ignores a lone `!` (the
dispatcher returns `ignore`), so that word adds none. -/
def condition (raw : Str) : Option Condition :=
  match raw with
  | ['!'] => none
  | _ =>
    let (text, negated) := stripBang raw
    some { text := text, negated := negated }

/-- The Lisp now: the word is compiled without its bang and marked with
ivy's negative matcher, `(RE . nil)`. -/
def compileNew (words : List Str) : List Condition := words.filterMap condition

/-- The Lisp without the wrapper: `!` is `orderless-not`, a predicate, and the
adapter drops predicates, so a negated word adds nothing. -/
def compileOld (words : List Str) : List Condition :=
  words.filterMap fun raw =>
    match stripBang raw with
    | (_text, true) => none
    | (text, false) => some { text := text, negated := false }

/-! ## The raw adapter loses a `!` -/

/-- "foo !bar" has no condition for `bar` without the wrapper. -/
theorem old_drops_the_negation :
    compileOld ["foo".toList, "!bar".toList]
      = [{ text := "foo".toList, negated := false }] := by
  decide

/-- Therefore the excluded word is accepted. -/
theorem old_accepts_the_excluded_word :
    satisfies (compileOld ["foo".toList, "!bar".toList]) "foo-bar".toList = true := by
  decide

/-- **The wrapper rejects it.** -/
theorem new_rejects_the_excluded_word :
    satisfies (compileNew ["foo".toList, "!bar".toList]) "foo-bar".toList = false := by
  decide

/-- And keeps the candidates without it. -/
theorem new_keeps_the_others :
    satisfies (compileNew ["foo".toList, "!bar".toList]) "foo-baz".toList = true := by
  decide

/-- A negated word is a literal negation: the candidate has no `bar`. -/
theorem new_negation_is_literal (candidate : Str) :
    satisfies (compileNew ["!bar".toList]) candidate = true ↔
      contains "bar".toList candidate = false := by
  simp [compileNew, condition, stripBang, satisfies, holds]

/-- A lone `!` is ignored on both sides, as `orderless-affix-dispatch` does. -/
theorem lone_bang_adds_no_condition :
    compileNew ["!".toList] = [] := by
  decide

/-- So a query of just `!` still lists everything. -/
theorem lone_bang_matches_everything (candidate : Str) :
    satisfies (compileNew ["!".toList]) candidate = true := by
  simp [compileNew, condition, satisfies]

/-- The affix dispatcher also reads a trailing `!`. -/
theorem suffix_bang_also_negates :
    satisfies (compileNew ["bar!".toList]) "foo-bar".toList = false ∧
      satisfies (compileNew ["bar!".toList]) "foo-baz".toList = true := by
  decide

/-- Without a `!` the two agree; only a negated word changes. -/
theorem new_agrees_on_plain_words :
    compileNew ["foo".toList, "ba".toList]
      = compileOld ["foo".toList, "ba".toList] := by
  decide

/-! ## The words match in any order -/

/-- Permuting the composed conditions does not change the answer. -/
theorem satisfies_perm {cs cs' : List Condition} (h : cs.Perm cs') (candidate : Str) :
    satisfies cs candidate = satisfies cs' candidate := by
  simpa [satisfies] using h.all_eq (f := fun cond => holds cond candidate)

/-- The query's word order does not matter: two permuted queries give the same
answer, which is what orderless means by "any order". -/
theorem new_order_independent {words words' : List Str} (h : words.Perm words')
    (candidate : Str) :
    satisfies (compileNew words) candidate = satisfies (compileNew words') candidate :=
  satisfies_perm (h.filterMap condition) candidate

/-- "fo ba" and "ba fo" both find a candidate with the words reversed. -/
theorem new_matches_in_any_order :
    satisfies (compileNew ["fo".toList, "ba".toList]) "bar-foo".toList = true ∧
      satisfies (compileNew ["ba".toList, "fo".toList]) "bar-foo".toList = true := by
  decide

/-! ## What ivy's previous builder did -/

/-- `ivy--regex-plus` joins the words with `.*`: the second word is searched
only after the first. -/
def inOrder : List Str → Str → Bool
  | [], _ => true
  | word :: rest, candidate =>
    match afterFirst word candidate with
    | none => false
    | some tail => inOrder rest tail

/-- So "fo ba" finds "foo-bar". -/
theorem regex_plus_matches_in_order :
    inOrder ["fo".toList, "ba".toList] "foo-bar".toList = true := by
  decide

/-- But not "bar-foo": the old setting did not match words in any order, as
the comment in `tuned-ivy` had claimed. -/
theorem regex_plus_rejects_out_of_order :
    inOrder ["fo".toList, "ba".toList] "bar-foo".toList = false := by
  decide

end Tuned.IvyOrderless
