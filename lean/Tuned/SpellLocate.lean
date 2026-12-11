/-
# `tuned-spell--locate-words`: finding each reported word in the buffer

```elisp
(dolist (word words)
  (let ((from (point))
        (re (concat "\\_<" (regexp-quote word) "\\_>")))
    (if (re-search-forward re end t)
        (push ... (match-beginning 0) ...)
      (goto-char from)
      (when (search-forward word end t)
        (push ... (match-beginning 0) ...)))))
```

The checker prints the misspelled words in the order it read them.  The
loop looks for each one after the previous match, first as a whole symbol and,
when that fails, as plain text.  The plain search was meant for words made only
of punctuation, which have no symbol boundaries, but it runs for every word
that the first search does not find.  In a Lisp buffer `-` is part of a
symbol, so the first search misses `foo` in `foo-bar`, and the plain search
then finds `foo` inside an earlier, unrelated word such as `snafoo`: the entry
points at the wrong place.

The model searches a list of characters.  `boundedAt` is the symbol search
(`isSym` characters, the Lisp-mode syntax), `wordAt` a search by word
boundaries (`\\<foo\\>`, where `-` ends a word), and `anyAt` the plain one.
`locateOld` is the Lisp as it was, `locateFixed` the Lisp now, which tries the
word boundary before the plain search.
-/

namespace Tuned.SpellLocate

abbrev Str := List Char

/-- `w` is the text at index `i`. -/
def occursAt (text w : Str) (i : Nat) : Bool :=
  (text.drop i).take w.length == w

/-- A symbol constituent in a Lisp buffer: letters, digits, `_` and `-`. -/
def isSym (c : Char) : Bool := c.isAlphanum || c = '_' || c = '-'

/-- A word constituent: letters and digits. -/
def isWordChar (c : Char) : Bool := c.isAlphanum

/-- `w` at `i`, with no constituent of `cons` before or after it. -/
def boundedAt (cons : Char → Bool) (text w : Str) (i : Nat) : Bool :=
  occursAt text w i
    && (i == 0 || !cons (text.getD (i - 1) ' '))
    && !cons (text.getD (i + w.length) ' ')

/-- First index from `i` on, within `n` steps, where `ok` holds. -/
def findFrom (ok : Nat → Bool) : Nat → Nat → Option Nat
  | 0, _ => none
  | n + 1, i => if ok i then some i else findFrom ok n (i + 1)

/-- The search of the Lisp: from `from` to `stop`, the match ending by `stop`. -/
def search (pred : Nat → Bool) (w : Str) (start stop : Nat) : Option Nat :=
  findFrom (fun i => pred i && decide (i + w.length ≤ stop)) (stop - start) start

/-- As the Lisp was: whole symbol, then plain text. -/
def locateOld (text w : Str) (start stop : Nat) : Option Nat :=
  (search (boundedAt isSym text w) w start stop).orElse
    fun _ => search (occursAt text w) w start stop

/-- As the Lisp is now: whole symbol, then whole word, then plain text. -/
def locateFixed (text w : Str) (start stop : Nat) : Option Nat :=
  ((search (boundedAt isSym text w) w start stop).orElse
    fun _ => search (boundedAt isWordChar text w) w start stop).orElse
    fun _ => search (occursAt text w) w start stop

/-! ## What a search returns -/

theorem findFrom_sound (ok : Nat → Bool) :
    ∀ (n i p : Nat), findFrom ok n i = some p → i ≤ p ∧ p < i + n ∧ ok p = true := by
  intro n
  induction n with
  | zero => intro i p h; simp [findFrom] at h
  | succ n ih =>
      intro i p h
      simp only [findFrom] at h
      split at h
      · rename_i hok
        injection h with h
        subst h
        exact ⟨Nat.le_refl _, by omega, hok⟩
      · obtain ⟨h1, h2, h3⟩ := ih (i + 1) p h
        exact ⟨by omega, by omega, h3⟩

/-- A found position is in range and the word really is there. -/
theorem search_sound (pred : Nat → Bool) (w : Str) (start stop p : Nat)
    (h : search pred w start stop = some p) :
    start ≤ p ∧ p + w.length ≤ stop ∧ pred p = true := by
  unfold search at h
  obtain ⟨h1, h2, h3⟩ := findFrom_sound _ _ _ _ h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h3
  exact ⟨h1, h3.2, h3.1⟩

/-- The next search starts after the match, so positions strictly increase
for non-empty words. -/
theorem next_start_is_after (pred : Nat → Bool) (w : Str) (start stop p : Nat)
    (hw : w ≠ []) (h : search pred w start stop = some p) :
    start < p + w.length := by
  have := search_sound pred w start stop p h
  have hl : 0 < w.length := List.length_pos_iff.mpr hw
  omega

/-! ## The wrong place -/

/-- `snafoo foo-bar`, looking for `foo`: the old rule finds it at index 3,
inside `snafoo`... -/
theorem old_rule_picks_a_substring_of_another_word :
    locateOld "snafoo foo-bar".toList "foo".toList 0 14 = some 3 := by
  decide

/-- ...the word the checker meant is at index 7, and the new rule finds it. -/
theorem fixed_rule_finds_the_word :
    locateFixed "snafoo foo-bar".toList "foo".toList 0 14 = some 7 := by
  decide

/-- A word of punctuation only still has the plain search. -/
theorem fixed_rule_keeps_the_plain_search :
    locateFixed "a -- b".toList "--".toList 0 6 = some 2 := by
  decide

/-- Whatever the first search found, the new rule finds too: nothing that was
located before is located elsewhere now. -/
theorem fixed_keeps_symbol_matches (text w : Str) (start stop p : Nat)
    (h : search (boundedAt isSym text w) w start stop = some p) :
    locateFixed text w start stop = some p := by
  simp [locateFixed, h]

/-- The same for the old rule: a symbol match is never overridden. -/
theorem old_keeps_symbol_matches (text w : Str) (start stop p : Nat)
    (h : search (boundedAt isSym text w) w start stop = some p) :
    locateOld text w start stop = some p := by
  simp [locateOld, h]

end Tuned.SpellLocate
