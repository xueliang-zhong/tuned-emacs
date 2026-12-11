/-
# `tuned-lookup--clean`: the punctuation at the end of a topic

```elisp
(defun tuned-lookup--clean (text)
  (string-trim
   (replace-regexp-in-string "\\`[^[:alnum:]_]+" ""
     (replace-regexp-in-string "[^[:alnum:]_]+\\'" "" text))))
```

The topic characters include `+` (`tuned-lookup--topic-chars`), because man
pages are called `g++`, `c++filt` and `gtk+`.  The trailing-punctuation
regexp removed every character that is not a letter, digit or `_`, so the
`+` of `g++` went with the sentence punctuation: `g++` became `g`.

The model works on the characters of the text.  `trimOld` is the regexp as it
was.  `trimNew` is `tuned-lookup--trim-tail`: from the end, a character is
dropped when it is not a word character, except that a run of `+` stays when a
word character comes right before the run.
-/

namespace Tuned.LookupClean

abbrev Str := List Char

/-- `[[:alnum:]_]`. -/
def isWord (c : Char) : Bool := c.isAlphanum || c = '_'

/-- `(replace-regexp-in-string "[^[:alnum:]_]+\\'" "" text)`. -/
def trimOld (l : Str) : Str := (l.reverse.dropWhile (fun c => !isWord c)).reverse

/-- The loop of `tuned-lookup--trim-tail`, on the reversed text. -/
def go : Str → Str
  | [] => []
  | c :: rest =>
      if c = '+' then
        match rest.dropWhile (· = '+') with
        | d :: _ => if isWord d then c :: rest else go rest
        | [] => []
      else if isWord c then c :: rest
      else go rest

/-- `tuned-lookup--trim-tail`. -/
def trimNew (l : Str) : Str := (go l.reverse).reverse

/-! ## The old rule lost the plus -/

theorem old_cuts_gplusplus : trimOld "g++".toList = "g".toList := by decide

theorem old_cuts_gtkplus : trimOld "gtk+".toList = "gtk".toList := by decide

/-! ## The new rule keeps it, and only it -/

theorem new_keeps_gplusplus : trimNew "g++".toList = "g++".toList := by decide

theorem new_keeps_gtkplus_before_a_dot : trimNew "gtk+.".toList = "gtk+".toList := by decide

theorem new_keeps_plus_before_a_comma : trimNew "g++,".toList = "g++".toList := by decide

theorem new_keeps_cplusplusfilt : trimNew "c++filt".toList = "c++filt".toList := by decide

/-- A plus after a space is not part of a name. -/
theorem new_drops_a_stray_plus : trimNew "x +".toList = "x".toList := by decide

theorem new_drops_only_pluses : trimNew "+ ++".toList = [] := by decide

theorem new_drops_sentence_punctuation : trimNew "foo,".toList = "foo".toList := by decide

/-! ## The new rule changes nothing else -/

/-- Without a `+` anywhere, the new rule is the old one: nothing but the
plus changed. -/
theorem go_agrees_without_plus (r : Str) (h : '+' ∉ r) :
    go r = r.dropWhile (fun c => !isWord c) := by
  induction r with
  | nil => simp [go]
  | cons c rest ih =>
      have hc : c ≠ '+' := fun e => h (by simp [e])
      have hrest : '+' ∉ rest := fun e => h (List.mem_cons_of_mem _ e)
      simp only [go, hc, if_false, List.dropWhile_cons]
      by_cases hw : isWord c = true
      · simp [hw]
      · simp [hw, ih hrest]

theorem new_agrees_without_plus (l : Str) (h : '+' ∉ l) : trimNew l = trimOld l := by
  have hr : '+' ∉ l.reverse := by simpa using h
  simp [trimNew, trimOld, go_agrees_without_plus _ hr]

/-! ## What the result looks like -/

/-- A reversed result is empty, starts with a word character, or starts with a
run of pluses that follows a word character. -/
def Good (r : Str) : Prop :=
  r = [] ∨ (∃ c r', r = c :: r' ∧ isWord c = true) ∨
    (∃ r', r = '+' :: r' ∧ ∃ d t, r'.dropWhile (· = '+') = d :: t ∧ isWord d = true)

theorem go_good (r : Str) : Good (go r) := by
  induction r with
  | nil => left; simp [go]
  | cons c rest ih =>
      simp only [go]
      by_cases hp : c = '+'
      · simp only [hp, if_true]
        cases hd : rest.dropWhile (· = '+') with
        | nil => left; rfl
        | cons d t =>
            by_cases hw : isWord d = true
            · simp only [hw, if_true]
              right; right
              exact ⟨rest, rfl, d, t, hd, hw⟩
            · simp only [hw, if_false]
              exact ih
      · simp only [hp, if_false]
        by_cases hw : isWord c = true
        · simp only [hw, if_true]
          right; left
          exact ⟨c, rest, rfl, hw⟩
        · simp only [hw, if_false]
          exact ih

/-- The plus is not a word character, so the first case of `go` cannot take it
for a word. -/
theorem plus_is_not_a_word : isWord '+' = false := by decide

/-- A good reversed text is left as it is. -/
theorem go_of_good (r : Str) (h : Good r) : go r = r := by
  rcases h with h | ⟨c, r', rfl, hw⟩ | ⟨r', rfl, d, t, hd, hw⟩
  · subst h; simp [go]
  · have hne : c ≠ '+' := by
      intro e; subst e; rw [plus_is_not_a_word] at hw; exact Bool.false_ne_true hw
    simp [go, hne, hw]
  · simp [go, hd, hw]

/-- **Trimming twice is trimming once.** -/
theorem trimNew_idempotent (l : Str) : trimNew (trimNew l) = trimNew l := by
  have h := go_of_good _ (go_good l.reverse)
  simp [trimNew, h]

/-- The trimmed text is the input with a tail removed: nothing inside the
topic is touched. -/
theorem go_is_a_suffix (r : Str) : go r <:+ r := by
  induction r with
  | nil => simp [go]
  | cons c rest ih =>
      simp only [go]
      by_cases hp : c = '+'
      · simp only [hp, if_true]
        cases hd : rest.dropWhile (· = '+') with
        | nil => exact List.nil_suffix
        | cons d t =>
            by_cases hw : isWord d = true
            · simp only [hw, if_true]; exact List.suffix_refl _
            · simp only [hw, if_false]
              exact ih.trans (List.suffix_cons _ _)
      · simp only [hp, if_false]
        by_cases hw : isWord c = true
        · simp only [hw, if_true]; exact List.suffix_refl _
        · simp only [hw, if_false]
          exact ih.trans (List.suffix_cons _ _)

theorem trimNew_is_a_prefix (l : Str) : trimNew l <+: l := by
  have h := go_is_a_suffix l.reverse
  have h2 := h.reverse
  simpa [trimNew] using h2

end Tuned.LookupClean
