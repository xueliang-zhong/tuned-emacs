/-
# The note on an Emacs Lisp symbol under the cursor

The Lisp is `tuned-elisp-doc--kind` and `tuned-elisp-doc--cut` in
`../../lisp/tuned-elisp-doc.el`.

When the cursor rests on a symbol of an Emacs Lisp buffer, a popup says
what it is and shows the first line of its documentation.  A symbol can be
a function, a variable and a face at once, and a local variable often has
the name of a function (`list`, `buffer`, `string`).  So what the popup is
about depends on where the symbol stands.

When the popup comes and goes is the Lean popup's machine, modelled in
`Tuned.LeanDocHover`; it is shared, not repeated.

## Goals

* E1 The popup is only about something that has documentation.
* E2 Where a symbol is an ordinary word of an expression, it is never
  taken for a function: a parameter named `list` shows nothing.
* E3 At the head of a call, after `#'` or in a definition, the function
  comes before a variable of the same name.
* E4 Something is shown whenever the symbol has documentation of a kind its
  place allows.
* E5 The text is one line, at most `limit` characters and an ellipsis; a
  line that fits is shown as written.
-/

namespace Tuned.ElispDoc

/-- What a symbol can be documented as. -/
inductive Kind | function | variable | face
  deriving DecidableEq, Repr

/-- Where the symbol stands. -/
inductive Place
  /-- After `#'`, or the name in a `defun` and the like. -/
  | function
  /-- After `(`: the head of a call, or of a binding. -/
  | call
  /-- After `'` or a backquote, or inside a string or comment. -/
  | quoted
  /-- Anywhere else. -/
  | plain
  deriving DecidableEq

/-- The kinds a place allows, the likeliest first. -/
def order : Place → List Kind
  | .function => [.function]
  | .call => [.function, .variable]
  | .quoted => [.function, .variable, .face]
  | .plain => [.variable, .face]

/-- What the popup is about, `have` the documented kinds of the symbol. -/
def choose (p : Place) (have_ : List Kind) : Option Kind :=
  (order p).find? (have_.contains ·)

/-- **E1**, and the kind fits the place. -/
theorem choose_sound (p : Place) (h : List Kind) (k : Kind)
    (e : choose p h = some k) : k ∈ h ∧ k ∈ order p := by
  unfold choose at e
  refine ⟨?_, List.mem_of_find?_eq_some e⟩
  have := List.find?_some e
  simpa using this

/-- **E2**: an ordinary word is never shown as a function. -/
theorem plain_never_function (h : List Kind) :
    choose .plain h ≠ some .function := by
  intro e
  have := (choose_sound _ _ _ e).2
  simp [order] at this

/-- **E3**: where a function is meant, a documented one wins. -/
theorem function_first (p : Place) (h : List Kind) (hp : p ≠ .plain)
    (hf : Kind.function ∈ h) : choose p h = some .function := by
  cases p <;> simp_all [choose, order]

/-- **E4**: nothing is shown only when nothing allowed is documented. -/
theorem choose_none_iff (p : Place) (h : List Kind) :
    choose p h = none ↔ ∀ k ∈ order p, k ∉ h := by
  simp [choose, List.find?_eq_none]

example : choose .plain [.function] = none := by decide
example : choose .call [.function, .variable] = some .function := by decide
example : choose .plain [.function, .variable] = some .variable := by decide

/-! ## E5: the line -/

/-- The first line of `cs`. -/
def firstLine (cs : List Char) : List Char := cs.takeWhile (· != '\n')

/-- At most `limit` characters of the first line of `cs`. -/
def cut (limit : Nat) (cs : List Char) : List Char :=
  let line := firstLine cs
  if line.length ≤ limit then line else line.take limit ++ ['…']

theorem firstLine_one_line (cs : List Char) : '\n' ∉ firstLine cs := by
  induction cs with
  | nil => simp [firstLine]
  | cons c rest ih =>
      unfold firstLine at ih ⊢
      rw [List.takeWhile_cons]
      split
      · rename_i h
        simp only [bne_iff_ne] at h
        simp only [List.mem_cons, not_or]
        exact ⟨fun e => h e.symm, ih⟩
      · simp

/-- **E5**: one line. -/
theorem cut_one_line (limit : Nat) (cs : List Char) : '\n' ∉ cut limit cs := by
  unfold cut
  dsimp only
  split
  · exact firstLine_one_line cs
  · simp only [List.mem_append, not_or]
    exact ⟨fun h => firstLine_one_line cs (List.mem_of_mem_take h), by decide⟩

/-- **E5**: short. -/
theorem cut_short (limit : Nat) (cs : List Char) :
    (cut limit cs).length ≤ limit + 1 := by
  unfold cut
  dsimp only
  split
  · omega
  · simp; omega

/-- **E5**: a line that fits is shown as written. -/
theorem cut_fits (limit : Nat) (cs : List Char)
    (h : (firstLine cs).length ≤ limit) : cut limit cs = firstLine cs := by
  simp [cut, h]

/-- **E5**: one that does not fit keeps its start and says it was cut. -/
theorem cut_long (limit : Nat) (cs : List Char)
    (h : limit < (firstLine cs).length) :
    cut limit cs = (firstLine cs).take limit ++ ['…'] := by
  have : ¬ (firstLine cs).length ≤ limit := by omega
  simp [cut, this]

example : cut 80 "Return X.\nMore.".toList = "Return X.".toList := by decide
example : cut 3 "abcdef".toList = "abc…".toList := by decide

end Tuned.ElispDoc
