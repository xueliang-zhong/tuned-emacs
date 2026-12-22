import Cover.Generated.«tuned-git-core--label»

/-! What `tuned-git-core--label` relies on, and what it promises. -/

namespace Cover.Lisp

/-- What a caller has to ensure: nothing. -/
def «tuned-git-core--label».pre (_ : Val) : Prop := True

/-- What the function returns: a text, never nil. -/
def «tuned-git-core--label».post (_ : Val) (result : Val) : Prop :=
  ∃ s : String, result = .str s

theorem «tuned-git-core--label».covered :
    «tuned-git-core--label».Covered «tuned-git-core--label».pre
      «tuned-git-core--label».post := by
  intro char _
  simp [elisp, «tuned-git-core--label».post]

/-- The contract is not empty. -/
theorem «tuned-git-core--label».example :
    ∃ char, «tuned-git-core--label».pre char := ⟨.nil, trivial⟩

/-- Nothing is asked of a caller. -/
theorem «tuned-git-core--label».total :
    ∀ char, «tuned-git-core--label».pre char := fun _ => trivial

end Cover.Lisp
