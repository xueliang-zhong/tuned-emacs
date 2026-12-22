import Cover.Generated.«tuned-elisp-doc--enable»

/-! What `tuned-elisp-doc--enable` relies on, and what it promises. -/

-- To use the definition of a function of lisp/ that has state:
-- model: NAME

set_option linter.unusedVariables false

namespace Cover.Lisp

/-- What a caller has to ensure. -/
def «tuned-elisp-doc--enable».pre («buffer» : Val) : Prop :=
  True

/-- What the function returns, and the state it leaves. -/
def «tuned-elisp-doc--enable».post («buffer» : Val) (before : World) (result : Val) (after : World) : Prop :=
  True

theorem «tuned-elisp-doc--enable».covered :
    «tuned-elisp-doc--enable».Covered «tuned-elisp-doc--enable».pre «tuned-elisp-doc--enable».post := by
  intro E «buffer» w ok loaded given
  simp only [«tuned-elisp-doc--enable».Loaded] at loaded
  simp only [«tuned-elisp-doc--enable».bb_2,
    «tuned-elisp-doc--enable».bb_4,
    «tuned-elisp-doc--enable».bb_3,
    «tuned-elisp-doc--enable».bb_1,
    «tuned-elisp-doc--enable».bb_0,
    «tuned-elisp-doc--enable»]
  cover_state
  all_goals try (simp only [«tuned-elisp-doc--enable».post]; done)

theorem «tuned-elisp-doc--enable».example : «tuned-elisp-doc--enable».Example «tuned-elisp-doc--enable».pre :=
  ⟨.nil, trivial⟩

/-- Nothing is asked of a caller. -/
theorem «tuned-elisp-doc--enable».total : «tuned-elisp-doc--enable».Total «tuned-elisp-doc--enable».pre :=
  fun _ => trivial

end Cover.Lisp
