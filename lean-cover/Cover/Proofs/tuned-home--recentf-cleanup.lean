import Cover.Generated.«tuned-home--recentf-cleanup»

/-! What `tuned-home--recentf-cleanup` relies on, and what it promises. -/

-- To use the definition of a function of lisp/ that has state:
-- model: NAME

set_option linter.unusedVariables false

namespace Cover.Lisp

/-- What a caller has to ensure. -/
def «tuned-home--recentf-cleanup».pre : Prop :=
  True

/-- What the function returns, and the state it leaves. -/
def «tuned-home--recentf-cleanup».post (before : World) (result : Val) (after : World) : Prop :=
  True

theorem «tuned-home--recentf-cleanup».covered :
    «tuned-home--recentf-cleanup».Covered «tuned-home--recentf-cleanup».pre «tuned-home--recentf-cleanup».post := by
  intro E w ok loaded given
  simp only [«tuned-home--recentf-cleanup».Loaded] at loaded
  obtain ⟨l1, _⟩ := loaded
  simp only [«tuned-home--recentf-cleanup».bb_0,
    «tuned-home--recentf-cleanup»]
  cover_state
  all_goals try (simp only [«tuned-home--recentf-cleanup».post]; done)

theorem «tuned-home--recentf-cleanup».example : «tuned-home--recentf-cleanup».Example «tuned-home--recentf-cleanup».pre :=
  trivial

/-- Nothing is asked of a caller. -/
theorem «tuned-home--recentf-cleanup».total : «tuned-home--recentf-cleanup».Total «tuned-home--recentf-cleanup».pre :=
  trivial

end Cover.Lisp
