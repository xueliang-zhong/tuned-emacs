import Cover.Generated.«tuned-git-status--auto-refresh»

/-! What `tuned-git-status--auto-refresh` relies on, and what it promises. -/

-- To use the definition of a function of lisp/ that has state:
-- model: NAME

set_option linter.unusedVariables false

namespace Cover.Lisp

/-- What a caller has to ensure. -/
def «tuned-git-status--auto-refresh».pre («buffer» : Val) : Prop :=
  True

/-- What the function returns, and the state it leaves. -/
def «tuned-git-status--auto-refresh».post («buffer» : Val) (before : World) (result : Val) (after : World) : Prop :=
  True

theorem «tuned-git-status--auto-refresh».covered :
    «tuned-git-status--auto-refresh».Covered «tuned-git-status--auto-refresh».pre «tuned-git-status--auto-refresh».post := by
  intro E «buffer» w ok loaded given
  simp only [«tuned-git-status--auto-refresh».Loaded] at loaded
  obtain ⟨l1, _⟩ := loaded
  simp only [«tuned-git-status--auto-refresh».bb_2,
    «tuned-git-status--auto-refresh».bb_4,
    «tuned-git-status--auto-refresh».bb_5,
    «tuned-git-status--auto-refresh».bb_3,
    «tuned-git-status--auto-refresh».bb_1,
    «tuned-git-status--auto-refresh».bb_0,
    «tuned-git-status--auto-refresh»]
  cover_state
  all_goals try (simp only [«tuned-git-status--auto-refresh».post]; done)

theorem «tuned-git-status--auto-refresh».example : «tuned-git-status--auto-refresh».Example «tuned-git-status--auto-refresh».pre :=
  ⟨.nil, trivial⟩

/-- Nothing is asked of a caller. -/
theorem «tuned-git-status--auto-refresh».total : «tuned-git-status--auto-refresh».Total «tuned-git-status--auto-refresh».pre :=
  fun _ => trivial

end Cover.Lisp
