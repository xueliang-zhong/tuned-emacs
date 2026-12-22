import Cover.Generated.«tuned-perf--auto-stop»

/-! What `tuned-perf--auto-stop` relies on, and what it promises. -/

-- To use the definition of a function of lisp/ that has state:
-- model: NAME

set_option linter.unusedVariables false

namespace Cover.Lisp

/-- What a caller has to ensure. -/
def «tuned-perf--auto-stop».pre : Prop :=
  True

/-- What the function returns, and the state it leaves. -/
def «tuned-perf--auto-stop».post (before : World) (result : Val) (after : World) : Prop :=
  True

theorem «tuned-perf--auto-stop».covered :
    «tuned-perf--auto-stop».Covered «tuned-perf--auto-stop».pre «tuned-perf--auto-stop».post := by
  intro E w ok loaded given
  simp only [«tuned-perf--auto-stop».Loaded] at loaded
  obtain ⟨l1, l2, _⟩ := loaded
  simp only [«tuned-perf--auto-stop».bb_2,
    «tuned-perf--auto-stop».bb_4,
    «tuned-perf--auto-stop».bb_3,
    «tuned-perf--auto-stop».bb_1,
    «tuned-perf--auto-stop».bb_0,
    «tuned-perf--auto-stop»]
  cover_state
  all_goals try (simp only [«tuned-perf--auto-stop».post]; done)

theorem «tuned-perf--auto-stop».example : «tuned-perf--auto-stop».Example «tuned-perf--auto-stop».pre :=
  trivial

/-- Nothing is asked of a caller. -/
theorem «tuned-perf--auto-stop».total : «tuned-perf--auto-stop».Total «tuned-perf--auto-stop».pre :=
  trivial

end Cover.Lisp
