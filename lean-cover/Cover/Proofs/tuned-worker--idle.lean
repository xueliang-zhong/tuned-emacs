import Cover.Generated.«tuned-worker--idle»

/-! What `tuned-worker--idle` relies on, and what it promises. -/

-- To use the definition of a function of lisp/ that has state:
-- model: NAME

set_option linter.unusedVariables false

namespace Cover.Lisp

/-- What a caller has to ensure. -/
def «tuned-worker--idle».pre : Prop :=
  True

/-- What the function returns, and the state it leaves. -/
def «tuned-worker--idle».post (before : World) (result : Val) (after : World) : Prop :=
  True

theorem «tuned-worker--idle».covered :
    «tuned-worker--idle».Covered «tuned-worker--idle».pre «tuned-worker--idle».post := by
  intro E w ok loaded given
  simp only [«tuned-worker--idle».Loaded] at loaded
  obtain ⟨l1, l2, _⟩ := loaded
  simp only [«tuned-worker--idle».bb_2,
    «tuned-worker--idle».bb_7,
    «tuned-worker--idle».bb_6,
    «tuned-worker--idle».bb_9,
    «tuned-worker--idle».bb_8,
    «tuned-worker--idle».bb_5,
    «tuned-worker--idle».bb_4,
    «tuned-worker--idle».bb_3,
    «tuned-worker--idle».bb_1,
    «tuned-worker--idle».bb_0,
    «tuned-worker--idle»]
  cover_state
  all_goals try (simp only [«tuned-worker--idle».post]; done)

theorem «tuned-worker--idle».example : «tuned-worker--idle».Example «tuned-worker--idle».pre :=
  trivial

/-- Nothing is asked of a caller. -/
theorem «tuned-worker--idle».total : «tuned-worker--idle».Total «tuned-worker--idle».pre :=
  trivial

end Cover.Lisp
