import Cover.Generated.«tuned-tagbar--refresh-if-dirty»

/-! What `tuned-tagbar--refresh-if-dirty` relies on, and what it promises. -/

-- To use the definition of a function of lisp/ that has state:
-- model: NAME

set_option linter.unusedVariables false

namespace Cover.Lisp

/-- What a caller has to ensure. -/
def «tuned-tagbar--refresh-if-dirty».pre : Prop :=
  True

/-- What the function returns, and the state it leaves. -/
def «tuned-tagbar--refresh-if-dirty».post (before : World) (result : Val) (after : World) : Prop :=
  True

theorem «tuned-tagbar--refresh-if-dirty».covered :
    «tuned-tagbar--refresh-if-dirty».Covered «tuned-tagbar--refresh-if-dirty».pre «tuned-tagbar--refresh-if-dirty».post := by
  intro E w ok loaded given
  simp only [«tuned-tagbar--refresh-if-dirty».Loaded] at loaded
  obtain ⟨l1, l2, l3, _⟩ := loaded
  simp only [«tuned-tagbar--refresh-if-dirty».bb_2,
    «tuned-tagbar--refresh-if-dirty».bb_6,
    «tuned-tagbar--refresh-if-dirty».bb_5,
    «tuned-tagbar--refresh-if-dirty».bb_4,
    «tuned-tagbar--refresh-if-dirty».bb_3,
    «tuned-tagbar--refresh-if-dirty».bb_1,
    «tuned-tagbar--refresh-if-dirty».bb_0,
    «tuned-tagbar--refresh-if-dirty»]
  cover_state
  all_goals try (simp only [«tuned-tagbar--refresh-if-dirty».post]; done)

theorem «tuned-tagbar--refresh-if-dirty».example : «tuned-tagbar--refresh-if-dirty».Example «tuned-tagbar--refresh-if-dirty».pre :=
  trivial

/-- Nothing is asked of a caller. -/
theorem «tuned-tagbar--refresh-if-dirty».total : «tuned-tagbar--refresh-if-dirty».Total «tuned-tagbar--refresh-if-dirty».pre :=
  trivial

end Cover.Lisp
