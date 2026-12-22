import Cover.Generated.«tuned-spinner--slot-hide»

/-! What `tuned-spinner--slot-hide` relies on, and what it promises. -/

-- To use the definition of a function of lisp/ that has state:
-- model: NAME

set_option linter.unusedVariables false

namespace Cover.Lisp

/-- What a caller has to ensure. -/
def «tuned-spinner--slot-hide».pre («buffer» : Val) : Prop :=
  True

/-- What the function returns, and the state it leaves. -/
def «tuned-spinner--slot-hide».post («buffer» : Val) (before : World) (result : Val) (after : World) : Prop :=
  True

theorem «tuned-spinner--slot-hide».covered :
    «tuned-spinner--slot-hide».Covered «tuned-spinner--slot-hide».pre «tuned-spinner--slot-hide».post := by
  intro E «buffer» w ok loaded given
  simp only [«tuned-spinner--slot-hide».Loaded] at loaded
  obtain ⟨l1, _⟩ := loaded
  simp only [«tuned-spinner--slot-hide».bb_2,
    «tuned-spinner--slot-hide».bb_4,
    «tuned-spinner--slot-hide».bb_11,
    «tuned-spinner--slot-hide».bb_10,
    «tuned-spinner--slot-hide».bb_9,
    «tuned-spinner--slot-hide».bb_8,
    «tuned-spinner--slot-hide».bb_7,
    «tuned-spinner--slot-hide».bb_3,
    «tuned-spinner--slot-hide».bb_1,
    «tuned-spinner--slot-hide».bb_0,
    «tuned-spinner--slot-hide»]
  cover_state
  -- The loop, over a list of two that is written in the code.
  iterate 3
    all_goals try rw [«tuned-spinner--slot-hide».bb_5]
    all_goals try
      simp only [«tuned-spinner--slot-hide».bb_6, «tuned-spinner--slot-hide».bb_12,
        «tuned-spinner--slot-hide».bb_13, «tuned-spinner--slot-hide».bb_7,
        «tuned-spinner--slot-hide».bb_8, «tuned-spinner--slot-hide».bb_9,
        «tuned-spinner--slot-hide».bb_10, «tuned-spinner--slot-hide».bb_11,
        «tuned-spinner--slot-hide».bb_4, «tuned-spinner--slot-hide».bb_2]
    all_goals cover_state
  all_goals exact trivial

theorem «tuned-spinner--slot-hide».example : «tuned-spinner--slot-hide».Example «tuned-spinner--slot-hide».pre :=
  ⟨.nil, trivial⟩

/-- Nothing is asked of a caller. -/
theorem «tuned-spinner--slot-hide».total : «tuned-spinner--slot-hide».Total «tuned-spinner--slot-hide».pre := fun _ => trivial

end Cover.Lisp
