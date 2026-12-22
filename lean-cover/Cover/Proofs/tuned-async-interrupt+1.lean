import Cover.Generated.«tuned-async-interrupt+1»

/-! What `tuned-async-interrupt/1` relies on, and what it promises. -/

-- To use the definition of a function of lisp/ that has state:
-- model: NAME

set_option linter.unusedVariables false

namespace Cover.Lisp

/-- What a caller has to ensure. -/
def «tuned-async-interrupt/1».pre («captured0» : Val) : Prop :=
  True

/-- What the function returns, and the state it leaves. -/
def «tuned-async-interrupt/1».post («captured0» : Val) (before : World) (result : Val) (after : World) : Prop :=
  True

theorem «tuned-async-interrupt/1».covered :
    «tuned-async-interrupt/1».Covered «tuned-async-interrupt/1».pre «tuned-async-interrupt/1».post := by
  intro E «captured0» w ok loaded given
  simp only [«tuned-async-interrupt/1».Loaded] at loaded
  simp only [«tuned-async-interrupt/1».bb_2,
    «tuned-async-interrupt/1».bb_1,
    «tuned-async-interrupt/1».bb_0,
    «tuned-async-interrupt/1»]
  cover_state
  all_goals try (simp only [«tuned-async-interrupt/1».post]; done)

theorem «tuned-async-interrupt/1».example : «tuned-async-interrupt/1».Example «tuned-async-interrupt/1».pre :=
  ⟨.nil, trivial⟩

/-- Nothing is asked of a caller. -/
theorem «tuned-async-interrupt/1».total : «tuned-async-interrupt/1».Total «tuned-async-interrupt/1».pre :=
  fun _ => trivial

end Cover.Lisp
