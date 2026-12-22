import Cover.Generated.«tuned-spinner-start+2»

/-! What `tuned-spinner-start/2` relies on, and what it promises. -/

-- To use the definition of a function of lisp/ that has state:
-- model: NAME

set_option linter.unusedVariables false

namespace Cover.Lisp

/-- What a caller has to ensure. -/
def «tuned-spinner-start/2».pre («captured0» «captured1» «captured2» : Val) : Prop :=
  True

/-- What the function returns, and the state it leaves. -/
def «tuned-spinner-start/2».post («captured0» «captured1» «captured2» : Val) (before : World) (result : Val) (after : World) : Prop :=
  True

theorem «tuned-spinner-start/2».covered :
    «tuned-spinner-start/2».Covered «tuned-spinner-start/2».pre «tuned-spinner-start/2».post := by
  intro E «captured0» «captured1» «captured2» w ok loaded given
  simp only [«tuned-spinner-start/2».Loaded] at loaded
  simp only [«tuned-spinner-start/2».bb_2,
    «tuned-spinner-start/2».bb_1,
    «tuned-spinner-start/2».bb_0,
    «tuned-spinner-start/2»]
  cover_state
  all_goals try (simp only [«tuned-spinner-start/2».post]; done)

theorem «tuned-spinner-start/2».example : «tuned-spinner-start/2».Example «tuned-spinner-start/2».pre :=
  ⟨.nil, .nil, .nil, trivial⟩

/-- Nothing is asked of a caller. -/
theorem «tuned-spinner-start/2».total : «tuned-spinner-start/2».Total «tuned-spinner-start/2».pre :=
  fun _ _ _ => trivial

end Cover.Lisp
