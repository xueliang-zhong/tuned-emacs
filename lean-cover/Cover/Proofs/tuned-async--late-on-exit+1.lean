import Cover.Generated.«tuned-async--late-on-exit+1»

/-! What `tuned-async--late-on-exit/1` relies on, and what it promises. -/

-- To use the definition of a function of lisp/ that has state:
-- model: NAME

set_option linter.unusedVariables false

namespace Cover.Lisp

/-- What a caller has to ensure. -/
def «tuned-async--late-on-exit/1».pre («captured0» «captured1» : Val) : Prop :=
  True

/-- What the function returns, and the state it leaves. -/
def «tuned-async--late-on-exit/1».post («captured0» «captured1» : Val) (before : World) (result : Val) (after : World) : Prop :=
  True

theorem «tuned-async--late-on-exit/1».covered :
    «tuned-async--late-on-exit/1».Covered «tuned-async--late-on-exit/1».pre «tuned-async--late-on-exit/1».post := by
  intro E «captured0» «captured1» w ok loaded given
  simp only [«tuned-async--late-on-exit/1».Loaded] at loaded
  simp only [«tuned-async--late-on-exit/1».bb_2,
    «tuned-async--late-on-exit/1».bb_5,
    «tuned-async--late-on-exit/1».bb_4,
    «tuned-async--late-on-exit/1».bb_3,
    «tuned-async--late-on-exit/1».bb_1,
    «tuned-async--late-on-exit/1».bb_0,
    «tuned-async--late-on-exit/1»]
  cover_state
  all_goals try (simp only [«tuned-async--late-on-exit/1».post]; done)

theorem «tuned-async--late-on-exit/1».example : «tuned-async--late-on-exit/1».Example «tuned-async--late-on-exit/1».pre :=
  ⟨.nil, .nil, trivial⟩

/-- Nothing is asked of a caller. -/
theorem «tuned-async--late-on-exit/1».total : «tuned-async--late-on-exit/1».Total «tuned-async--late-on-exit/1».pre :=
  fun _ _ => trivial

end Cover.Lisp
