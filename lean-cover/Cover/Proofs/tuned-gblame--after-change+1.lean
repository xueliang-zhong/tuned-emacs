import Cover.Generated.«tuned-gblame--after-change+1»

/-! The timer that refreshes the blame of a buffer some time after an edit.
The buffer may have been killed since. -/

set_option linter.unusedVariables false

namespace Cover.Lisp

/-- What a caller has to ensure: nothing.  The captured value need not even be
a buffer. -/
def «tuned-gblame--after-change/1».pre (buffer : Val) : Prop := True

/-- If the buffer has been killed, nothing at all happens. -/
def «tuned-gblame--after-change/1».post (buffer : Val) (before : World)
    (result : Val) (after : World) : Prop :=
  ∀ b, buffer = .object .buffer b → b ∉ before.live → after = before

theorem «tuned-gblame--after-change/1».covered :
    «tuned-gblame--after-change/1».Covered «tuned-gblame--after-change/1».pre
      «tuned-gblame--after-change/1».post := by
  intro E buffer w ok loaded given
  simp only [«tuned-gblame--after-change/1», «tuned-gblame--after-change/1».bb_0,
    «tuned-gblame--after-change/1».bb_1, «tuned-gblame--after-change/1».bb_2]
  cover_state
  all_goals simp_all

theorem «tuned-gblame--after-change/1».example :
    «tuned-gblame--after-change/1».Example «tuned-gblame--after-change/1».pre :=
  ⟨.nil, trivial⟩

/-- Nothing is asked of a caller. -/
theorem «tuned-gblame--after-change/1».total :
    «tuned-gblame--after-change/1».Total «tuned-gblame--after-change/1».pre := fun _ => trivial

end Cover.Lisp
