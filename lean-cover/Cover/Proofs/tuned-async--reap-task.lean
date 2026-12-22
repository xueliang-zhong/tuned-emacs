import Cover.Generated.«tuned-async--reap-task»
import Cover.Proofs.«tuned-async--drain»

/-! The reaper finishes a task whose sentinel was lost.  It uses no buffer that may
be dead, and ends if each `accept-process-output` does: see the proof of
`tuned-async--drain`. -/

-- model: tuned-async--drain

set_option linter.unusedVariables false

namespace Cover.Lisp

/-- What a caller has to ensure. -/
def «tuned-async--reap-task».pre («proc» : Val) : Prop :=
  True

/-- What the function returns, and the state it leaves. -/
def «tuned-async--reap-task».post («proc» : Val) (before : World) (result : Val) (after : World) : Prop :=
  True

theorem «tuned-async--reap-task».covered :
    «tuned-async--reap-task».Covered «tuned-async--reap-task».pre «tuned-async--reap-task».post := by
  intro E «proc» w ok loaded given
  simp only [«tuned-async--reap-task».Loaded, «tuned-async--drain».Loaded] at loaded
  obtain ⟨l1, ⟨l2, _⟩, _⟩ := loaded
  simp only [«tuned-async--reap-task».bb_5,
    «tuned-async--reap-task».bb_4,
    «tuned-async--reap-task».bb_2,
    «tuned-async--reap-task».bb_3,
    «tuned-async--reap-task».bb_9,
    «tuned-async--reap-task».bb_8,
    «tuned-async--reap-task».bb_7,
    «tuned-async--reap-task».bb_6,
    «tuned-async--reap-task».bb_1,
    «tuned-async--reap-task».bb_10,
    «tuned-async--reap-task».bb_0,
    «tuned-async--reap-task»]
  repeat' first
    | (with_reducible refine «tuned-async--drain».step ?_ ?_ ?_ ?_;
       (next => cover_ok); (next => cover_loaded))
    | cover_step
  all_goals exact trivial

theorem «tuned-async--reap-task».example : «tuned-async--reap-task».Example «tuned-async--reap-task».pre :=
  ⟨.nil, trivial⟩

/-- Nothing is asked of a caller. -/
theorem «tuned-async--reap-task».total : «tuned-async--reap-task».Total «tuned-async--reap-task».pre := fun _ => trivial

end Cover.Lisp
