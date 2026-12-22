import Cover.Generated.«tuned-dired--idle-preview»

/-! What `tuned-dired--idle-preview` relies on, and what it promises. -/

-- To use the definition of a function of lisp/ that has state:
-- model: NAME

set_option linter.unusedVariables false

namespace Cover.Lisp

/-- What a caller has to ensure. -/
def «tuned-dired--idle-preview».pre («buffer» : Val) : Prop :=
  True

/-- What the function returns, and the state it leaves. -/
def «tuned-dired--idle-preview».post («buffer» : Val) (before : World) (result : Val) (after : World) : Prop :=
  True

theorem «tuned-dired--idle-preview».covered :
    «tuned-dired--idle-preview».Covered «tuned-dired--idle-preview».pre «tuned-dired--idle-preview».post := by
  intro E «buffer» w ok loaded given
  simp only [«tuned-dired--idle-preview».Loaded] at loaded
  simp only [«tuned-dired--idle-preview».bb_2,
    «tuned-dired--idle-preview».bb_4,
    «tuned-dired--idle-preview».bb_7,
    «tuned-dired--idle-preview».bb_6,
    «tuned-dired--idle-preview».bb_5,
    «tuned-dired--idle-preview».bb_3,
    «tuned-dired--idle-preview».bb_1,
    «tuned-dired--idle-preview».bb_0,
    «tuned-dired--idle-preview»]
  cover_state
  all_goals try (simp only [«tuned-dired--idle-preview».post]; done)

theorem «tuned-dired--idle-preview».example : «tuned-dired--idle-preview».Example «tuned-dired--idle-preview».pre :=
  ⟨.nil, trivial⟩

/-- Nothing is asked of a caller. -/
theorem «tuned-dired--idle-preview».total : «tuned-dired--idle-preview».Total «tuned-dired--idle-preview».pre :=
  fun _ => trivial

end Cover.Lisp
