import Cover.Generated.«tuned-lean-lens-auto-read»

/-! What `tuned-lean-lens-auto-read` relies on, and what it promises. -/

-- To use the definition of a function of lisp/ that has state:
-- model: NAME

set_option linter.unusedVariables false

namespace Cover.Lisp

/-- What a caller has to ensure. -/
def «tuned-lean-lens-auto-read».pre («buffer» : Val) : Prop :=
  True

/-- What the function returns, and the state it leaves. -/
def «tuned-lean-lens-auto-read».post («buffer» : Val) (before : World) (result : Val) (after : World) : Prop :=
  True

theorem «tuned-lean-lens-auto-read».covered :
    «tuned-lean-lens-auto-read».Covered «tuned-lean-lens-auto-read».pre «tuned-lean-lens-auto-read».post := by
  intro E «buffer» w ok loaded given
  simp only [«tuned-lean-lens-auto-read».Loaded] at loaded
  obtain ⟨l1, l2, l3, _⟩ := loaded
  simp only [«tuned-lean-lens-auto-read».bb_2,
    «tuned-lean-lens-auto-read».bb_4,
    «tuned-lean-lens-auto-read».bb_10,
    «tuned-lean-lens-auto-read».bb_11,
    «tuned-lean-lens-auto-read».bb_9,
    «tuned-lean-lens-auto-read».bb_9_pop,
    «tuned-lean-lens-auto-read».bb_8,
    «tuned-lean-lens-auto-read».bb_7,
    «tuned-lean-lens-auto-read».bb_6,
    «tuned-lean-lens-auto-read».bb_5,
    «tuned-lean-lens-auto-read».bb_3,
    «tuned-lean-lens-auto-read».bb_1,
    «tuned-lean-lens-auto-read».bb_0,
    «tuned-lean-lens-auto-read»]
  cover_state
  all_goals try (simp only [«tuned-lean-lens-auto-read».post]; done)

theorem «tuned-lean-lens-auto-read».example : «tuned-lean-lens-auto-read».Example «tuned-lean-lens-auto-read».pre :=
  ⟨.nil, trivial⟩

/-- Nothing is asked of a caller. -/
theorem «tuned-lean-lens-auto-read».total : «tuned-lean-lens-auto-read».Total «tuned-lean-lens-auto-read».pre :=
  fun _ => trivial

end Cover.Lisp
