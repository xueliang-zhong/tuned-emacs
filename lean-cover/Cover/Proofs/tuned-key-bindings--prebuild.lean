import Cover.Generated.«tuned-key-bindings--prebuild»

/-! What `tuned-key-bindings--prebuild` relies on, and what it promises. -/

-- To use the definition of a function of lisp/ that has state:
-- model: NAME

set_option linter.unusedVariables false

namespace Cover.Lisp

/-- What a caller has to ensure. -/
def «tuned-key-bindings--prebuild».pre : Prop :=
  True

/-- What the function returns, and the state it leaves. -/
def «tuned-key-bindings--prebuild».post (before : World) (result : Val) (after : World) : Prop :=
  True

theorem «tuned-key-bindings--prebuild».covered :
    «tuned-key-bindings--prebuild».Covered «tuned-key-bindings--prebuild».pre «tuned-key-bindings--prebuild».post := by
  intro E w ok loaded given
  simp only [«tuned-key-bindings--prebuild».Loaded] at loaded
  obtain ⟨l1, l2, _⟩ := loaded
  simp only [«tuned-key-bindings--prebuild».bb_2,
    «tuned-key-bindings--prebuild».bb_6,
    «tuned-key-bindings--prebuild».bb_8,
    «tuned-key-bindings--prebuild».bb_7,
    «tuned-key-bindings--prebuild».bb_5,
    «tuned-key-bindings--prebuild».bb_4,
    «tuned-key-bindings--prebuild».bb_3,
    «tuned-key-bindings--prebuild».bb_1,
    «tuned-key-bindings--prebuild».bb_0,
    «tuned-key-bindings--prebuild»]
  cover_state
  all_goals try (simp only [«tuned-key-bindings--prebuild».post]; done)

theorem «tuned-key-bindings--prebuild».example : «tuned-key-bindings--prebuild».Example «tuned-key-bindings--prebuild».pre :=
  trivial

/-- Nothing is asked of a caller. -/
theorem «tuned-key-bindings--prebuild».total : «tuned-key-bindings--prebuild».Total «tuned-key-bindings--prebuild».pre :=
  trivial

end Cover.Lisp
