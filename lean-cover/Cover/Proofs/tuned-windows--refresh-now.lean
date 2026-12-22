import Cover.Generated.«tuned-windows--refresh-now»

/-! What `tuned-windows--refresh-now` relies on, and what it promises. -/

-- To use the definition of a function of lisp/ that has state:
-- model: NAME

set_option linter.unusedVariables false

namespace Cover.Lisp

/-- What a caller has to ensure. -/
def «tuned-windows--refresh-now».pre : Prop :=
  True

/-- What the function returns, and the state it leaves. -/
def «tuned-windows--refresh-now».post (before : World) (result : Val) (after : World) : Prop :=
  True

theorem «tuned-windows--refresh-now».covered :
    «tuned-windows--refresh-now».Covered «tuned-windows--refresh-now».pre «tuned-windows--refresh-now».post := by
  intro E w ok loaded given
  simp only [«tuned-windows--refresh-now».Loaded] at loaded
  obtain ⟨l1, _⟩ := loaded
  simp only [«tuned-windows--refresh-now».bb_2,
    «tuned-windows--refresh-now».bb_5,
    «tuned-windows--refresh-now».bb_8,
    «tuned-windows--refresh-now».bb_6,
    «tuned-windows--refresh-now».bb_6_pop,
    «tuned-windows--refresh-now».bb_4,
    «tuned-windows--refresh-now».bb_3,
    «tuned-windows--refresh-now».bb_1,
    «tuned-windows--refresh-now».bb_0,
    «tuned-windows--refresh-now»]
  cover_state
  all_goals try (simp only [«tuned-windows--refresh-now».post]; done)

theorem «tuned-windows--refresh-now».example : «tuned-windows--refresh-now».Example «tuned-windows--refresh-now».pre :=
  trivial

/-- Nothing is asked of a caller. -/
theorem «tuned-windows--refresh-now».total : «tuned-windows--refresh-now».Total «tuned-windows--refresh-now».pre :=
  trivial

end Cover.Lisp
