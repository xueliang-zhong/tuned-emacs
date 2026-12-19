import LeanElc.Lift.LResult
import LeanElc.Spec.Abstraction

namespace LeanElc

namespace LResult

/-- Monadic bind for lifted results: success continues, aborts propagate. -/
def bind {α β : Type} : LResult α → (α → LResult β) → LResult β
  | .ok a, f => f a
  | .signal sym data, _ => .signal sym data
  | .throw tag val, _ => .throw tag val
  | .stuck why, _ => .stuck why

/-- Success postcondition: the computation returns an `ok` value satisfying
`Q`, with no signal/throw/stuck. -/
def WpOk {α : Type} (Q : α → Prop) : LResult α → Prop
  | .ok v => Q v
  | .signal _ _ => False
  | .throw _ _ => False
  | .stuck _ => False

theorem wp_ok_intro {α : Type} {Q : α → Prop} {v : α} (h : Q v) :
    WpOk Q (.ok v) := h

theorem wp_bind {α β : Type} {Q : β → Prop} {P : α → Prop}
    {r : LResult α} {f : α → LResult β}
    (hr : WpOk P r) (hf : ∀ a, P a → WpOk Q (f a)) :
    WpOk Q (bind r f) := by
  induction r with
  | ok a => exact hf a hr
  | signal sym data => exact hr
  | throw tag val => exact hr
  | stuck why => exact hr

end LResult

/-- A lifted pure function is fully correct when it always returns `ok`
satisfying `Q`. -/
def PureSpec {α : Type} (Q : Val → Prop) (f : α → LResult Val) : Prop :=
  ∀ a, LResult.WpOk Q (f a)

end LeanElc
