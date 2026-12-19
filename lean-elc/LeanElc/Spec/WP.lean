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

@[simp] theorem bind_ok {α β : Type} (a : α) (f : α → LResult β) :
    bind (.ok a) f = f a := rfl

@[simp] theorem bind_signal {α β : Type} (sym data : Val) (f : α → LResult β) :
    bind (.signal sym data) f = .signal sym data := rfl

@[simp] theorem bind_throw {α β : Type} (tag val : Val) (f : α → LResult β) :
    bind (.throw tag val) f = .throw tag val := rfl

@[simp] theorem bind_stuck {α β : Type} (why : StuckReason) (f : α → LResult β) :
    bind (.stuck why) f = .stuck why := rfl

theorem wp_ok_iff {α : Type} {Q : α → Prop} {v : α} :
    WpOk Q (.ok v) ↔ Q v := Iff.rfl

/-- The result relation for a primitive `if` in lifted code. -/
theorem wp_ite {α : Type} {Q : α → Prop} (c : Prop) [Decidable c]
    {t e : LResult α} (ht : c → WpOk Q t) (he : ¬c → WpOk Q e) :
    WpOk Q (if c then t else e) := by
  by_cases hc : c
  · simp [hc, ht hc]
  · simp [hc, he hc]

/-- Postcondition monotonicity. -/
theorem WpOk.mono {α : Type} {P Q : α → Prop}
    (h : ∀ v, P v → Q v) {r : LResult α} (hr : WpOk P r) : WpOk Q r := by
  cases r with
  | ok v => exact h v hr
  | signal _ _ => exact hr
  | throw _ _ => exact hr
  | stuck _ => exact hr

/-- Any `WpOk` proof exposes an `ok` result satisfying the postcondition. -/
theorem WpOk.exists_ok {α : Type} {Q : α → Prop} {r : LResult α}
    (hr : WpOk Q r) : ∃ v, r = .ok v ∧ Q v := by
  cases r with
  | ok v => exact ⟨v, rfl, hr⟩
  | signal _ _ => exact False.elim hr
  | throw _ _ => exact False.elim hr
  | stuck _ => exact False.elim hr

/-- Well-founded recursion rule for lifted computations.  This is the
fuel-independent analogue of induction over `run`'s fuel. -/
theorem wp_wf_fix {α β : Type} {r : α → α → Prop} (hwf : WellFounded r)
    (Q : α → β → Prop)
    (step : (x : α) → ((y : α) → r y x → LResult β) → LResult β)
    (h : ∀ x rec, (∀ y hy, WpOk (Q y) (rec y hy)) → WpOk (Q x) (step x rec)) :
    ∀ x, WpOk (Q x) (WellFounded.fix hwf step x) := by
  intro x
  refine WellFounded.induction
    (C := fun x => WpOk (Q x) (WellFounded.fix hwf step x)) hwf x ?_
  intro y ih
  rw [WellFounded.fix_eq]
  exact h y (fun z _ => WellFounded.fix hwf step z) ih

end LResult

/-- A lifted pure function is fully correct when it always returns `ok`
satisfying `Q`. -/
def PureSpec {α : Type} (Q : Val → Prop) (f : α → LResult Val) : Prop :=
  ∀ a, LResult.WpOk Q (f a)

theorem pureSpec_intro {α : Type} {Q : Val → Prop} {f : α → LResult Val}
    (h : ∀ a, LResult.WpOk Q (f a)) : PureSpec Q f := h

theorem PureSpec.mono {α : Type} {P Q : Val → Prop} {f : α → LResult Val}
    (h : ∀ v, P v → Q v) (hf : PureSpec P f) : PureSpec Q f :=
  fun a => LResult.WpOk.mono h (hf a)

end LeanElc

/-- Tactic layer for shallow WP goals: opens a primitive conditional and
discharges pure `ok` branches. -/
macro "elc_wp" : tactic =>
  `(tactic|
    (first
      | (apply LeanElc.LResult.wp_ite <;> intro hc <;>
          simp [LeanElc.PureSpec, LeanElc.LResult.WpOk, LeanElc.LResult.bind,
            LeanElc.LResult.bind_ok, hc])
      | simp [LeanElc.PureSpec, LeanElc.LResult.WpOk, LeanElc.LResult.bind,
          LeanElc.LResult.bind_ok]))
