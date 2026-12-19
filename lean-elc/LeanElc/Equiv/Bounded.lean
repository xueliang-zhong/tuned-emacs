import LeanElc.Lift.LResult
import LeanElc.Semantics.Unwind

namespace LeanElc

/-- Cheap comparison of two outcomes for bounded counterexample search.  It
compares immediate values, symbols and references by the model's `valEq`;
heap contents are not compared deeply.  A `false` answer is therefore a
definite mismatch, while `true` is only a bounded check. -/
def boundedOutcomeEq (o1 o2 : Outcome) : Bool :=
  match o1, o2 with
  | .ret a _, .ret b _ => valEq a b
  | .signal s1 d1 _, .signal s2 d2 _ => valEq s1 s2 && valEq d1 d2
  | .throw t1 v1 _, .throw t2 v2 _ => valEq t1 t2 && valEq v1 v2
  | .stuck _, .stuck _ => true
  | .oom, .oom => true
  | _, _ => false

/-- Run both code objects for the same bounded fuel and compare outcomes. -/
def boundedCheck (c1 c2 : Code) (args : List Val) (σ : State) (fuel : Nat) : Bool :=
  boundedOutcomeEq (run_bc fuel c1 args σ) (run_bc fuel c2 args σ)

/-- Check a list of test inputs with a fixed fuel bound. -/
def boundedCheckMany (c1 c2 : Code) (inputs : List (List Val)) (σ : State) (fuel : Nat) :
    Bool :=
  inputs.all (fun args => boundedCheck c1 c2 args σ fuel)

theorem valEq_self (v : Val) : valEq v v = true := by
  cases v <;> simp [valEq]

theorem boundedOutcomeEq_self (o : Outcome) : boundedOutcomeEq o o = true := by
  cases o <;> simp [boundedOutcomeEq, valEq_self]

/-- If the bounded checker finds a mismatch while outcomes are equal, the
checker's `valEq` comparison must have failed; equivalently, a `false`
answer certifies a bounded discrepancy. -/
theorem boundedCheck_false_not_equal (c1 c2 : Code) (args : List Val) (σ : State)
    (fuel : Nat) (h : boundedCheck c1 c2 args σ fuel = false) :
    run_bc fuel c1 args σ ≠ run_bc fuel c2 args σ := by
  intro heq
  have htrue : boundedCheck c1 c2 args σ fuel = true := by
    unfold boundedCheck
    rw [heq]
    exact boundedOutcomeEq_self _
  rw [h] at htrue
  cases htrue

end LeanElc
