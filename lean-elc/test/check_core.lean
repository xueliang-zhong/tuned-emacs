import LeanElc.Core

open LeanElc
open LeanElc.Core

/-- A nested Core expression exercising all arithmetic form classes. -/
def demoExpr : Expr :=
  .plus
    (.mult (.add1 (.add1 .zero)) (.add1 (.add1 (.add1 .zero))))
    (.diff (.max .zero (.neg (.add1 .zero))) (.min .zero (.sub1 .zero)))

theorem demoExpr_eval : demoExpr.eval = 7 := by
  decide

example (σ : State) (hD : σ.evalDepth + 1 ≤ defaultMaxEvalDepth) :
    run_bc (compileSteps demoExpr + 1) (compileCode demoExpr) [] σ =
      .ret (.int 7) (coreFinalState σ) := by
  have h := compile_correct_run demoExpr σ hD
  rw [demoExpr_eval] at h
  exact h
