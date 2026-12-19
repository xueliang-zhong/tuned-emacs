import LeanElc.Core

open LeanElc
open LeanElc.Core

/-- A nested closed Core expression exercising all arithmetic form classes. -/
def demoExpr : Expr :=
  .plus
    (.mult (.add1 (.add1 .zero)) (.add1 (.add1 (.add1 .zero))))
    (.diff (.max .zero (.neg (.add1 .zero))) (.min .zero (.sub1 .zero)))

theorem demoExpr_eval : demoExpr.eval [] = 7 := by
  decide

/-- Variables, let-binding and a zero-test conditional. -/
def demoIf : Expr :=
  .ifZero (.var 0)
    (.plus (.var 1) (.var 1))
    (.letBind (.add1 (.var 0)) (.plus (.var 0) (.var 1)))

theorem demoIf_eval_true : demoIf.eval [0, 10] = 20 := by
  decide

theorem demoIf_eval_false : demoIf.eval [2, 10] = 5 := by
  decide

theorem demoIf_compiles : (compileProgram 2 demoIf).isSome = true := by
  decide

theorem demoIf_run (σ : State) (hD : σ.evalDepth + 1 ≤ defaultMaxEvalDepth) :
    ∃ fuel code, compileProgram 2 demoIf = some code ∧
      run_bc fuel code [.int 10, .int 0] σ =
        .ret (.int 20) (coreFinalState σ) := by
  cases h : compileProgram 2 demoIf with
  | none =>
      have hc := demoIf_compiles
      rw [h] at hc
      cases hc
  | some code =>
      obtain ⟨fuel, hfuel⟩ := compile_correct_run demoIf [0, 10] σ code h hD
      have heval := demoIf_eval_true
      refine ⟨fuel, code, rfl, ?_⟩
      simpa [heval] using hfuel

theorem demoIf_run_false (σ : State) (hD : σ.evalDepth + 1 ≤ defaultMaxEvalDepth) :
    ∃ fuel code, compileProgram 2 demoIf = some code ∧
      run_bc fuel code [.int 10, .int 2] σ =
        .ret (.int 5) (coreFinalState σ) := by
  cases h : compileProgram 2 demoIf with
  | none =>
      have hc := demoIf_compiles
      rw [h] at hc
      cases hc
  | some code =>
      obtain ⟨fuel, hfuel⟩ := compile_correct_run demoIf [2, 10] σ code h hD
      have heval := demoIf_eval_false
      have hrev : ([2, 10] : List Int).reverse = [10, 2] := rfl
      refine ⟨fuel, code, rfl, ?_⟩
      simpa [hrev, heval] using hfuel

theorem demoExpr_compiles : (compileProgram 0 demoExpr).isSome = true := by
  decide

theorem demoExpr_run (σ : State) (hD : σ.evalDepth + 1 ≤ defaultMaxEvalDepth) :
    ∃ fuel code, compileProgram 0 demoExpr = some code ∧
      run_bc fuel code [] σ = .ret (.int 7) (coreFinalState σ) := by
  cases h : compileProgram 0 demoExpr with
  | none =>
      have hc := demoExpr_compiles
      rw [h] at hc
      cases hc
  | some code =>
      obtain ⟨fuel, hfuel⟩ := compile_correct_run demoExpr [] σ code h hD
      refine ⟨fuel, code, rfl, ?_⟩
      simpa [demoExpr_eval] using hfuel
