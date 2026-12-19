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

/-- A countdown `while` loop: `cur := 3; while (cur != 0) cur := cur - 1`. -/
def demoWhileInit : Expr := .add1 (.add1 (.add1 .zero))
def demoWhileCond : Expr := .var 0
def demoWhileBody : Expr := .sub1 (.var 0)

theorem demoWhile_eval : whileEval [] demoWhileInit demoWhileCond demoWhileBody 4 = some 0 := by
  decide

theorem demoWhile_compiles : (compileWhileProgram 0 demoWhileInit demoWhileCond demoWhileBody).isSome = true := by
  decide

theorem demoWhile_run (σ : State) (hD : σ.evalDepth + 1 ≤ defaultMaxEvalDepth) :
    ∃ fuel code, compileWhileProgram 0 demoWhileInit demoWhileCond demoWhileBody = some code ∧
      run_bc fuel code [] σ = .ret (.int 0) (coreFinalState σ) := by
  cases h : compileWhileProgram 0 demoWhileInit demoWhileCond demoWhileBody with
  | none =>
      have hc := demoWhile_compiles
      rw [h] at hc
      cases hc
  | some code =>
      obtain ⟨fuel, hfuel⟩ := compileWhile_correct_run []
        demoWhileInit demoWhileCond demoWhileBody 4 0 σ code h demoWhile_eval hD
      exact ⟨fuel, code, rfl, hfuel⟩

/-- A loop with a captured environment variable: increment `cur` from 3 until
it reaches the parameter `10`. -/
def demoWhileEnvInit : Expr := .add1 (.add1 (.add1 .zero))
def demoWhileEnvCond : Expr := .diff (.var 1) (.var 0)
def demoWhileEnvBody : Expr := .add1 (.var 0)

theorem demoWhileEnv_eval :
    whileEval [10] demoWhileEnvInit demoWhileEnvCond demoWhileEnvBody 10 = some 10 := by
  decide

theorem demoWhileEnv_compiles :
    (compileWhileProgram 1 demoWhileEnvInit demoWhileEnvCond demoWhileEnvBody).isSome = true := by
  decide

theorem demoWhileEnv_run (σ : State) (hD : σ.evalDepth + 1 ≤ defaultMaxEvalDepth) :
    ∃ fuel code, compileWhileProgram 1 demoWhileEnvInit demoWhileEnvCond demoWhileEnvBody = some code ∧
      run_bc fuel code [.int 10] σ = .ret (.int 10) (coreFinalState σ) := by
  cases h : compileWhileProgram 1 demoWhileEnvInit demoWhileEnvCond demoWhileEnvBody with
  | none =>
      have hc := demoWhileEnv_compiles
      rw [h] at hc
      cases hc
  | some code =>
      obtain ⟨fuel, hfuel⟩ := compileWhile_correct_run [10]
        demoWhileEnvInit demoWhileEnvCond demoWhileEnvBody 10 10 σ code h
        demoWhileEnv_eval hD
      exact ⟨fuel, code, rfl, hfuel⟩

/-- Lisp truthiness/symbol conditions: `nil` is false; `t` and nonzero
integers (and in Emacs Lisp, zero too) are truthy. -/
def demoTruthy : LispExpr :=
  .ifTruthy .nilLit
    .tLit
    (.ifTruthy (.intExpr (.add1 .zero))
      (.ifTruthy .tLit (.intExpr (.add1 (.add1 .zero))) .nilLit)
      .nilLit)

theorem demoTruthy_eval : demoTruthy.eval [] = .int 2 := by
  decide

theorem demoTruthy_compiles : (compileLispProgram 0 demoTruthy).isSome = true := by
  decide

theorem demoTruthy_run (σ : State) (hD : σ.evalDepth + 1 ≤ defaultMaxEvalDepth) :
    ∃ fuel code, compileLispProgram 0 demoTruthy = some code ∧
      run_bc fuel code [] σ = .ret (.int 2) (coreFinalState σ) := by
  cases h : compileLispProgram 0 demoTruthy with
  | none =>
      have hc := demoTruthy_compiles
      rw [h] at hc
      cases hc
  | some code =>
      obtain ⟨fuel, hfuel⟩ := compileLisp_correct_run demoTruthy [] σ code h hD
      refine ⟨fuel, code, rfl, ?_⟩
      simpa [demoTruthy_eval] using hfuel

/-- Unlike a zero test, Lisp truthiness treats integer `0` as true. -/
def demoZeroTruthy : LispExpr :=
  .ifTruthy (.intExpr .zero) .tLit .nilLit

theorem demoZeroTruthy_eval : demoZeroTruthy.eval [] = .sym 1 := by
  decide

theorem demoZeroTruthy_compiles : (compileLispProgram 0 demoZeroTruthy).isSome = true := by
  decide

theorem demoZeroTruthy_run (σ : State) (hD : σ.evalDepth + 1 ≤ defaultMaxEvalDepth) :
    ∃ fuel code, compileLispProgram 0 demoZeroTruthy = some code ∧
      run_bc fuel code [] σ = .ret .t (coreFinalState σ) := by
  cases h : compileLispProgram 0 demoZeroTruthy with
  | none =>
      have hc := demoZeroTruthy_compiles
      rw [h] at hc
      cases hc
  | some code =>
      obtain ⟨fuel, hfuel⟩ := compileLisp_correct_run demoZeroTruthy [] σ code h hD
      refine ⟨fuel, code, rfl, ?_⟩
      simpa [demoZeroTruthy_eval, Val.t] using hfuel
