import LeanElc.Equiv.Rewrite
import LeanElc.Equiv.ConstFold
import LeanElc.Equiv.Pass
import LeanElc.Equiv.Context

open LeanElc

/-- Representative valid inputs for the rewritten `and` bytecode. -/
def rewriteInputs : List (List Val) :=
  [ [.sym 0, .int 1]
  , [.int 1, .int 2]
  , [.int 3, .sym 1]
  , [.float 1, .sym 5]
  , [.sym 1, .sym 0]
  ]

theorem rewrite_boundedCheck_examples :
    boundedCheckMany andOrigCode andOptCode rewriteInputs {} 4 = true := by
  simp only [boundedCheckMany, rewriteInputs, List.all_cons, List.all_nil,
    Bool.and_eq_true]
  decide

example : Refines andOrigCode andOptCode {} := and_peephole_refines {}

/-- Constant-folding TV check on the zero-argument arithmetic bytecode. -/
def constFoldInputs : List (List Val) := [[]]

theorem constFold_boundedCheck_examples :
    boundedCheckMany constFoldOrigCode constFoldOptCode constFoldInputs {} 4 = true := by
  simp only [boundedCheckMany, constFoldInputs, List.all_cons, List.all_nil,
    Bool.and_eq_true]
  exact ⟨constFold_boundedCheck {} (by decide), trivial⟩

example : Refines constFoldOrigCode constFoldOptCode {} :=
  constFold_peephole_refines {}

example (r : RewriteRule) : Refines r.orig r.opt {} :=
  RewriteRule.refines r {}

example : (applyAdd1NegatePass rwContextOrigCode).2 = true := by
  decide
