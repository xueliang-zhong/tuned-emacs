import LeanElc.Semantics.Step

namespace LeanElc

/-- Run `fuel` machine transitions from `σ`. -/
def run (fuel : Nat) (σ : State) : Outcome :=
  match fuel with
  | 0 => .oom
  | fuel + 1 =>
      match Step.step σ with
      | .finished o => o
      | .running σ' => run fuel σ'

/-- Run bytecode `code` with `args` in state `σ`. -/
def run_bc (fuel : Nat) (code : Code) (args : List Val) (σ : State) : Outcome :=
  match Step.startState σ code args with
  | .error o => o
  | .ok σ' => run fuel σ'

end LeanElc
