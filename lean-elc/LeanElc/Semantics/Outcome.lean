import LeanElc.Semantics.State

namespace LeanElc

/-- Final result of executing bytecode.  `stuck` is a refusal by the model;
`oom` means fuel was exhausted (a bound, not an Emacs error). -/
inductive Outcome where
  | ret    (v : Val) (σ : State)
  | signal (sym : Val) (data : Val) (σ : State)
  | throw  (tag : Val) (v : Val) (σ : State)
  | stuck  (why : StuckReason)
  | oom
deriving Repr

/-- Result of one machine transition: either continue in a new state, or
finish with an outcome. -/
inductive StepResult where
  | running (σ : State)
  | finished (o : Outcome)
deriving Repr

/-- Result of a primitive call. -/
inductive PrimOutcome where
  | value  (v : Val) (σ : State)
  | signal (sym : Val) (data : Val) (σ : State)
  | throw  (tag : Val) (v : Val) (σ : State)
  | stuck  (why : StuckReason)
deriving Repr

end LeanElc
