import LeanElc.Semantics.State

namespace LeanElc

/-- Explicit environment assumptions under which a verifier result holds.
They are written as entry-state conditions, mirroring the guards emitted by
`tuned-elisp-compile`. -/
structure EnvAssumption where
  fnDefs   : List (SymId × Code) := []
  noAdvice : List SymId := []
  specials : List (SymId × Val) := []
  readonly : List SymId := []

namespace EnvAssumption

/-- The function cell of `sym` is some reference to an object whose code is
exactly `code`. -/
def FunctionCellIs (σ : State) (sym : SymId) (code : Code) : Prop :=
  ∃ p, σ.heap[p]? = some (.bcfn code) ∧
    σ.syms.getFunctionCell? sym = some (some (.ref p))

/-- Entry-state interpretation of an `EnvAssumption`.  `noAdvice` and
`readonly` are recorded explicitly even though the abstract machine has no
advice mechanism; they document the real-Emacs side conditions. -/
def holds (A : EnvAssumption) (σ : State) : Prop :=
  (∀ sc ∈ A.fnDefs, FunctionCellIs σ sc.1 sc.2) ∧
  (∀ s ∈ A.specials, σ.syms.getValue? s.1 = some (some s.2)) ∧
  True

end EnvAssumption

end LeanElc
