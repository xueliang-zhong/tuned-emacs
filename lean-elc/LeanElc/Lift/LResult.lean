import LeanElc.Semantics.Run

namespace LeanElc

/-- Result of a lifted pure function.  It mirrors `Outcome` without the
heap/symbol state component. -/
inductive LResult (α : Type) where
  | ok     (v : α)
  | signal (sym data : Val)
  | throw  (tag val : Val)
  | stuck  (why : StuckReason)
deriving Repr

/-- Project a machine outcome to a lifted result, forgetting the state.
`oom` has no lifted counterpart: it means the fuel bound was too small. -/
def Outcome.toLResult : Outcome → Option (LResult Val)
  | .ret v _ => some (.ok v)
  | .signal sym data _ => some (.signal sym data)
  | .throw tag v _ => some (.throw tag v)
  | .stuck why => some (.stuck why)
  | .oom => none

/-- Fuel-independent agreement between a bytecode execution and a lifted
result: some fuel makes `run_bc` finish with a matching outcome. -/
def run_bc_rel (code : Code) (args : List Val) (σ : State) (r : LResult Val) : Prop :=
  ∃ fuel, Outcome.toLResult (run_bc fuel code args σ) = some r

/-- Monotonicity of fuel: once `run` has finished with a non-oom outcome, any
larger fuel gives the same outcome. -/
theorem run_finished_stable (σ : State) :
    ∀ (fuel : Nat) (o : Outcome), run fuel σ = o → o ≠ .oom →
      ∀ k : Nat, run (fuel + k) σ = o := by
  intro fuel
  induction fuel generalizing σ with
  | zero =>
      intro o h ho k
      simp [run] at h
      exact absurd h.symm ho
  | succ fuel ih =>
      intro o h ho k
      simp only [run] at h
      cases hs : Step.step σ with
      | finished o' =>
          simp only [hs] at h
          subst h
          cases k with
          | zero => simp [run, hs]
          | succ k => simp [run, hs]
      | running σ' =>
          simp only [hs] at h
          cases k with
          | zero => simp [run, hs]; exact h
          | succ k =>
              have e : fuel + 1 + (k + 1) = fuel + (k + 1) + 1 := by omega
              rw [e]
              simp only [run, hs]
              exact ih σ' o h ho (k + 1)

theorem run_bc_stable (code : Code) (args : List Val) (σ : State) :
    ∀ (fuel : Nat) (o : Outcome), run_bc fuel code args σ = o → o ≠ .oom →
      ∀ k : Nat, run_bc (fuel + k) code args σ = o := by
  intro fuel o h ho k
  unfold run_bc at h ⊢
  cases hst : Step.startState σ code args with
  | error o0 =>
      simp only [hst] at h ⊢
      exact h
  | ok σ' =>
      simp only [hst] at h ⊢
      exact run_finished_stable σ' fuel o h ho k

/-- `run_bc_rel` in the eventually-constant form used by lifted specifications. -/
theorem run_bc_rel_iff_eventually (code : Code) (args : List Val) (σ : State) (r : LResult Val) :
    run_bc_rel code args σ r ↔
      ∃ fuel₀, ∀ fuel ≥ fuel₀,
        Outcome.toLResult (run_bc fuel code args σ) = some r := by
  constructor
  · intro h
    rcases h with ⟨fuel₀, hfuel⟩
    have hfin : run_bc fuel₀ code args σ ≠ .oom := by
      intro hoom
      rw [hoom] at hfuel
      simp [Outcome.toLResult] at hfuel
    refine ⟨fuel₀, ?_⟩
    intro fuel hge
    obtain ⟨k, rfl⟩ : ∃ k, fuel = fuel₀ + k := ⟨fuel - fuel₀, by omega⟩
    have hstable := run_bc_stable code args σ fuel₀
      (run_bc fuel₀ code args σ) rfl hfin k
    rw [hstable]
    exact hfuel
  · intro h
    rcases h with ⟨fuel₀, h⟩
    exact ⟨fuel₀, h fuel₀ (by omega)⟩

end LeanElc
