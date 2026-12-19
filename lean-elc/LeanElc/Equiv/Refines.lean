import LeanElc.Lift.LResult
import LeanElc.Semantics.Env
import LeanElc.WF.Sound

namespace LeanElc

/-- Refinement relation on lifted results.  A stuck left-hand side is
unconstrained (the right-hand side may be more defined), while all other
results must agree. -/
def LResultRel {α : Type} (r1 r2 : LResult α) : Prop :=
  match r1 with
  | .stuck _ => True
  | .ok a => match r2 with | .ok b => a = b | _ => False
  | .signal s1 d1 => match r2 with | .signal s2 d2 => s1 = s2 ∧ d1 = d2 | _ => False
  | .throw t1 v1 => match r2 with | .throw t2 v2 => t1 = t2 ∧ v1 = v2 | _ => False

/-- Relation on machine outcomes corresponding to `LResultRel`.  States are
forgotten here; the pure relation is refined later with heap isomorphism. -/
def outcomeRel (o1 o2 : Outcome) : Prop :=
  match Outcome.toLResult o1, Outcome.toLResult o2 with
  | some r1, some r2 => LResultRel r1 r2
  | some (.stuck _), none => True
  | none, _ => True
  | some _, none => False

theorem outcomeRel_refl (o : Outcome) : outcomeRel o o := by
  unfold outcomeRel
  cases h : Outcome.toLResult o with
  | none => trivial
  | some r =>
      cases r <;> simp [LResultRel]

theorem lResultRel_refl (r : LResult Val) : LResultRel r r := by
  cases r <;> simp [LResultRel]

/-- A witnessing run at a fixed fuel determines the unique eventual result. -/
theorem run_bc_rel_matches_run (c : Code) (args : List Val) (σ : State)
    (n : Nat) (o : Outcome) (r : LResult Val)
    (h : run_bc n c args σ = o) (ho : o ≠ .oom)
    (hr : run_bc_rel c args σ r) :
    Outcome.toLResult o = some r := by
  rw [run_bc_rel_iff_eventually] at hr
  rcases hr with ⟨f0, hf0⟩
  obtain ⟨k, hk⟩ : ∃ k, max n f0 = n + k :=
    ⟨max n f0 - n, by omega⟩
  have hstable := run_bc_stable c args σ n o h ho k
  have hto := hf0 (max n f0) (Nat.le_max_right n f0)
  rw [hk, hstable] at hto
  exact hto

theorem run_bc_rel_of_run (c : Code) (args : List Val) (σ : State)
    (n : Nat) (o : Outcome) (r : LResult Val)
    (h : run_bc n c args σ = o) (hto : Outcome.toLResult o = some r) :
    run_bc_rel c args σ r :=
  ⟨n, by rw [h, hto]⟩

theorem run_bc_rel_eq_of_run_bc_eq (c1 c2 : Code) (args : List Val) (σ : State)
    (heq : ∀ fuel, run_bc fuel c1 args σ = run_bc fuel c2 args σ)
    {r1 r2 : LResult Val}
    (h1 : run_bc_rel c1 args σ r1) (h2 : run_bc_rel c2 args σ r2) :
    r1 = r2 := by
  rw [run_bc_rel_iff_eventually] at h1 h2
  rcases h1 with ⟨f1, hf1⟩
  rcases h2 with ⟨f2, hf2⟩
  have e1 := hf1 (max f1 f2) (Nat.le_max_left f1 f2)
  have e2 := hf2 (max f1 f2) (Nat.le_max_right f1 f2)
  rw [heq (max f1 f2)] at e1
  exact Option.some.inj (e1.symm.trans e2)

/-- Translation validation relation: over every input and heap/symbol state
satisfying the environment assumptions, if both code objects are structurally
well-formed, every pair of eventual results refines. -/
def Refines (c1 c2 : Code) (A : EnvAssumption) : Prop :=
  ∀ (σ : State) (args : List Val),
    A.holds σ →
    (∃ info1, WellFormed c1 info1) →
    (∃ info2, WellFormed c2 info2) →
    ∀ r1 r2, run_bc_rel c1 args σ r1 → run_bc_rel c2 args σ r2 →
      LResultRel r1 r2

theorem refines_refl (c : Code) (A : EnvAssumption) : Refines c c A := by
  intro σ args _ _ _ r1 r2 h1 h2
  have hEq : r1 = r2 := by
    -- both `run_bc_rel` witnesses describe the same eventual outcome
    rw [run_bc_rel_iff_eventually] at h1 h2
    rcases h1 with ⟨n1, hn1⟩
    rcases h2 with ⟨n2, hn2⟩
    have hboth := hn1 (max n1 n2) (Nat.le_max_left _ _)
    have hboth2 := hn2 (max n1 n2) (Nat.le_max_right _ _)
    rw [hboth] at hboth2
    exact Option.some.inj hboth2
  subst hEq
  cases r1 <;> simp [LResultRel]

end LeanElc
