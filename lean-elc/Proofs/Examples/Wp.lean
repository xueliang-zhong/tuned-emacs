import LeanElc.Spec.WP

namespace LeanElc.Examples.Wp

open LeanElc

/-- Lifted absolute value written with a primitive conditional. -/
def absLift (a : Int) : LResult Val :=
  if a < 0 then .ok (.int (-a)) else .ok (.int a)

theorem absLift_wp (a : Int) :
    LResult.WpOk (fun v => v = .int (if a < 0 then -a else a)) (absLift a) := by
  unfold absLift
  elc_wp

/-- Every result of the lifted absolute value is a non-negative integer. -/
theorem absLift_pureSpec :
    PureSpec (fun v => ∃ n : Int, v = .int n ∧ 0 ≤ n) absLift := by
  intro a
  refine LResult.WpOk.mono ?_ (absLift_wp a)
  intro v hv
  rw [hv]
  by_cases h : a < 0
  · refine ⟨-a, ?_, by omega⟩
    simp [h]
  · refine ⟨a, ?_, by omega⟩
    simp [h]

/-- Clean fuel-free reference sum over a list of integers. -/
def sumRef : List Int → Int
  | [] => 0
  | a :: rest => a + sumRef rest

/-- Well-founded relation used by the lifted sum: list length decreases. -/
def listLenRel (xs ys : List Int) : Prop := xs.length < ys.length

theorem listLenRel_wf : WellFounded listLenRel :=
  InvImage.wf List.length Nat.lt_wfRel.wf

/-- One step of the well-founded lifted sum. -/
def sumStep (xs : List Int)
    (rec : (y : List Int) → listLenRel y xs → LResult Val) : LResult Val :=
  match xs with
  | [] => .ok (.int 0)
  | a :: rest =>
      LResult.bind (rec rest (by simp [listLenRel])) (fun v =>
        match v with
        | .int s => .ok (.int (a + s))
        | _ => .stuck (.badObject "sumWf expects an integer"))

/-- Fuel-free lifted sum defined by well-founded recursion. -/
def sumWf (xs : List Int) : LResult Val :=
  WellFounded.fix listLenRel_wf sumStep xs

theorem sumWf_wp (xs : List Int) :
    LResult.WpOk (fun v => v = .int (sumRef xs)) (sumWf xs) := by
  unfold sumWf
  refine LResult.wp_wf_fix listLenRel_wf
    (fun x v => v = .int (sumRef x)) sumStep ?_ xs
  intro x rec ih
  cases x with
  | nil =>
      simp [sumStep, sumRef, LResult.WpOk]
  | cons a rest =>
      dsimp only [sumStep]
      apply LResult.wp_bind (P := fun v => v = .int (sumRef rest))
      · exact ih rest (by simp [listLenRel])
      · intro v hv
        rw [hv]
        simp [LResult.WpOk, sumRef]

theorem sumWf_ok (xs : List Int) :
    sumWf xs = .ok (.int (sumRef xs)) := by
  obtain ⟨v, hv, hQ⟩ := (sumWf_wp xs).exists_ok
  rw [hv, hQ]

theorem sumWf_pureSpec :
    PureSpec (fun v => ∃ xs : List Int, v = .int (sumRef xs)) sumWf := by
  intro xs
  rw [sumWf_ok xs]
  exact ⟨xs, rfl⟩

end LeanElc.Examples.Wp
