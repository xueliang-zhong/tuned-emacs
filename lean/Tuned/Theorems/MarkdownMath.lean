import Tuned.Generated.MarkdownMath

/-! Proofs of the theorems stated in `lisp/tuned-markdown-math.el`. -/

namespace Tuned.Theorems

open Tuned.Elisp Tuned.Generated

/-- What `tuned-markdown-math--merge-max` computes on rows of widths. -/
def mergeMax : List Nat → List Nat → List Nat
  | [], b => b
  | a, [] => a
  | x :: a, y :: b => max x y :: mergeMax a b

/-- A row of widths as Lisp has it. -/
abbrev row (xs : List Nat) : Val :=
  ofList (xs.map fun (x : Nat) => .int ↑x)

theorem mergeMax_spec (a b : List Nat) :
    «tuned-markdown-math--merge-max» (row a) (row b)
      = pure (row (mergeMax a b)) := by
  induction a generalizing b with
  | nil =>
      rw [«tuned-markdown-math--merge-max»]
      simp [elisp, mergeMax]
  | cons x a ih =>
      cases b with
      | nil =>
          rw [«tuned-markdown-math--merge-max»]
          simp [elisp, mergeMax]
      | cons y b =>
          rw [«tuned-markdown-math--merge-max»]
          have h := ih b
          simp only [row] at h
          have hmax : max (x : Int) (y : Int) = ((max x y : Nat) : Int) := by
            omega
          simp only [elisp, mergeMax, h, row, List.map_cons, hmax]
          rfl

theorem mergeMax_length (a b : List Nat) :
    (mergeMax a b).length = max a.length b.length := by
  induction a generalizing b with
  | nil => simp [mergeMax]
  | cons x a ih =>
      cases b with
      | nil => simp [mergeMax]
      | cons y b => simp [mergeMax, ih]

theorem mergeMax_get (a b : List Nat) (i : Nat) :
    (mergeMax a b)[i]?.getD 0 = max (a[i]?.getD 0) (b[i]?.getD 0) := by
  induction a generalizing b i with
  | nil => simp [mergeMax]
  | cons x a ih =>
      cases b with
      | nil => simp [mergeMax]
      | cons y b => cases i <;> simp [mergeMax, ih]

theorem «tuned-markdown-math-merge-max-fits-both» :
    «tuned-markdown-math-merge-max-fits-both».Statement := by
  intro a b column
  have hspec := mergeMax_spec a b
  have hget := mergeMax_get a b column
  simp only [row] at hspec
  cases ha : a[column]? <;> cases hb : b[column]? <;>
    cases hm : (mergeMax a b)[column]? <;>
    simp [ha, hb, hm] at hget <;>
    simp [elisp, hspec, mergeMax_length, ha, hb, hm, -bind_pure_comp] <;>
    omega

end Tuned.Theorems
