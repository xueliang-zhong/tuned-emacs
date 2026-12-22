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

/-! ## `tuned-markdown-math--starts` -/

/-- The space after column `i`. -/
def gap (i : Nat) : Int := if (i : Int).tmod 2 = 0 then 10 else 30

theorem gap_spec (i : Nat) :
    «tuned-markdown-math--gap» (.int ↑i) = pure (.int (gap i)) := by
  simp only [elisp, gap]
  simp
  split <;> rfl

/-- Where the columns `widths` start, when the first is column `i` and starts
at `place`. -/
def startsFrom (place : Int) (i : Nat) : List Nat → List Int
  | [] => []
  | w :: ws => place :: startsFrom (place + w + gap i) (i + 1) ws

/-- The loop puts the starts before `acc`, the last one first. -/
theorem starts_loop (ws : List Nat) (place : Int) (i : Nat) (acc : List Val) :
    ∃ p j, «tuned-markdown-math--starts».loop1 (row ws) (.int place)
        (.int ↑i) (ofList acc)
      = pure (.nil, p, j,
          ofList (((startsFrom place i ws).map Val.int).reverse ++ acc)) := by
  induction ws generalizing place i acc with
  | nil => exact ⟨_, _, rfl⟩
  | cons w ws ih =>
      obtain ⟨p, j, h⟩ := ih (place + w + gap i) (i + 1) (.int place :: acc)
      refine ⟨p, j, ?_⟩
      simp only [row, List.map_cons, ofList_cons,
        «tuned-markdown-math--starts».loop1, gap_spec]
      simp only [row, ofList_cons, Int.natCast_add, Int.natCast_one] at h
      simp [elisp, h, startsFrom]

theorem starts_spec (ws : List Nat) :
    «tuned-markdown-math--starts» (row ws)
      = pure (ofList ((startsFrom 0 0 ws).map Val.int)) := by
  obtain ⟨p, j, h⟩ := starts_loop ws 0 0 []
  simp only [ofList_nil, Int.natCast_zero, List.append_nil] at h
  simp only [«tuned-markdown-math--starts», h, pure_bind, Prim.reverse_ofList,
    List.reverse_reverse]

theorem startsFrom_length (ws : List Nat) (place : Int) (i : Nat) :
    (startsFrom place i ws).length = ws.length := by
  induction ws generalizing place i with
  | nil => rfl
  | cons w ws ih => simp [startsFrom, ih]

/-- Between two starts there is room for the column and a space. -/
theorem startsFrom_room (ws : List Nat) (place : Int) (i k : Nat)
    (h : k + 1 < ws.length) :
    ∃ a w b, (startsFrom place i ws)[k]? = some a ∧ ws[k]? = some w ∧
      (startsFrom place i ws)[k + 1]? = some b ∧ a + (w : Int) < b := by
  induction ws generalizing place i k with
  | nil => simp at h
  | cons w ws ih =>
      cases k with
      | zero =>
          cases ws with
          | nil => simp at h
          | cons v ws =>
              refine ⟨place, w, place + w + gap i, rfl, rfl, rfl, ?_⟩
              simp only [gap]
              split <;> omega
      | succ k =>
          simp only [List.length_cons] at h
          simpa [startsFrom] using
            ih (place + w + gap i) (i + 1) k (by omega)

theorem «tuned-markdown-math-starts-leave-room» :
    «tuned-markdown-math-starts-leave-room».Statement := by
  intro widths i given
  have hi : i + 1 < widths.length := by
    simp [elisp] at given
    omega
  have hspec := starts_spec widths
  simp only [row] at hspec
  obtain ⟨a, w, b, ha, hw, hb, hab⟩ := startsFrom_room widths 0 0 i hi
  have next : ((i : Int) + 1).toNat = i + 1 := by omega
  simp only [«tuned-markdown-math-starts-leave-room».claim, hspec, pure_bind]
  simp [elisp, startsFrom_length, ha, hw, hb, next, hab, -bind_pure_comp]

end Tuned.Theorems
