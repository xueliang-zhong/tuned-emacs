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

/-! ## `tuned-markdown-math--find` -/

/-- `close` is in `s` at the place `k`. -/
def Match (close s : String) (k : Nat) : Prop :=
  k + close.toList.length ≤ s.toList.length ∧
    close = String.ofList ((s.toList.take (k + close.toList.length)).drop k)

/-- What the search cuts out of `s` to compare it. -/
theorem find_piece (close s : String) (k : Nat)
    (h : k + close.toList.length ≤ s.toList.length) :
    Prim.substring (.str s) (.int ↑k) (.int (↑k + ↑close.toList.length))
      = pure (.str (String.ofList
          ((s.toList.take (k + close.toList.length)).drop k))) := by
  have hs := Prim.substring_str s ↑k (↑k + ↑close.toList.length)
    (by omega) (by omega) (by omega)
  rwa [show ((k : Int) + ↑close.toList.length).toNat
      = k + close.toList.length by omega, Int.toNat_natCast] at hs

/-- Once something is found the loop is over. -/
theorem find_loop_found (length close s i : Val) (a : Int) :
    «tuned-markdown-math--find».loop1 length close s (.int a) i
      = pure (.nil, .int a, i) := by
  rw [«tuned-markdown-math--find».loop1]
  simp [elisp]

/-- The loop ends, because the place goes up to the length of `s`.  It ends
with nothing, or with a match that is not before the place. -/
theorem find_loop (close s : String) (n i : Nat)
    (hn : s.toList.length - i ≤ n) :
    ∃ r j, «tuned-markdown-math--find».loop1 (.int ↑s.toList.length)
        (.str close) (.str s) .nil (.int ↑i) = pure (.nil, r, j) ∧
      (r = .nil ∨ ∃ k : Nat, r = .int ↑k ∧ i ≤ k ∧ Match close s k) := by
  induction n generalizing i with
  | zero =>
      have hi : ¬ i < s.toList.length := by omega
      refine ⟨.nil, .int ↑i, ?_, .inl rfl⟩
      rw [«tuned-markdown-math--find».loop1]
      simp [elisp, eq_false hi]
  | succ n ih =>
      by_cases hi : i < s.toList.length
      · -- The rounds after this one, `d` places on.
        have rest : ∀ d : Nat, 0 < d → ∃ r j,
            «tuned-markdown-math--find».loop1 (.int ↑s.toList.length)
              (.str close) (.str s) .nil (.int (↑i + ↑d)) = pure (.nil, r, j) ∧
            (r = .nil ∨
              ∃ k : Nat, r = .int ↑k ∧ i ≤ k ∧ Match close s k) := by
          intro d hd
          obtain ⟨r, j, h, hr⟩ := ih (i + d) (by omega)
          refine ⟨r, j, by simpa using h, ?_⟩
          rcases hr with hr | ⟨k, hk, hik, hm⟩
          · exact .inl hr
          · exact .inr ⟨k, hk, by omega, hm⟩
        obtain ⟨c, haref⟩ : ∃ c : Int,
            Prim.aref (.str s) (.int ↑i) = pure (.int c) :=
          ⟨_, Prim.aref_str s ↑i (by omega) (by omega)⟩
        rw [«tuned-markdown-math--find».loop1]
        by_cases hfit : i + close.toList.length ≤ s.toList.length
        · have hfit' : (i : Int) + ↑close.toList.length
              ≤ ↑s.toList.length := by omega
          have hsub := find_piece close s i hfit
          by_cases hm : close = String.ofList
              ((s.toList.take (i + close.toList.length)).drop i)
          · refine ⟨.int ↑i, .int ↑i, ?_,
              .inr ⟨i, rfl, Nat.le_refl i, hfit, hm⟩⟩
            simp only [elisp, eq_true hi, eq_true hfit', hsub, eq_true hm,
              find_loop_found, Int.ofNat_lt, decide_true]
            simp
          · by_cases hc : c = 92
            · simpa [elisp, eq_true hi, eq_true hfit', hsub, eq_false hm, haref,
                eq_true hc] using rest 2 (by omega)
            · simpa [elisp, eq_true hi, eq_true hfit', hsub, eq_false hm, haref,
                eq_false hc] using rest 1 (by omega)
        · have hfit' : ¬ (i : Int) + ↑close.toList.length
              ≤ ↑s.toList.length := by omega
          by_cases hc : c = 92
          · simpa [elisp, eq_true hi, eq_false hfit', haref, eq_true hc] using
              rest 2 (by omega)
          · simpa [elisp, eq_true hi, eq_false hfit', haref, eq_false hc] using
              rest 1 (by omega)
      · refine ⟨.nil, .int ↑i, ?_, .inl rfl⟩
        rw [«tuned-markdown-math--find».loop1]
        simp [elisp, eq_false hi]

theorem «tuned-markdown-math-find-is-a-match» :
    «tuned-markdown-math-find-is-a-match».Statement := by
  intro close s start
  obtain ⟨r, j, hloop, hr⟩ := find_loop close s _ start (Nat.le_refl _)
  have hfind : «tuned-markdown-math--find» (.str close) (.str s) (.int ↑start)
      = pure r := by
    simp [elisp, hloop]
  simp only [«tuned-markdown-math-find-is-a-match».claim, hfind, pure_bind]
  rcases hr with rfl | ⟨k, rfl, hk, hfit, hm⟩
  · simp [elisp]
  · have hfit' : (k : Int) + ↑close.toList.length
        ≤ ↑s.toList.length := by omega
    have hk' : (start : Int) ≤ ↑k := by omega
    simp only [elisp, find_piece close s k hfit, eq_true hfit', eq_true hk']
    simpa using hm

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
