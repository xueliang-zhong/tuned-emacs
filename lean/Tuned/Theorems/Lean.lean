import Tuned.Generated.Lean

/-! Proofs of the theorems stated in `lisp/tuned-lean.el`. -/

namespace Tuned.Theorems

open Tuned.Elisp Tuned.Generated

theorem spinningAmong_spec (busy requested : List Val) :
    «tuned-lean--spinning-among» (ofList busy) (ofList requested)
      = pure (ofList (requested.filter fun x => decide (x ∈ busy))) := by
  simp only [«tuned-lean--spinning-among», Prim.seqFilter,
    Prim.sequence_ofList, pure_bind]
  rw [Prim.filtered_eq _ (fun x => decide (x ∈ busy)) _
    fun x _ => Prim.member_ofList x busy]
  rfl

theorem «tuned-lean-spinning-among-is-busy-and-asked» :
    «tuned-lean-spinning-among-is-busy-and-asked».Statement := by
  intro busy requested buffer
  simp only [«tuned-lean-spinning-among-is-busy-and-asked».claim,
    spinningAmong_spec, pure_bind]
  obtain ⟨u, hu, tu⟩ := Prim.member_ofList buffer
    (requested.filter fun x => decide (x ∈ busy))
  obtain ⟨v, hv, tv⟩ := Prim.member_ofList buffer busy
  obtain ⟨w, hw, tw⟩ := Prim.member_ofList buffer requested
  by_cases h1 : buffer ∈ busy <;> by_cases h2 : buffer ∈ requested <;>
    simp [h1, h2] at tu tv tw <;>
    simp [elisp, hu, hv, hw, tu, tv, tw]

end Tuned.Theorems
