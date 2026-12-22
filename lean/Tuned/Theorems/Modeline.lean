import Tuned.Generated.Modeline

/-! Proofs of the theorems stated in `lisp/tuned-modeline.el`. -/

namespace Tuned.Theorems

open Tuned.Elisp Tuned.Generated

theorem «tuned-modeline-parse-head-names-the-branch» :
    «tuned-modeline-parse-head-names-the-branch».Statement := by
  intro branch
  have h : ("ref: refs/heads/" ++ (branch ++ "")).toList.length
      = 16 + branch.toList.length := by simp; omega
  have hcut := Prim.substring_str_nil ("ref: refs/heads/" ++ (branch ++ "")) 16
    (by omega) (by omega)
  simp [elisp] at hcut ⊢
  simp [hcut, elisp]

end Tuned.Theorems
