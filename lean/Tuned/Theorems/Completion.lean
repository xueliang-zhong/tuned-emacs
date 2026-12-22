import Tuned.Generated.Completion

/-! Proofs of the theorems stated in `lisp/tuned-completion.el`. -/

namespace Tuned.Theorems

open Tuned.Elisp Tuned.Generated

theorem «tuned-completion-wrap-index-in-range» :
    «tuned-completion-wrap-index-in-range».Statement := by
  elisp_auto
  intro index delta count h
  have h1 := Int.fmod_nonneg_of_pos (index + delta) h
  have h2 := Int.fmod_lt_of_pos (index + delta) h
  omega

end Tuned.Theorems
