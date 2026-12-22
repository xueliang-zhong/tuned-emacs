import Lean.Meta.Tactic.Simp.RegisterCommand

/-! The simp set of the Emacs Lisp model.  An attribute can only be used in a
module that imports its registration, so it has one of its own. -/

/-- Equations that evaluate Emacs Lisp on arguments of known types.  The
generator puts the blocks that are not in a loop in it as well. -/
register_simp_attr elisp
