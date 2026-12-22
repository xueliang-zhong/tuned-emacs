import Lean.Meta.Tactic.Simp.RegisterCommand

/-! The simp set of the Emacs Lisp model.  An attribute can only be used in a
module that imports its registration, so it has one of its own. -/

/-- Equations that evaluate Emacs Lisp on arguments of known types.  The
exporter puts the functions that are not recursive in it as well. -/
register_simp_attr elisp
