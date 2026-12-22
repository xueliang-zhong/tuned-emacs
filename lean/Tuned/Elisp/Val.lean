/-
# The values and the outcomes of Emacs Lisp

The model behind `deftheorem` (see `DEFTHEOREM.md`).  Lisp is untyped, so
there is one type of values, and `nil` is one of them: the symbol, false and
the empty list at once.  An evaluation can end in a value, signal an error or
not end; `Res` keeps the three apart, so that a claim can say which of them
does not happen.

Not in the model: floats, markers, vectors, buffers, circular and mutated
structure, text properties, strings with raw bytes, and the identity (`eq`)
of anything but symbols.
-/

namespace Tuned.Elisp

/-- A value of Emacs Lisp. -/
inductive Val where
  | int (i : Int)
  | sym (name : String)
  | str (s : String)
  | cons (car cdr : Val)
  deriving DecidableEq, Repr

namespace Val

/-- `nil`: the symbol, false and the empty list. -/
@[match_pattern] abbrev nil : Val := .sym "nil"

/-- `t`. -/
@[match_pattern] abbrev t : Val := .sym "t"

end Val

/-- An error that a primitive signals, with the data Emacs gives it. -/
inductive Signal where
  /-- `(wrong-type-argument PREDICATE VALUE)` -/
  | wrongType (predicate : String) (value : Val)
  /-- `(arith-error)` -/
  | arith
  deriving DecidableEq, Repr

/-- The outcome of an evaluation.  `none`: it does not terminate.
`some (.error e)`: it signals `e`.  `some (.ok v)`: it returns `v`. -/
abbrev Res := ExceptT Signal Option

/-- Signal that VALUE is not what PREDICATE accepts. -/
def wrong {α : Type} (predicate : String) (value : Val) : Res α :=
  throw (.wrongType predicate value)

/-- Everything but `nil` is true. -/
def truthy (v : Val) : Bool := decide (v ≠ .nil)

/-- A Lisp boolean. -/
def ofBool (b : Bool) : Val := if b then .t else .nil

/-- A proper list. -/
def ofList : List Val → Val
  | [] => .nil
  | x :: xs => .cons x (ofList xs)

/-- The meaning of a claim: it terminates, signals nothing and is not
`nil`. -/
def Holds (r : Res Val) : Prop := ∃ v, r = pure v ∧ truthy v = true

end Tuned.Elisp
