/-
# The values and the outcomes of Emacs Lisp

Lisp is untyped, so there is one type of values, and `nil` is one of them: the symbol, false and
the empty list at once.  An evaluation can end in a value, signal an error or
not end; `Res` keeps the three apart, so that a claim can say which of them
does not happen.

Every value of Emacs is in `Val`, so that "for all values" means what it says.
Those we do not look into are an `object`: their kind is known, what is inside
is not.  Where Emacs would look inside, the outcome is `outside`.

Two objects are the same here when they are `equal`.  Identity (`eq`) is known
only for symbols and small integers, and the generator refuses it elsewhere.
Not in the model: circular and changed structure, and text properties.
-/

namespace Cover

/-- What is known of an object that the model does not look into. -/
inductive Kind where
  | float
  | marker
  /-- Anything `aref` takes that is no string: a vector, a record, ... -/
  | array
  /-- A string with a character that Unicode has not, such as a raw byte. -/
  | rawString
  /-- A symbol that is not interned: its name does not identify it. -/
  | uninterned
  /-- A buffer.  Which ones are alive is part of the state. -/
  | buffer
  | window
  | process
  /-- A hash table, a timer, a frame, ... -/
  | other
  deriving DecidableEq, Repr

/-- A value of Emacs Lisp. -/
inductive Val where
  | int (i : Int)
  | sym (name : String)
  | str (s : String)
  | cons (car cdr : Val)
  | object (kind : Kind) (id : Nat)
  /-- A function written in place, with the list of what it captured. -/
  | closure (name : String) (captured : Val)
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
  /-- `(args-out-of-range DATA...)`, with the data as a list -/
  | outOfRange (data : Val)
  /-- Not a signal of Emacs: the model does not know what happens.  A proof
  that a function returns therefore also shows that this is not reached. -/
  | outside
  /-- `(void-variable NAME)` -/
  | void (name : String)
  /-- `(error "Selecting deleted buffer")` -/
  | deletedBuffer
  /-- What `signal`, `error` or `user-error` raises on purpose. -/
  | raised (name : String) (data : Val)
  /-- `(throw TAG VALUE)` -/
  | thrown (tag value : Val)
  /-- Whatever a function signals that the model does not know. -/
  | foreign (function : String) (data : Val)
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

/-- The function ends, signals nothing, and what it returns satisfies `post`.
This is what covering a function means: an endless loop, a signal and a value
outside the model all fail it. -/
def Runs (r : Res Val) (post : Val → Prop) : Prop :=
  ∃ v, r = pure v ∧ post v

end Cover
