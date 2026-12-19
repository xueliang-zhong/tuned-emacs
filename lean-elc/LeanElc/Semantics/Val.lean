import Lean

namespace LeanElc

instance : Repr ByteArray where
  reprPrec bs _ := repr (bs.toList.map (fun b => b.toNat))

/-- Pointer into the functional heap. -/
abbrev Ptr := Nat

/-- Interned symbol identifier.  `0` is `nil`, `1` is `t`. -/
abbrev SymId := Nat

/-- A Lisp value.  Integers are unified as mathematical `Int`; floats keep
their bit pattern and are only compared bitwise in phase one. -/
inductive Val where
  | int   (n : Int)
  | float (bits : UInt64)
  | sym   (s : SymId)
  | ref   (p : Ptr)
deriving DecidableEq, Repr, Inhabited

namespace Val

/-- The canonical `nil` symbol. -/
def nil : Val := .sym 0

/-- The canonical `t` symbol. -/
def t : Val := .sym 1

@[inline] def isNil : Val → Bool
  | .sym 0 => true
  | _      => false

@[inline] def isTruthy (v : Val) : Bool := !isNil v

def isSymbol : Val → Bool
  | .sym _ => true
  | _ => false

def isConsRef : Heap → Val → Bool := fun _ _ => false -- replaced in Heap.lean

end Val

/-- Number of bits in an Emacs fixnum on the target platform. -/
def fixnumBits : Nat := 62

/-- Inclusive-exclusive bounds of fixnums: `[-2^(b-1), 2^(b-1))`. -/
def fixnumMin : Int := -((1 : Int) <<< (fixnumBits - 1))
def fixnumMax : Int := (1 : Int) <<< (fixnumBits - 1)

def isFixnum (n : Int) : Bool := decide (fixnumMin ≤ n ∧ n < fixnumMax)

/-- Test used by Emacs hash tables. -/
inductive HashTest where
  | eq
  | eql
  | equal
deriving DecidableEq, Repr, Inhabited

end LeanElc
