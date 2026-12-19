import Lean
import LeanElc.Semantics.Heap

namespace LeanElc

/-- A bytecode call frame.  `stack` is stored bottom-to-top; the top of stack
is the last element. -/
structure Frame where
  code  : Code
  pc    : Nat
  stack : Array Val := #[]
deriving Repr

/-- Dynamic binding stack entry. -/
inductive SpecEntry where
  | bind      (sym : SymId) (old : Option Val)
  | unwind    (handler : Val)
  | catch     (tag : Val) (target : Nat) (depth : Nat)
  | condition (conds : Val) (target : Nat) (depth : Nat)
deriving Repr

structure SymEntry where
  value        : Option Val := none
  functionCell : Option Val := none
  plist        : List (Val × Val) := []
deriving Repr

/-- Symbol table: interned names plus symbol cells.  `nil` is 0 and `t` is 1. -/
structure SymTable where
  names   : Array String := #[]
  entries : Array SymEntry := #[]
deriving Repr

namespace SymTable

/-- Standard symbols always exist, in a fixed order, so `nil` and `t` have
the fixed ids 0 and 1 and error symbols are available without allocation. -/
def standardNames : List String :=
  [ "nil", "t"
  , "wrong-type-argument", "wrong-number-of-arguments", "void-function"
  , "void-variable", "args-out-of-range", "wrong-length-argument"
  , "arith-error", "error", "arith-error"
  , "number-or-marker-p", "integer-or-marker-p", "listp", "consp"
  , "symbolp", "stringp", "vectorp", "sequencep", "hash-table-p"
  , "characterp", "fixnump", "integerp", "numberp"
  , "excessive-lisp-nesting", "setting-constant"
  ]

def init : SymTable :=
  { names := standardNames.toArray
  , entries := standardNames.toArray.map (fun _ => {}) }

def findName? (st : SymTable) (name : String) : Option SymId :=
  -- linear scan; tables are small in verification runs
  let rec go (i : Nat) : Option SymId :=
    if h : i < st.names.size then
      if st.names[i] == name then some i else go (i + 1)
    else none
  go 0

def intern (st : SymTable) (name : String) : SymId × SymTable :=
  match st.findName? name with
  | some id => (id, st)
  | none =>
      let id := st.names.size
      (id, { names := st.names.push name
             entries := st.entries.push {} })

def name? (st : SymTable) (id : SymId) : Option String := st.names[id]?

def getEntry? (st : SymTable) (id : SymId) : Option SymEntry := st.entries[id]?

def setEntry (st : SymTable) (id : SymId) (e : SymEntry) : SymTable :=
  if id < st.entries.size then
    { st with entries := st.entries.set! id e }
  else st

def getValue? (st : SymTable) (id : SymId) : Option (Option Val) :=
  match st.getEntry? id with
  | some e => some e.value
  | none => none

def setValue (st : SymTable) (id : SymId) (v : Option Val) : SymTable :=
  match st.getEntry? id with
  | some e => st.setEntry id { e with value := v }
  | none => st

def getFunctionCell? (st : SymTable) (id : SymId) : Option (Option Val) :=
  match st.getEntry? id with
  | some e => some e.functionCell
  | none => none

def setFunctionCell (st : SymTable) (id : SymId) (v : Option Val) : SymTable :=
  match st.getEntry? id with
  | some e => st.setEntry id { e with functionCell := v }
  | none => st

end SymTable

/-- Machine state.  `frames` is a stack with the current frame at the head.
`specpdl` is a stack with the most recent entry at the head. -/
structure State where
  heap      : Heap := #[]
  syms      : SymTable := SymTable.init
  frames    : List Frame := []
  specpdl   : List SpecEntry := []
  evalDepth : Nat := 0
deriving Repr

/-- Emacs' default `max-lisp-eval-depth`. -/
def defaultMaxEvalDepth : Nat := 1600

end LeanElc
