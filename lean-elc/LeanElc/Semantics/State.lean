import Lean
import LeanElc.Semantics.Heap

namespace LeanElc

/-- A non-local exit event in flight. -/
inductive ExitKind where
  | signal (sym data : Val)
  | throw  (tag val : Val)
deriving Repr

/-- Execution mode of the abstract machine.  `unwind` and `unbind` are
processed one specpdl entry at a time; a cleanup thunk is called as a
temporary frame whose return resumes the saved mode. -/
inductive ExecMode where
  | run
  | unwind (ev : ExitKind)
  | unbind (remaining : Nat)
deriving Repr

/-- A bytecode call frame.  `stack` is stored bottom-to-top; the top of stack
is the last element. -/
structure Frame where
  code    : Code
  pc      : Nat
  stack   : Array Val := #[]
  frameId : Nat := 0
  /-- specpdl length when this frame was entered -/
  specBase : Nat := 0
  /-- true for a cleanup thunk called by unwinding/unbind -/
  cleanup : Bool := false
  /-- mode to restore when a cleanup frame returns -/
  pausedMode : ExecMode := .run
deriving Repr

/-- Dynamic binding stack entry. -/
inductive SpecEntry where
  | bind      (sym : SymId) (old : Option Val)
  | unwind    (handler : Val)
  | catch     (tag : Val) (target : Nat) (depth : Nat) (frameId : Nat := 0)
  | condition (conds : Val) (target : Nat) (depth : Nat) (frameId : Nat := 0)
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
  , "excessive-lisp-nesting", "setting-constant", "invalid-function"
  , "unbound-variable", "void-variable", "wrong-number-of-arguments"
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
  heap         : Heap := #[]
  syms         : SymTable := SymTable.init
  frames       : List Frame := []
  specpdl      : List SpecEntry := []
  evalDepth    : Nat := 0
  mode         : ExecMode := .run
  nextFrameId  : Nat := 1
deriving Repr

/-- Emacs' default `max-lisp-eval-depth`. -/
def defaultMaxEvalDepth : Nat := 1600

namespace State

/-- Intern `name` if needed and return its value together with the updated
state. -/
def ensureSymbol (σ : State) (name : String) : Val × State :=
  let (id, syms') := σ.syms.intern name
  (.sym id, { σ with syms := syms' })

/-- Allocate a fresh cons list on the heap. -/
def allocList (σ : State) (xs : List Val) : Val × State :=
  let rec go (xs : List Val) (tail : Val) (h : Heap) : Val × Heap :=
    match xs with
    | [] => (tail, h)
    | x :: rest =>
        let (tail', h') := go rest tail h
        let (p, h'') := h'.alloc (.cons x tail')
        (.ref p, h'')
  let (v, h') := go xs .nil σ.heap
  (v, { σ with heap := h' })

end State

end LeanElc
