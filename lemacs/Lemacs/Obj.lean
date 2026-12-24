import Lemacs.Val
/-! # Heap objects: what an object is, and which values it refers to -/

inductive Op1 | car | cdr | not | consp | symbolp | stringp | integerp | listp | add1 | sub1 | carSafe | cdrSafe
deriving DecidableEq, Repr
inductive Op2 | cons | eq | add | sub | mul | lt | le | gt | ge | numEq | setcar | setcdr | nth | nthcdr | memq | assq | aref | elt
deriving DecidableEq, Repr

/-- Where a new closure takes a captured variable from. -/
inductive Cap | slot (i : Nat) | cap (i : Nat)
deriving DecidableEq, Repr

inductive Instr
  | const (k : Nat) | loc (i : Nat) | setLoc (i : Nat) | cap (i : Nat)
  | locBox (i : Nat) | setLocBox (i : Nat) | capBox (i : Nat) | setCapBox (i : Nat) | box (i : Nat)
  | gref (k : Nat) | gset (k : Nat) | dbind (slot k : Nat) | unbind (n : Nat)
  | pop | dup | slide (n : Nat)
  | jmp (t : Nat) | jnil (t : Nat) | jnn (t : Nat) | jnilKeep (t : Nat) | jnnKeep (t : Nat)
  | clos (k : Nat) (caps : Array Cap)
  | call (n : Nat) | ret
  | op1 (o : Op1) | op2 (o : Op2)
  | pushCatch (t : Nat) | pushCond (t : Nat) | pushUnwind | popHandler | popUnwind
  | resume | halt
  /-- Call the function that is constant `k`, which is not on the stack, with the `n` values on top. -/
  | callK (k n : Nat)
  /-- Undo `n` entries, cut the frame to `cut` slots, and push the values that were in the slots `keep`. -/
  | leave (n cut : Nat) (keep : Array Nat)
  -- Fused instructions.  Each one is proved equal to the sequence it stands for.
  | locOp1 (i : Nat) (o : Op1) | locConst2 (i k : Nat) (o : Op2) | jlocNil (i t : Nat)
  | locLoc2 (i j : Nat) (o : Op2) | storeLoc (i : Nat)
deriving Repr, Inhabited, DecidableEq

/-- Compiled code.  Constant 0 is the argument list, for `func-arity`, help and printing,
or a vector that holds it together with the source: see `Heap.parts`. -/
structure Code where
  is : Array Instr
  ks : Array Val
  req : Nat
  opt : Nat
  rest : Bool
  /-- The compiler's guess that this is worth evaluating with a table.  Nothing relies on it. -/
  hint : Bool := false
deriving Inhabited, DecidableEq

namespace Code
def np (c : Code) : Nat := c.req + c.opt + (if c.rest then 1 else 0)
end Code

/-- A hash table that remembers insertion order: `idx` is an open-addressing index into the
entries.  A removed entry keeps its place with the key `unbound`. -/
structure Tbl where
  test : Nat            -- 0 `eq`, 1 `eql`, 2 `equal`
  keys : Array Val := #[]
  vals : Array Val := #[]
  hs : Array Nat := #[]
  idx : Array Nat := #[]
  live : Nat := 0
  /-- Entries free for reuse, the last one first, as in Emacs: it decides the order of `maphash`. -/
  free : Array Nat := #[]
  /-- Occupied places of `idx`, stale ones included. -/
  fill : Nat := 0
  weak : Val := Val.nil
deriving Inhabited

def hole : Nat := 2 ^ 62

/-- A gap buffer: the text is `pre` followed by `post` reversed, so typing at the gap is a push. -/
structure Buf where
  name : String
  pre : Array Nat := #[]
  post : Array Nat := #[]
  begv : Nat := 0
  /-- Characters hidden after the end of the narrowed part. -/
  hid : Nat := 0
  /-- Markers: twice the position, plus one if text inserted there goes before the marker.  A slot
  that no marker uses holds `hole` or more. -/
  marks : Array Nat := #[]
  modified : Bool := false
  file : Option String := none
  live : Bool := true
  /-- With text properties, edits are noted: position, characters deleted and inserted. -/
  track : Bool := false
  log : Array (Nat × Nat × Nat) := #[]
  /-- How many times the text changed; and since `%changed` was asked last, the first position that
  changed and the number of characters at the end that did not. -/
  tick : Nat := 1
  low : Nat := hole
  tail : Nat := hole
deriving Inhabited

inductive Obj
  | free (next : Nat)
  | cons (car cdr : Val)
  | sym (name : String) (value func plist : Val) (flags : Nat)
  | flo (f : Float)
  /-- `props`: text properties, see `Props.lean`. -/
  | str (s : Array Nat) (props : Val)
  | vec (a : Array Val)
  | record (a : Array Val)
  | clos (c : Code) (caps : Array Val)
  | subr (id : Nat)
  | hash (t : Tbl)
  | buf (b : Buf) (props : Val)
  | marker (buf : Val) (slot : Nat)
deriving Inhabited

namespace Obj

@[inline] def isFree : Obj → Bool | free _ => true | _ => false

/-- `o.child c`: the object `o` refers to the value `c`. -/
def child (o : Obj) (c : Val) : Prop :=
  match o with
  | cons a d => c = a ∨ c = d
  | sym _ v f p _ => c = v ∨ c = f ∨ c = p
  | vec a | record a => c ∈ a
  | clos k caps => c ∈ k.ks ∨ c ∈ caps
  | hash t => c ∈ t.keys ∨ c ∈ t.vals ∨ c = t.weak
  | marker b _ => c = b
  | str _ p | buf _ p => c = p
  | free _ | flo _ | subr _ => False

/-- Collector work for one object, about one unit per reference. -/
def weight : Obj → Nat
  | vec a | record a => a.size
  | clos k caps => k.ks.size + caps.size
  | hash t => 2 * t.keys.size
  | _ => 1

/-- What an allocation is charged: no less than the collector will spend on the object, so that
work done in proportion to the charges gets ahead of the program.  Text counts by its size. -/
def charge : Obj → Nat
  | str s _ => 1 + 1 + s.size / 4
  | o => 1 + o.weight

end Obj
