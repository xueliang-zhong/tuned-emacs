import Lean
import LeanElc.Semantics.Code

namespace LeanElc

/-- Heap object.  Immediate values live in `Val`; everything mutable or
identity-bearing lives here. -/
inductive Obj where
  | cons    (car cdr : Val)
  | str     (bytes : ByteArray) (multibyte : Bool)
  | vec     (elems : Array Val)
  | record  (elems : Array Val)
  | hash    (test : HashTest) (entries : List (Val × Val))
  | bcfn    (code : Code)
  | closure (code : Code) (captured : Array Val)
  | opaqueVal (tag : String)
deriving Repr

abbrev Heap := Array Obj

namespace Heap

def get? (h : Heap) (p : Ptr) : Option Obj := h[p]?

def set? (h : Heap) (p : Ptr) (o : Obj) : Option Heap :=
  if p < h.size then some (h.set! p o) else none

def push (h : Heap) (o : Obj) : Ptr × Heap := (h.size, Array.push h o)

def alloc (h : Heap) (o : Obj) : Ptr × Heap := push h o

def allocMany (h : Heap) (objs : List Obj) : (List Ptr × Heap) :=
  objs.foldl (fun (ps, h) o =>
    let (p, h') := h.alloc o
    (ps ++ [p], h')) ([], h)

end Heap

end LeanElc
