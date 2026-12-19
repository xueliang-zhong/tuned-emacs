import LeanElc.Semantics.Outcome
import LeanElc.Semantics.Unwind

namespace LeanElc

/-- Which part of the primitive contract the model supports. -/
inductive PrimTier where
  | modeled
  | specOnly
  | opaque
deriving DecidableEq, Repr, Inhabited

/-- A primitive implementation returns value / signal / throw / stuck. -/
abbrev PrimFn := State → List Val → PrimOutcome

structure PrimEntry where
  name    : String
  minArgs : Nat
  maxArgs : Option Nat
  tier    : PrimTier
  pure    : Bool
  impl    : PrimFn

namespace Prim

def value (v : Val) (σ : State) : PrimOutcome := .value v σ

def makeSignal (σ : State) (symName : String) (dataArgs : List Val) : PrimOutcome :=
  let (symVal, σ1) := σ.ensureSymbol symName
  let (dataVal, σ2) := σ1.allocList dataArgs
  .signal symVal dataVal σ2

def wrongType (σ : State) (pred : String) (v : Val) : PrimOutcome :=
  let (predVal, σ1) := σ.ensureSymbol pred
  makeSignal σ1 "wrong-type-argument" [predVal, v]

def argsOutOfRange (σ : State) (arr idx : Val) : PrimOutcome :=
  makeSignal σ "args-out-of-range" [arr, idx]

def voidVariable (σ : State) (sym : Val) : PrimOutcome :=
  makeSignal σ "void-variable" [sym]

def voidFunction (σ : State) (fn : Val) : PrimOutcome :=
  makeSignal σ "void-function" [fn]

def invalidFunction (σ : State) (fn : Val) : PrimOutcome :=
  makeSignal σ "invalid-function" [fn]

def wrongNumberArgs (σ : State) (fn : Val) (nargs : Nat) : PrimOutcome :=
  makeSignal σ "wrong-number-of-arguments" [fn, .int (Int.ofNat nargs)]

def arithError (σ : State) : PrimOutcome :=
  makeSignal σ "arith-error" []

/-! ## Basic value predicates and accessors -/

def getObj? (σ : State) (v : Val) : Option Obj :=
  match v with
  | .ref p => σ.heap[p]?
  | _ => none

def isCons (σ : State) (v : Val) : Bool :=
  match getObj? σ v with
  | some (.cons _ _) => true
  | _ => false

def isString (σ : State) (v : Val) : Bool :=
  match getObj? σ v with
  | some (.str _ _) => true
  | _ => false

def isVector (σ : State) (v : Val) : Bool :=
  match getObj? σ v with
  | some (.vec _) => true
  | _ => false

def isList (σ : State) (v : Val) : Bool :=
  v.isNil || isCons σ v

def primCar (σ : State) (args : List Val) : PrimOutcome :=
  match args with
  | [v] =>
      if v.isNil then value .nil σ
      else match getObj? σ v with
        | some (.cons car _) => value car σ
        | _ => wrongType σ "listp" v
  | _ => .stuck (.unmodeledPrimitive "car")

def primCdr (σ : State) (args : List Val) : PrimOutcome :=
  match args with
  | [v] =>
      if v.isNil then value .nil σ
      else match getObj? σ v with
        | some (.cons _ cdr) => value cdr σ
        | _ => wrongType σ "listp" v
  | _ => .stuck (.unmodeledPrimitive "cdr")

def primCarSafe (σ : State) (args : List Val) : PrimOutcome :=
  match args with
  | [v] => match getObj? σ v with
      | some (.cons car _) => value car σ
      | _ => value .nil σ
  | _ => .stuck (.unmodeledPrimitive "car-safe")

def primCdrSafe (σ : State) (args : List Val) : PrimOutcome :=
  match args with
  | [v] => match getObj? σ v with
      | some (.cons _ cdr) => value cdr σ
      | _ => value .nil σ
  | _ => .stuck (.unmodeledPrimitive "cdr-safe")

def primCons (σ : State) (args : List Val) : PrimOutcome :=
  match args with
  | [a, b] =>
      let (p, h') := σ.heap.alloc (.cons a b)
      value (.ref p) { σ with heap := h' }
  | _ => .stuck (.unmodeledPrimitive "cons")

def primList (σ : State) (args : List Val) : PrimOutcome :=
  let (v, σ') := σ.allocList args
  value v σ'

def primEq (σ : State) (args : List Val) : PrimOutcome :=
  match args with
  | [a, b] => value (if valEq a b then .t else .nil) σ
  | _ => .stuck (.unmodeledPrimitive "eq")

def primEql (σ : State) (args : List Val) : PrimOutcome :=
  match args with
  | [a, b] =>
      let eq := match a, b with
        | .int x, .int y => x == y
        | .float x, .float y => x == y
        | .sym x, .sym y => x == y
        | .ref x, .ref y => x == y
        | _, _ => false
      value (if eq then .t else .nil) σ
  | _ => .stuck (.unmodeledPrimitive "eql")

partial def valEqual (h : Heap) (fuel : Nat) (a b : Val) : Bool :=
  match fuel with
  | 0 => false
  | fuel + 1 =>
      match a, b with
      | .int x, .int y => x == y
      | .float x, .float y => x == y
      | .sym x, .sym y => x == y
      | .ref p, .ref q =>
          if p == q then true
          else
            match h[p]?, h[q]? with
            | some (.cons a1 b1), some (.cons a2 b2) =>
                if a1 == a2 && b1 == b2 then
                  valEqual h fuel a1 a2 && valEqual h fuel b1 b2
                else
                  valEqual h fuel a1 a2 && valEqual h fuel b1 b2
            | some (.str x1 m1), some (.str x2 m2) => m1 == m2 && x1.data == x2.data
            | some (.vec x1), some (.vec x2) =>
                x1.size == x2.size &&
                  (List.range x1.size).all (fun i =>
                    valEqual h fuel (x1[i]!) (x2[i]!))
            | some (.record x1), some (.record x2) =>
                x1.size == x2.size &&
                  (List.range x1.size).all (fun i =>
                    valEqual h fuel (x1[i]!) (x2[i]!))
            | _, _ => false
      | _, _ => false

def primEqual (σ : State) (args : List Val) : PrimOutcome :=
  match args with
  | [a, b] => value (if valEqual σ.heap 100000 a b then .t else .nil) σ
  | _ => .stuck (.unmodeledPrimitive "equal")

def primNot (σ : State) (args : List Val) : PrimOutcome :=
  match args with
  | [v] => value (if v.isNil then .t else .nil) σ
  | _ => .stuck (.unmodeledPrimitive "not")

def primConsp (σ : State) (args : List Val) : PrimOutcome :=
  match args with
  | [v] => value (if isCons σ v then .t else .nil) σ
  | _ => .stuck (.unmodeledPrimitive "consp")

def primListp (σ : State) (args : List Val) : PrimOutcome :=
  match args with
  | [v] => value (if isList σ v then .t else .nil) σ
  | _ => .stuck (.unmodeledPrimitive "listp")

def primSymbolp (σ : State) (args : List Val) : PrimOutcome :=
  match args with
  | [v] => value (if v.isSymbol then .t else .nil) σ
  | _ => .stuck (.unmodeledPrimitive "symbolp")

def primStringp (σ : State) (args : List Val) : PrimOutcome :=
  match args with
  | [v] => value (if isString σ v then .t else .nil) σ
  | _ => .stuck (.unmodeledPrimitive "stringp")

def primIntegerp (σ : State) (args : List Val) : PrimOutcome :=
  match args with
  | [.int _] => value .t σ
  | [_] => value .nil σ
  | _ => .stuck (.unmodeledPrimitive "integerp")

def primNumberp (σ : State) (args : List Val) : PrimOutcome :=
  match args with
  | [.int _] | [.float _] => value .t σ
  | [_] => value .nil σ
  | _ => .stuck (.unmodeledPrimitive "numberp")

def primNull (σ : State) (args : List Val) : PrimOutcome :=
  match args with
  | [v] => value (if v.isNil then .t else .nil) σ
  | _ => .stuck (.unmodeledPrimitive "null")

/-! ## List operations -/

def primLength (σ : State) (args : List Val) : PrimOutcome :=
  match args with
  | [v] =>
      if v.isNil then value (.int 0) σ
      else match getObj? σ v with
        | some (.cons _ _) =>
            match listElems? σ.heap v with
            | some xs => value (.int (Int.ofNat xs.length)) σ
            | none => wrongType σ "listp" v
        | some (.str bytes multibyte) =>
            let n := if multibyte then
              bytes.data.foldl (fun acc b => if (b &&& 0xC0) == 0x80 then acc else acc + 1) 0
            else bytes.size
            value (.int (Int.ofNat n)) σ
        | some (.vec xs) => value (.int (Int.ofNat xs.size)) σ
        | some (.record xs) => value (.int (Int.ofNat xs.size)) σ
        | _ => wrongType σ "sequencep" v
  | _ => .stuck (.unmodeledPrimitive "length")

def primNth (σ : State) (args : List Val) : PrimOutcome :=
  match args with
  | [.int n, list] =>
      if n < 0 then value .nil σ
      else
        let rec go (fuel : Nat) (k : Nat) (cur : Val) : PrimOutcome :=
          match fuel with
          | 0 => wrongType σ "listp" cur
          | fuel + 1 =>
              if k == 0 then
                match cur with
                | .sym 0 => value .nil σ
                | .ref p => match σ.heap[p]? with
                    | some (.cons a _) => value a σ
                    | _ => wrongType σ "listp" cur
                | _ => wrongType σ "listp" cur
              else
                match cur with
                | .sym 0 => value .nil σ
                | .ref p => match σ.heap[p]? with
                    | some (.cons _ d) => go fuel (k - 1) d
                    | _ => wrongType σ "listp" cur
                | _ => wrongType σ "listp" cur
        go 1000000 n.toNat list
  | [n, _] => wrongType σ "integerp" n
  | _ => .stuck (.unmodeledPrimitive "nth")

def primNthcdr (σ : State) (args : List Val) : PrimOutcome :=
  match args with
  | [.int n, list] =>
      if n < 0 then value list σ
      else
        let rec go (fuel : Nat) (k : Nat) (cur : Val) : PrimOutcome :=
          match fuel with
          | 0 => wrongType σ "listp" cur
          | fuel + 1 =>
              if k == 0 then value cur σ
              else
                match cur with
                | .sym 0 => value .nil σ
                | .ref p => match σ.heap[p]? with
                    | some (.cons _ d) => go fuel (k - 1) d
                    | _ => wrongType σ "listp" cur
                | _ => wrongType σ "listp" cur
        go 1000000 n.toNat list
  | [n, _] => wrongType σ "integerp" n
  | _ => .stuck (.unmodeledPrimitive "nthcdr")

def primMemq (σ : State) (args : List Val) : PrimOutcome :=
  match args with
  | [elt, list] =>
      let rec go (fuel : Nat) (cur : Val) : PrimOutcome :=
        match fuel with
        | 0 => wrongType σ "listp" cur
        | fuel + 1 =>
            match cur with
            | .sym 0 => value .nil σ
            | .ref p => match σ.heap[p]? with
                | some (.cons a d) => if valEq a elt then value cur σ else go fuel d
                | _ => wrongType σ "listp" list
            | _ => wrongType σ "listp" list
      go 1000000 list
  | _ => .stuck (.unmodeledPrimitive "memq")

def primMember (σ : State) (args : List Val) : PrimOutcome :=
  match args with
  | [elt, list] =>
      let rec go (fuel : Nat) (cur : Val) : PrimOutcome :=
        match fuel with
        | 0 => wrongType σ "listp" cur
        | fuel + 1 =>
            match cur with
            | .sym 0 => value .nil σ
            | .ref p => match σ.heap[p]? with
                | some (.cons a d) =>
                    if valEqual σ.heap 100000 a elt then value cur σ else go fuel d
                | _ => wrongType σ "listp" list
            | _ => wrongType σ "listp" list
      go 1000000 list
  | _ => .stuck (.unmodeledPrimitive "member")

def primAssq (σ : State) (args : List Val) : PrimOutcome :=
  match args with
  | [key, list] =>
      let rec go (fuel : Nat) (cur : Val) : PrimOutcome :=
        match fuel with
        | 0 => wrongType σ "listp" cur
        | fuel + 1 =>
            match cur with
            | .sym 0 => value .nil σ
            | .ref p => match σ.heap[p]? with
                | some (.cons a d) =>
                    match getObj? σ a with
                    | some (.cons k _) => if valEq k key then value a σ else go fuel d
                    | _ => wrongType σ "listp" a
                | _ => wrongType σ "listp" list
            | _ => wrongType σ "listp" list
      go 1000000 list
  | _ => .stuck (.unmodeledPrimitive "assq")

def primStringEq (σ : State) (args : List Val) : PrimOutcome :=
  match args with
  | [a, b] => match getObj? σ a, getObj? σ b with
      | some (.str x _), some (.str y _) =>
          value (if x.data == y.data then .t else .nil) σ
      | some (.str _ _), _ => wrongType σ "stringp" b
      | _, _ => wrongType σ "stringp" a
  | _ => .stuck (.unmodeledPrimitive "string=")

def primStringLt (σ : State) (args : List Val) : PrimOutcome :=
  match args with
  | [a, b] => match getObj? σ a, getObj? σ b with
      | some (.str x _), some (.str y _) =>
          let xs := x.data.toList
          let ys := y.data.toList
          let rec cmp : List UInt8 → List UInt8 → Ordering
            | [], [] => .eq
            | [], _ :: _ => .lt
            | _ :: _, [] => .gt
            | u :: us, v :: vs => if u < v then .lt else if u > v then .gt else cmp us vs
          value (if cmp xs ys == .lt then .t else .nil) σ
      | some (.str _ _), _ => wrongType σ "stringp" b
      | _, _ => wrongType σ "stringp" a
  | _ => .stuck (.unmodeledPrimitive "string<")

/-! ## Array/vector/string access -/

def primAref (σ : State) (args : List Val) : PrimOutcome :=
  match args with
  | [arr, .int idx] =>
      match getObj? σ arr with
      | some (.vec xs) =>
          if 0 ≤ idx && idx.toNat < xs.size then value xs[idx.toNat]! σ
          else argsOutOfRange σ arr (.int idx)
      | some (.record xs) =>
          if 0 ≤ idx && idx.toNat < xs.size then value xs[idx.toNat]! σ
          else argsOutOfRange σ arr (.int idx)
      | some (.str bs _) =>
          if 0 ≤ idx && idx.toNat < bs.size then value (.int (Int.ofNat (bs.data[idx.toNat]!).toNat)) σ
          else argsOutOfRange σ arr (.int idx)
      | _ => wrongType σ "arrayp" arr
  | [_, idx] => wrongType σ "integerp" idx
  | _ => .stuck (.unmodeledPrimitive "aref")

def primElt (σ : State) (args : List Val) : PrimOutcome :=
  match args with
  | [seq, idx@(.int _)] =>
      if seq.isNil then
        match idx with
        | .int n => if n == 0 then value .nil σ else argsOutOfRange σ seq idx
        | _ => .stuck (.unmodeledPrimitive "elt")
      else match getObj? σ seq with
      | some (.cons _ _) => primNth σ [idx, seq]
      | some (.vec _) | some (.record _) | some (.str _ _) => primAref σ [seq, idx]
      | _ => wrongType σ "sequencep" seq
  | [_, idx] => wrongType σ "integerp" idx
  | _ => .stuck (.unmodeledPrimitive "elt")

def primAset (σ : State) (args : List Val) : PrimOutcome :=
  match args with
  | [arr, .int idx, v] =>
      match getObj? σ arr with
      | some (.vec xs) =>
          if 0 ≤ idx && idx.toNat < xs.size then
            match arr with
            | .ref p =>
                match σ.heap.set? p (.vec (xs.set! idx.toNat v)) with
                | some h' => value v { σ with heap := h' }
                | none => .stuck (.badPointer p)
            | _ => .stuck (.badObject "aset")
          else argsOutOfRange σ arr (.int idx)
      | some (.str bs _) =>
          if 0 ≤ idx && idx.toNat < bs.size then
            match v with
            | .int c =>
                if 0 ≤ c && c.toNat < 256 then
                  match arr with
                  | .ref p =>
                      match σ.heap.set? p (.str (bs.set! idx.toNat (UInt8.ofNat c.toNat)) false) with
                      | some h' => value v { σ with heap := h' }
                      | none => .stuck (.badPointer p)
                  | _ => .stuck (.badObject "aset")
                else argsOutOfRange σ arr v
            | _ => wrongType σ "integerp" v
          else argsOutOfRange σ arr (.int idx)
      | _ => wrongType σ "arrayp" arr
  | [_, idx, _] => wrongType σ "integerp" idx
  | _ => .stuck (.unmodeledPrimitive "aset")

def primSetcar (σ : State) (args : List Val) : PrimOutcome :=
  match args with
  | [cell, v] => match cell, getObj? σ cell with
      | .ref p, some (.cons _ cdr) =>
          match σ.heap.set? p (.cons v cdr) with
          | some h' => value v { σ with heap := h' }
          | none => .stuck (.badPointer p)
      | _, _ => wrongType σ "consp" cell
  | _ => .stuck (.unmodeledPrimitive "setcar")

def primSetcdr (σ : State) (args : List Val) : PrimOutcome :=
  match args with
  | [cell, v] => match cell, getObj? σ cell with
      | .ref p, some (.cons car _) =>
          match σ.heap.set? p (.cons car v) with
          | some h' => value v { σ with heap := h' }
          | none => .stuck (.badPointer p)
      | _, _ => wrongType σ "consp" cell
  | _ => .stuck (.unmodeledPrimitive "setcdr")

/-! ## Dynamic/global symbol operations -/

def primSymbolValue (σ : State) (args : List Val) : PrimOutcome :=
  match args with
  | [.sym id] => match σ.syms.getValue? id with
      | some (some v) => value v σ
      | _ => voidVariable σ (.sym id)
  | [s] => wrongType σ "symbolp" s
  | _ => .stuck (.unmodeledPrimitive "symbol-value")

def primSymbolFunction (σ : State) (args : List Val) : PrimOutcome :=
  match args with
  | [.sym id] => match σ.syms.getFunctionCell? id with
      | some (some v) => value v σ
      | _ => voidFunction σ (.sym id)
  | [s] => wrongType σ "symbolp" s
  | _ => .stuck (.unmodeledPrimitive "symbol-function")

def primSet (σ : State) (args : List Val) : PrimOutcome :=
  match args with
  | [.sym id, v] => value v { σ with syms := σ.syms.setValue id (some v) }
  | [s, _] => wrongType σ "symbolp" s
  | _ => .stuck (.unmodeledPrimitive "set")

def primFset (σ : State) (args : List Val) : PrimOutcome :=
  match args with
  | [.sym id, v] => value v { σ with syms := σ.syms.setFunctionCell id (some v) }
  | [s, _] => wrongType σ "symbolp" s
  | _ => .stuck (.unmodeledPrimitive "fset")

def primGet (σ : State) (args : List Val) : PrimOutcome :=
  match args with
  | [.sym id, prop] =>
      match σ.syms.getEntry? id with
      | some e => match e.plist.find? (fun (k, _) => valEq k prop) with
          | some (_, v) => value v σ
          | none => value .nil σ
      | none => value .nil σ
  | [s, _] => wrongType σ "symbolp" s
  | _ => .stuck (.unmodeledPrimitive "get")

def primPut (σ : State) (args : List Val) : PrimOutcome :=
  match args with
  | [.sym id, prop, v] =>
      match σ.syms.getEntry? id with
      | some e =>
          let pl := e.plist.filter (fun (k, _) => !valEq k prop)
          value v { σ with syms := σ.syms.setEntry id { e with plist := pl ++ [(prop, v)] } }
      | none => value v σ
  | [s, _, _] => wrongType σ "symbolp" s
  | _ => .stuck (.unmodeledPrimitive "put")

/-! ## Sequence construction and string operations -/

def consListOnto (h : Heap) (xs : List Val) (tail : Val) : Val × Heap :=
  let rec go (xs : List Val) (t : Val) (h : Heap) : Val × Heap :=
    match xs with
    | [] => (t, h)
    | x :: rest =>
        let (t', h') := go rest t h
        let (p, h'') := h'.alloc (.cons x t')
        (.ref p, h'')
  go xs tail h

def primAppend (σ : State) (args : List Val) : PrimOutcome :=
  match args.reverse with
  | [] => value .nil σ
  | last :: prefixes =>
      let rec go (pref : List Val) (tail : Val) (h : Heap) : PrimOutcome :=
        match pref with
        | [] => value tail { σ with heap := h }
        | arg :: rest =>
            match listElems? h arg with
            | none => wrongType { σ with heap := h } "listp" arg
            | some xs =>
                let (tail', h') := consListOnto h xs tail
                go rest tail' h'
      go prefixes last σ.heap

def primReverse (σ : State) (args : List Val) : PrimOutcome :=
  match args with
  | [l] =>
      match listElems? σ.heap l with
      | none => wrongType σ "listp" l
      | some xs =>
          let (v, h') := consListOnto σ.heap xs.reverse .nil
          value v { σ with heap := h' }
  | _ => .stuck (.unmodeledPrimitive "reverse")

def primNreverse (σ : State) (args : List Val) : PrimOutcome :=
  match args with
  | [l] =>
      if l.isNil then value .nil σ
      else
        let rec go (fuel : Nat) (cur : Val) (prev : Val) (h : Heap) : PrimOutcome :=
          match fuel with
          | 0 => .stuck (.badObject "nreverse cycle")
          | fuel + 1 =>
              match cur with
              | .sym 0 => value prev { σ with heap := h }
              | .ref p =>
                  match h[p]? with
                  | some (.cons a d) =>
                      match h.set? p (.cons a prev) with
                      | some h' => go fuel d (.ref p) h'
                      | none => .stuck (.badPointer p)
                  | _ => wrongType { σ with heap := h } "listp" l
              | _ => wrongType { σ with heap := h } "listp" l
        go 1000000 l .nil σ.heap
  | _ => .stuck (.unmodeledPrimitive "nreverse")

def nconcTwo (σ : State) (l1 l2 : Val) : PrimOutcome :=
  if l1.isNil then value l2 σ
  else
    let rec findLast (fuel : Nat) (cur : Val) (h : Heap) : PrimOutcome :=
      match fuel with
      | 0 => .stuck (.badObject "nconc cycle")
      | fuel + 1 =>
          match cur with
          | .ref p =>
              match h[p]? with
              | some (.cons a d) =>
                  if d.isNil then
                    match h.set? p (.cons a l2) with
                    | some h' => value l1 { σ with heap := h' }
                    | none => .stuck (.badPointer p)
                  else
                    match d with
                    | .ref _ => findLast fuel d h
                    | .sym 0 => value l1 { σ with heap := h }
                    | _ => wrongType { σ with heap := h } "listp" l1
              | _ => wrongType { σ with heap := h } "listp" l1
          | _ => wrongType { σ with heap := h } "listp" l1
    findLast 1000000 l1 σ.heap

def primNconc (σ : State) (args : List Val) : PrimOutcome :=
  match args with
  | [] => value .nil σ
  | [l] => value l σ
  | l :: rest =>
      let rec go (acc : Val) (rs : List Val) (σ : State) : PrimOutcome :=
        match rs with
        | [] => value acc σ
        | x :: xs =>
            match nconcTwo σ acc x with
            | .value v σ' => go v xs σ'
            | other => other
      go l rest σ

def concatBytes (σ : State) (args : List Val) : Except String (ByteArray × Bool) := do
  let mut bytes : List UInt8 := []
  let mut mb := false
  for a in args do
    match getObj? σ a with
    | some (.str bs m) =>
        bytes := bytes ++ bs.toList
        if m then mb := true
    | _ => throw "concat: non-string argument"
  pure (ByteArray.mk bytes.toArray, mb)

def primConcat (σ : State) (args : List Val) : PrimOutcome :=
  if args.isEmpty then
    let (p, h') := σ.heap.alloc (.str (ByteArray.mk #[]) false)
    value (.ref p) { σ with heap := h' }
  else
    match concatBytes σ args with
    | .ok (bs, mb) =>
        let (p, h') := σ.heap.alloc (.str bs mb)
        value (.ref p) { σ with heap := h' }
    | .error _ =>
        let allVecs := args.all (fun a => match getObj? σ a with
          | some (.vec _) => true | _ => false)
        if allVecs then
          let elems := args.foldl (fun acc a => match getObj? σ a with
            | some (.vec xs) => acc ++ xs.toList | _ => acc) []
          let (p, h') := σ.heap.alloc (.vec elems.toArray)
          value (.ref p) { σ with heap := h' }
        else
          match args with
          | a :: _ => wrongType σ "sequencep" a
          | [] => value .nil σ

def stringCharOffsets (bs : ByteArray) : Array Nat :=
  let rec go (i : Nat) (acc : Array Nat) : Array Nat :=
    if i < bs.size then
      let b := bs.data[i]!.toNat
      if (b &&& 0xC0) == 0x80 then go (i+1) acc
      else go (i+1) (acc.push i)
    else acc.push bs.size
  go 0 #[]

def primSubstring3 (σ : State) (s : Val) (start : Int) (stopVal : Val) : PrimOutcome :=
  match getObj? σ s with
  | some (.str bs mb) =>
      let lenVal : Int :=
        if mb then Int.ofNat ((stringCharOffsets bs).size - 1)
        else Int.ofNat bs.size
      let start' := if start < 0 then lenVal + start else start
      let end' := match stopVal with
        | .nil => lenVal
        | .int e => if e < 0 then lenVal + e else e
        | _ => -1
      if start' < 0 || end' < start' || end' > lenVal then
        makeSignal σ "args-out-of-range" [s, .int start, stopVal]
      else
        let bstart : Nat :=
          if mb then (stringCharOffsets bs)[start'.toNat]! else start'.toNat
        let bend : Nat :=
          if mb then (stringCharOffsets bs)[end'.toNat]! else end'.toNat
        let slice := bs.data.extract bstart bend
        let (p, h') := σ.heap.alloc (.str (ByteArray.mk slice) mb)
        value (.ref p) { σ with heap := h' }
  | _ => wrongType σ "stringp" s

def primSubstring (σ : State) (args : List Val) : PrimOutcome :=
  match args with
  | [s, .int start] => primSubstring3 σ s start .nil
  | [s, .int start, stopVal] => primSubstring3 σ s start stopVal
  | [_, bad, _] =>
      match bad with
      | .int _ => .stuck (.unmodeledPrimitive "substring")
      | _ => wrongType σ "integerp" bad
  | _ => .stuck (.unmodeledPrimitive "substring")

/-! ## Closures, throw/signal, errors -/

def primMakeClosure (σ : State) (args : List Val) : PrimOutcome :=
  match args with
  | .ref p :: env =>
      match σ.heap[p]? with
      | some (.bcfn code) =>
          let (q, h') := σ.heap.alloc (.closure code env.toArray)
          value (.ref q) { σ with heap := h' }
      | _ => invalidFunction σ (.ref p)
  | proto :: _ => invalidFunction σ proto
  | [] => wrongType σ "listp" .nil

def primThrow (σ : State) (args : List Val) : PrimOutcome :=
  match args with
  | [tag, v] => .throw tag v σ
  | _ => .stuck (.unmodeledPrimitive "throw")

def primSignalPrim (σ : State) (args : List Val) : PrimOutcome :=
  match args with
  | [sym, data] => .signal sym data σ
  | _ => .stuck (.unmodeledPrimitive "signal")

def primError (σ : State) (args : List Val) : PrimOutcome :=
  match args with
  | [s] =>
      match s with
      | .ref p => match σ.heap[p]? with
          | some (.str _ _) => makeSignal σ "error" [s]
          | _ => makeSignal σ "error" args
      | _ => makeSignal σ "error" args
  | _ => makeSignal σ "error" args

/-! ## Arithmetic primitives (variadic calls) -/

def intVal? : Val → Option Int
  | .int n => some n
  | _ => none

def primPlus (σ : State) (args : List Val) : PrimOutcome :=
  let rec go (acc : Int) : List Val → PrimOutcome
    | [] => value (.int acc) σ
    | .int n :: rest => go (acc + n) rest
    | v :: rest => if rest.length ≥ 0 then
        match v with
        | .float _ => .stuck (.unmodeledPrimitive "+ (float)")
        | _ => wrongType σ "number-or-marker-p" v
      else wrongType σ "number-or-marker-p" v
  match args with
  | [] => value (.int 0) σ
  | _ => go 0 args

def primDiff (σ : State) (args : List Val) : PrimOutcome :=
  match args with
  | [] => wrongType σ "wrong-number-of-arguments" .nil
  | [a] => match a with
      | .int n => value (.int (-n)) σ
      | .float _ => .stuck (.unmodeledPrimitive "- (float)")
      | _ => wrongType σ "number-or-marker-p" a
  | .int a :: rest =>
      let rec go (acc : Int) : List Val → PrimOutcome
        | [] => value (.int acc) σ
        | .int n :: xs => go (acc - n) xs
        | .float _ :: _ => .stuck (.unmodeledPrimitive "- (float)")
        | v :: _ => wrongType σ "number-or-marker-p" v
      go a rest
  | .float _ :: _ => .stuck (.unmodeledPrimitive "- (float)")
  | v :: _ => wrongType σ "number-or-marker-p" v

def primMult (σ : State) (args : List Val) : PrimOutcome :=
  let rec go (acc : Int) : List Val → PrimOutcome
    | [] => value (.int acc) σ
    | .int n :: rest => go (acc * n) rest
    | .float _ :: _ => .stuck (.unmodeledPrimitive "* (float)")
    | v :: _ => wrongType σ "number-or-marker-p" v
  match args with
  | [] => value (.int 1) σ
  | _ => go 1 args

def primQuo (σ : State) (args : List Val) : PrimOutcome :=
  match args with
  | [.int a, .int b] =>
      if b == 0 then arithError σ else value (.int (Int.tdiv a b)) σ
  | [a, .int _] => wrongType σ "number-or-marker-p" a
  | [_, b] => wrongType σ "number-or-marker-p" b
  | _ => .stuck (.unmodeledPrimitive "/")

def primRem (σ : State) (args : List Val) : PrimOutcome :=
  match args with
  | [.int a, .int b] =>
      if b == 0 then arithError σ else value (.int (Int.tmod a b)) σ
  | [a, .int _] => wrongType σ "number-or-marker-p" a
  | [_, b] => wrongType σ "number-or-marker-p" b
  | _ => .stuck (.unmodeledPrimitive "rem")

def primNegate (σ : State) (args : List Val) : PrimOutcome :=
  match args with
  | [.int n] => value (.int (-n)) σ
  | [.float _] => .stuck (.unmodeledPrimitive "negate (float)")
  | [v] => wrongType σ "number-or-marker-p" v
  | _ => .stuck (.unmodeledPrimitive "negate")

def primAdd1 (σ : State) (args : List Val) : PrimOutcome :=
  match args with
  | [.int n] => value (.int (n + 1)) σ
  | [.float _] => .stuck (.unmodeledPrimitive "1+ (float)")
  | [v] => wrongType σ "number-or-marker-p" v
  | _ => .stuck (.unmodeledPrimitive "1+")

def primSub1 (σ : State) (args : List Val) : PrimOutcome :=
  match args with
  | [.int n] => value (.int (n - 1)) σ
  | [.float _] => .stuck (.unmodeledPrimitive "1- (float)")
  | [v] => wrongType σ "number-or-marker-p" v
  | _ => .stuck (.unmodeledPrimitive "1-")

def primLt (σ : State) (args : List Val) : PrimOutcome :=
  match args with
  | [.int a, .int b] => value (if a < b then .t else .nil) σ
  | [.float _, _] | [_, .float _] => .stuck (.unmodeledPrimitive "< (float)")
  | [a, b] => wrongType σ "number-or-marker-p"
      (match a with | .int _ => b | _ => a)
  | _ => .stuck (.unmodeledPrimitive "<")

def primLe (σ : State) (args : List Val) : PrimOutcome :=
  match args with
  | [.int a, .int b] => value (if a ≤ b then .t else .nil) σ
  | [.float _, _] | [_, .float _] => .stuck (.unmodeledPrimitive "<= (float)")
  | [a, b] => wrongType σ "number-or-marker-p"
      (match a with | .int _ => b | _ => a)
  | _ => .stuck (.unmodeledPrimitive "<=")

def primGt (σ : State) (args : List Val) : PrimOutcome :=
  match args with
  | [.int a, .int b] => value (if a > b then .t else .nil) σ
  | [.float _, _] | [_, .float _] => .stuck (.unmodeledPrimitive "> (float)")
  | [a, b] => wrongType σ "number-or-marker-p"
      (match a with | .int _ => b | _ => a)
  | _ => .stuck (.unmodeledPrimitive ">")

def primGe (σ : State) (args : List Val) : PrimOutcome :=
  match args with
  | [.int a, .int b] => value (if a ≥ b then .t else .nil) σ
  | [.float _, _] | [_, .float _] => .stuck (.unmodeledPrimitive ">= (float)")
  | [a, b] => wrongType σ "number-or-marker-p"
      (match a with | .int _ => b | _ => a)
  | _ => .stuck (.unmodeledPrimitive ">=")

def primNumEq (σ : State) (args : List Val) : PrimOutcome :=
  match args with
  | [.int a, .int b] => value (if a == b then .t else .nil) σ
  | [.float _, _] | [_, .float _] => .stuck (.unmodeledPrimitive "= (float)")
  | [a, b] => wrongType σ "number-or-marker-p"
      (match a with | .int _ => b | _ => a)
  | _ => .stuck (.unmodeledPrimitive "=")

def primMax (σ : State) (args : List Val) : PrimOutcome :=
  match args with
  | [.int a, .int b] => value (.int (if a ≥ b then a else b)) σ
  | [.float _, _] | [_, .float _] => .stuck (.unmodeledPrimitive "max (float)")
  | [a, b] => wrongType σ "number-or-marker-p"
      (match a with | .int _ => b | _ => a)
  | _ => .stuck (.unmodeledPrimitive "max")

def primMin (σ : State) (args : List Val) : PrimOutcome :=
  match args with
  | [.int a, .int b] => value (.int (if a ≤ b then a else b)) σ
  | [.float _, _] | [_, .float _] => .stuck (.unmodeledPrimitive "min (float)")
  | [a, b] => wrongType σ "number-or-marker-p"
      (match a with | .int _ => b | _ => a)
  | _ => .stuck (.unmodeledPrimitive "min")

def primIdentity (σ : State) (args : List Val) : PrimOutcome :=
  match args with
  | [v] => value v σ
  | _ => .stuck (.unmodeledPrimitive "identity")

def primIgnore (σ : State) (_ : List Val) : PrimOutcome := value .nil σ

end Prim

open Prim

/-- Modeled/opaque primitive registry. -/
def primRegistry : List PrimEntry :=
  [ { name := "car", minArgs := 1, maxArgs := some 1, tier := .modeled, pure := true, impl := Prim.primCar }
  , { name := "cdr", minArgs := 1, maxArgs := some 1, tier := .modeled, pure := true, impl := Prim.primCdr }
  , { name := "car-safe", minArgs := 1, maxArgs := some 1, tier := .modeled, pure := true, impl := Prim.primCarSafe }
  , { name := "cdr-safe", minArgs := 1, maxArgs := some 1, tier := .modeled, pure := true, impl := Prim.primCdrSafe }
  , { name := "cons", minArgs := 2, maxArgs := some 2, tier := .modeled, pure := false, impl := Prim.primCons }
  , { name := "list", minArgs := 0, maxArgs := none, tier := .modeled, pure := false, impl := Prim.primList }
  , { name := "eq", minArgs := 2, maxArgs := some 2, tier := .modeled, pure := true, impl := Prim.primEq }
  , { name := "eql", minArgs := 2, maxArgs := some 2, tier := .modeled, pure := true, impl := Prim.primEql }
  , { name := "equal", minArgs := 2, maxArgs := some 2, tier := .modeled, pure := true, impl := Prim.primEqual }
  , { name := "not", minArgs := 1, maxArgs := some 1, tier := .modeled, pure := true, impl := Prim.primNot }
  , { name := "null", minArgs := 1, maxArgs := some 1, tier := .modeled, pure := true, impl := Prim.primNull }
  , { name := "consp", minArgs := 1, maxArgs := some 1, tier := .modeled, pure := true, impl := Prim.primConsp }
  , { name := "listp", minArgs := 1, maxArgs := some 1, tier := .modeled, pure := true, impl := Prim.primListp }
  , { name := "symbolp", minArgs := 1, maxArgs := some 1, tier := .modeled, pure := true, impl := Prim.primSymbolp }
  , { name := "stringp", minArgs := 1, maxArgs := some 1, tier := .modeled, pure := true, impl := Prim.primStringp }
  , { name := "integerp", minArgs := 1, maxArgs := some 1, tier := .modeled, pure := true, impl := Prim.primIntegerp }
  , { name := "numberp", minArgs := 1, maxArgs := some 1, tier := .modeled, pure := true, impl := Prim.primNumberp }
  , { name := "length", minArgs := 1, maxArgs := some 1, tier := .modeled, pure := true, impl := Prim.primLength }
  , { name := "nth", minArgs := 2, maxArgs := some 2, tier := .modeled, pure := true, impl := Prim.primNth }
  , { name := "nthcdr", minArgs := 2, maxArgs := some 2, tier := .modeled, pure := true, impl := Prim.primNthcdr }
  , { name := "memq", minArgs := 2, maxArgs := some 2, tier := .modeled, pure := true, impl := Prim.primMemq }
  , { name := "member", minArgs := 2, maxArgs := some 2, tier := .modeled, pure := true, impl := Prim.primMember }
  , { name := "assq", minArgs := 2, maxArgs := some 2, tier := .modeled, pure := true, impl := Prim.primAssq }
  , { name := "append", minArgs := 0, maxArgs := none, tier := .modeled, pure := true, impl := Prim.primAppend }
  , { name := "reverse", minArgs := 1, maxArgs := some 1, tier := .modeled, pure := true, impl := Prim.primReverse }
  , { name := "nreverse", minArgs := 1, maxArgs := some 1, tier := .modeled, pure := true, impl := Prim.primNreverse }
  , { name := "nconc", minArgs := 0, maxArgs := none, tier := .modeled, pure := true, impl := Prim.primNconc }
  , { name := "concat", minArgs := 0, maxArgs := none, tier := .modeled, pure := true, impl := Prim.primConcat }
  , { name := "substring", minArgs := 2, maxArgs := some 3, tier := .modeled, pure := true, impl := Prim.primSubstring }
  , { name := "string=", minArgs := 2, maxArgs := some 2, tier := .modeled, pure := true, impl := Prim.primStringEq }
  , { name := "string<", minArgs := 2, maxArgs := some 2, tier := .modeled, pure := true, impl := Prim.primStringLt }
  , { name := "aref", minArgs := 2, maxArgs := some 2, tier := .modeled, pure := true, impl := Prim.primAref }
  , { name := "elt", minArgs := 2, maxArgs := some 2, tier := .modeled, pure := true, impl := Prim.primElt }
  , { name := "aset", minArgs := 3, maxArgs := some 3, tier := .modeled, pure := false, impl := Prim.primAset }
  , { name := "setcar", minArgs := 2, maxArgs := some 2, tier := .modeled, pure := false, impl := Prim.primSetcar }
  , { name := "setcdr", minArgs := 2, maxArgs := some 2, tier := .modeled, pure := false, impl := Prim.primSetcdr }
  , { name := "symbol-value", minArgs := 1, maxArgs := some 1, tier := .modeled, pure := false, impl := Prim.primSymbolValue }
  , { name := "symbol-function", minArgs := 1, maxArgs := some 1, tier := .modeled, pure := false, impl := Prim.primSymbolFunction }
  , { name := "set", minArgs := 2, maxArgs := some 2, tier := .modeled, pure := false, impl := Prim.primSet }
  , { name := "fset", minArgs := 2, maxArgs := some 2, tier := .modeled, pure := false, impl := Prim.primFset }
  , { name := "get", minArgs := 2, maxArgs := some 2, tier := .modeled, pure := false, impl := Prim.primGet }
  , { name := "put", minArgs := 3, maxArgs := some 3, tier := .modeled, pure := false, impl := Prim.primPut }
  , { name := "make-closure", minArgs := 1, maxArgs := none, tier := .modeled, pure := false, impl := Prim.primMakeClosure }
  , { name := "throw", minArgs := 2, maxArgs := some 2, tier := .modeled, pure := false, impl := Prim.primThrow }
  , { name := "signal", minArgs := 2, maxArgs := some 2, tier := .modeled, pure := false, impl := Prim.primSignalPrim }
  , { name := "error", minArgs := 1, maxArgs := none, tier := .modeled, pure := false, impl := Prim.primError }
  , { name := "+", minArgs := 0, maxArgs := none, tier := .modeled, pure := true, impl := Prim.primPlus }
  , { name := "-", minArgs := 1, maxArgs := none, tier := .modeled, pure := true, impl := Prim.primDiff }
  , { name := "*", minArgs := 0, maxArgs := none, tier := .modeled, pure := true, impl := Prim.primMult }
  , { name := "/", minArgs := 2, maxArgs := some 2, tier := .modeled, pure := true, impl := Prim.primQuo }
  , { name := "rem", minArgs := 2, maxArgs := some 2, tier := .modeled, pure := true, impl := Prim.primRem }
  , { name := "1+", minArgs := 1, maxArgs := some 1, tier := .modeled, pure := true, impl := Prim.primAdd1 }
  , { name := "1-", minArgs := 1, maxArgs := some 1, tier := .modeled, pure := true, impl := Prim.primSub1 }
  , { name := "<", minArgs := 2, maxArgs := some 2, tier := .modeled, pure := true, impl := Prim.primLt }
  , { name := "<=", minArgs := 2, maxArgs := some 2, tier := .modeled, pure := true, impl := Prim.primLe }
  , { name := ">", minArgs := 2, maxArgs := some 2, tier := .modeled, pure := true, impl := Prim.primGt }
  , { name := ">=", minArgs := 2, maxArgs := some 2, tier := .modeled, pure := true, impl := Prim.primGe }
  , { name := "=", minArgs := 2, maxArgs := some 2, tier := .modeled, pure := true, impl := Prim.primNumEq }
  , { name := "max", minArgs := 1, maxArgs := none, tier := .modeled, pure := true, impl := Prim.primMax }
  , { name := "min", minArgs := 1, maxArgs := none, tier := .modeled, pure := true, impl := Prim.primMin }
  , { name := "identity", minArgs := 1, maxArgs := some 1, tier := .modeled, pure := true, impl := Prim.primIdentity }
  , { name := "ignore", minArgs := 0, maxArgs := none, tier := .modeled, pure := true, impl := Prim.primIgnore }
  ]

def lookupPrim (name : String) : Option PrimEntry :=
  primRegistry.find? (fun e => e.name == name)

end LeanElc
