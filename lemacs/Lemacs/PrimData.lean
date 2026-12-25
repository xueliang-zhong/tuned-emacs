import Lemacs.Machine
import Lemacs.Hash
import Lemacs.Print
import Lemacs.Chars
import Lemacs.Props
/-! # Primitives on data: lists, symbols, numbers, strings, vectors, hash tables -/

open Heap

namespace PD

/-- A function that reads the heap and describes its result. -/
@[inline] def pure_ (f : Heap → Array Val → Res) : Impl := .fn fun h as _ => (f h as).out
@[inline] def a (as : Array Val) (i : Nat) : Val := as.getD i .nil

variable (h : Heap)

def str (v : Val) : Except Err (Array Nat) := match h.get v with | .str s _ => .ok s | _ => .error (.wrongType "stringp" v)
/-- A string, or the name of a symbol. -/
def strSym (v : Val) : Except Err (Array Nat) := match h.get v with
  | .str s _ => .ok s | .sym n .. => .ok (Read.ofString n) | _ => .error (.wrongType "stringp" v)
def int (v : Val) : Except Err Int :=
  if v.isInt then .ok v.toInt else match h.markerPos v with | some p => .ok p | none => .error (h.notNumber "integerp" v)
def nat (v : Val) : Except Err Nat := do
  let n ← int h v; if n < 0 then .error (.wrongType "wholenump" v) else return n.toNat
def symName (v : Val) : Except Err String := match h.get v with | .sym n .. => .ok n | _ => .error (.wrongType "symbolp" v)
def bool (b : Bool) : Tree := .v (.ofBool b)
def nil : Tree := .v .nil

/-- The elements of any sequence. -/
def elems (v : Val) : Except Err (Array Tree) :=
  if v.isNil then .ok #[] else
  match h.get v with
  | .cons .. => let w := h.walk v; if w.tail.isNil then .ok (w.elems.map .v) else .error (.wrongType "listp" w.tail)
  | .vec a | .record a => .ok (a.map .v)
  | .str s _ => .ok (s.map fun c : Nat => .int c)
  | _ => .error (.wrongType "sequencep" v)

def length (v : Val) : Except Err Nat :=
  if v.isNil then .ok 0 else
  match h.get v with
  | .cons .. => let w := h.walk v; if w.tail.isNil then .ok w.elems.size else .error (.wrongType "listp" v)
  | .vec a | .record a => .ok a.size
  | .str s _ => .ok s.size
  | .clos c caps => .ok (((h.parts c caps).map List.length).getD 4)
  | _ => .error (.wrongType "sequencep" v)

/-! ## Lists -/

/-- A new list of safe values. -/
@[inline] def mkL {h : Heap} (a : Array Val) (ha : h.AllSafe a) (t : Val := .nil) (ht : h.Safe t := by exact h.safe_nil) : Out h :=
  .ofNew (h.mkList a t ha ht)

def list (as : Array Val) (s : h.AllSafe as) : Out h := mkL as s

/-- `append`, sharing the last argument.  Copies from the right, so each cell is built once. -/
def append (as : Array Val) (s : h.AllSafe as) : Out h :=
  if as.size = 0 then .val .nil h.safe_nil else
  go as.size h (as.getD (as.size - 1) .nil) (.refl h) (s.getD _) (as.size - 1)
where
  go : Nat → (h' : Heap) → (r : Val) → Le h h' → h'.Safe r → Nat → Out h
    | 0, h', r, l, sr, _ => .ok h' r l sr
    | fuel + 1, h', r, l, sr, i =>
      if i = 0 then .ok h' r l sr else
      let x := as.getD (i - 1) .nil
      have sx : h'.Safe x := l _ (s.getD _)
      match e : h'.get x with
      | .cons .. =>
        let w := h'.walk x
        if w.tail.isNil then
          let n := h'.mkList w.elems r (w.safe sx) sr
          go fuel n.1.1 n.1.2 (l.trans n.2.1.le) n.2.2.1 (i - 1)
        else (Err.wrongType "listp" w.tail).raise.after l
      | .vec a =>
        let n := h'.mkList a r (fun _ hc => child_safe sx e hc) sr
        go fuel n.1.1 n.1.2 (l.trans n.2.1.le) n.2.2.1 (i - 1)
      | .str a _ =>
        let n := h'.mkList (a.map .ofNat) r (fun v hv => by
          obtain ⟨c, _, rfl⟩ := Array.mem_map.1 hv; exact h'.safe_ofNat c) sr
        go fuel n.1.1 n.1.2 (l.trans n.2.1.le) n.2.2.1 (i - 1)
      | _ => if x.isNil then go fuel h' r l sr (i - 1) else (Err.wrongType "sequencep" x).raise.after l

/-- `nreverse` turns the cells around in place. -/
def nreverse (v : Val) (s : h.Safe v) : Out h :=
  match h.get v with
  | .cons .. => go (h.1.objs.size + 1) h v .nil (.refl h) s h.safe_nil
  | .vec a => Res.out (.ok (.vec (a.reverse.toList.map .v)))
  | .str a _ => Res.out (.ok (.chars a.reverse))
  | _ => if v.isNil then .val .nil h.safe_nil else (Err.wrongType "listp" v).raise
where
  go : Nat → (h' : Heap) → (v prev : Val) → Le h h' → h'.Safe v → h'.Safe prev → Out h
    -- Raise on `h'`: a use of `h` here would keep it, and the first write would copy it.
    | 0, h', _, _, l, _, _ => (Err.mk "circular-list" [] |>.raise : Out h').after l
    | n + 1, h', v, prev, l, sv, sp =>
      match e : h'.get v with
      | .cons _ d =>
        have sd := child_safe sv e (.inr rfl)
        have w := write_le h' v (Prim.setCdrF prev) prev prev (Prim.setCdrF_ok prev) sp sp
        go n (h'.write v (Prim.setCdrF prev) prev prev (Prim.setCdrF_ok prev) sp sp) d v (l.trans w) (w _ sd) (w _ sv)
      | _ => if v.isNil then .ok h' prev l sp else (Err.wrongType "listp" v).raise.after l

def reverse (as : Array Val) : Res := do
  match h.get (a as 0) with
  | .str s _ => return .chars s.reverse
  | .vec s => return .vec (s.reverse.toList.map .v)
  | _ => return .list (← elems h (a as 0)).reverse.toList

/-- Keep the elements that satisfy `p`. -/
def filter (p : Val → Bool) (v : Val) (s : h.Safe v) : Out h :=
  let w := h.walk v
  if w.tail.isNil then
    -- Nothing to remove: the list itself.
    if w.elems.all p then .val v s else
    mkL (w.elems.filter p) fun x hx => w.safe s x (Array.mem_filter.1 hx).1
  else (Err.wrongType "listp" v).raise

/-! Sorting by a known order needs no calls into Lisp. -/

def intLe (desc : Bool) (a b : Val) : Bool := if desc then decide (b.toInt ≤ a.toInt) else decide (a.toInt ≤ b.toInt)

/-- The result is in order, and has the same elements. -/
theorem sortInts_spec (desc : Bool) (l : List Val) :
    (l.mergeSort (intLe desc)).Pairwise (fun a b => intLe desc a b = true) ∧ (l.mergeSort (intLe desc)).Perm l := by
  refine ⟨List.pairwise_mergeSort ?_ ?_ l, List.mergeSort_perm l _⟩
  · intro a b c; cases desc <;> simp only [intLe] <;> grind
  · intro a b; cases desc <;> simp only [intLe] <;> grind

/-- Sort a list of integers (`kind` 0 up, 1 down) or of strings (2).  `t` for anything else. -/
def sortKnown (v kind : Val) (s : h.Safe v) : Out h :=
  let w := h.walk v
  let k := kind.toNat
  let l := w.elems.toList
  if !w.tail.isNil then .val .t h.safe_t
  else if k < 2 && l.all (·.isInt) then
    mkL (l.mergeSort (intLe (k == 1))).toArray fun x hx => w.safe s x (by simpa [l] using hx)
  else if k = 2 && l.all h.isStr then
    let text (v : Val) := match h.get v with | .str s _ => s | _ => #[]
    mkL (l.mergeSort fun a b => cmpText (text a) (text b)).toArray fun x hx => w.safe s x (by simpa [l] using hx)
  else .val .t h.safe_t
where
  cmpText (s t : Array Nat) : Bool := go (min s.size t.size) 0 s t
  go : Nat → Nat → Array Nat → Array Nat → Bool
    | 0, _, s, t => s.size ≤ t.size
    | n + 1, i, s, t => let x := s.getD i 0; let y := t.getD i 0; if x = y then go n (i + 1) s t else x < y

def nconc (as : Array Val) (s : h.AllSafe as) : Out h :=
  let parts := as.filter (!·.isNil)
  if parts.size = 0 then .val .nil h.safe_nil else
  go parts.size 0 h (.refl h) parts fun x hx => s x (Array.mem_filter.1 hx).1
where
  go : Nat → Nat → (h' : Heap) → Le h h' → (ps : Array Val) → h.AllSafe ps → Out h
    | 0, _, h', l, ps, sp => .ok h' (ps.getD 0 .nil) l (l _ (sp.getD _))
    | n + 1, i, h', l, ps, sp =>
      if i + 1 ≥ ps.size then .ok h' (ps.getD 0 .nil) l (l _ (sp.getD _)) else
      let next := ps.getD (i + 1) .nil
      have sn : h'.Safe next := l _ (sp.getD _)
      let last := lastCell h' (h'.1.objs.size + 1) (ps.getD i .nil)
      go n (i + 1) (h'.write last (Prim.setCdrF next) next next (Prim.setCdrF_ok next) sn sn)
        (l.trans (write_le h' last (Prim.setCdrF next) next next (Prim.setCdrF_ok next) sn sn)) ps sp
  lastCell (h : Heap) : Nat → Val → Val
    | 0, v => v
    | n + 1, v => match h.get v with
      | .cons _ d => if h.isCons d then lastCell h n d else v
      | _ => v

def nthCell (n : Int) (v : Val) (s : h.Safe v) : Out h :=
  -- `last`: the last `n` cells.
  let len := (h.walk v).elems.size
  Prim.nthcdr h (len - n.toNat) v s

/-- Whether `x` or `y` is in one of the trees on the stack.  When the fuel runs out the answer is yes, which
only means that somebody has to look. -/
def holds (h : Heap) (x y : Val) : Nat → List Val → Bool
  | _, [] => false
  | 0, _ => true
  | n + 1, v :: st =>
    if v == x || v == y then true else
    match h.get v with
    | .cons a d => holds h x y n (a :: d :: st)
    | .vec a | .record a => holds h x y n (a.foldl (fun l v => v :: l) st)
    | _ => holds h x y n st

def plistGet (as : Array Val) : Res :=
  .ok (.v (M.hasCond.plistGet h (a as 1) (h.1.objs.size + 1) (a as 0)))

/-- Replace the value of `prop`, or add the pair at the end; either way the list itself changes. -/
def plistPut (p k v : Val) (sp : h.Safe p) (sk : h.Safe k) (sv : h.Safe v) : Out h :=
  match find (h.1.objs.size + 1) p .nil with
  | .inl c => .wrote c (Prim.setCarF v) v v (Prim.setCarF_ok v) sv sv p sp
  | .inr last =>
    let r := h.mkList #[k, v] .nil (((AllSafe.empty h).push sk).push sv) h.safe_nil
    if last.isNil then .ofAfter ⟨r.1, r.2.1.le, r.2.2.1⟩
    else (Out.wrote (h := r.1.1) last (Prim.setCdrF r.1.2) r.1.2 r.1.2 (Prim.setCdrF_ok _) r.2.2.1 r.2.2.1 p (r.2.1.le _ sp)).after r.2.1.le
where
  /-- The cell with the value, or the last cell of the list. -/
  find : Nat → Val → Val → Val ⊕ Val
    | 0, _, l => .inr l
    | n + 1, x, l => match h.get x with
      | .cons a r => match h.get r with
        | .cons _ rest => if a == k then .inl r else find n rest r
        | _ => .inr x
      | _ => .inr l

/-! ## Symbols -/

def setSym (f : Val → Obj → Obj) (hf : ∀ v, HD.Changes (f v) v v) (s v : Val) (sv : h.Safe v) : Out h :=
  if h.isSym s then .wrote s (f v) v v (hf v) sv sv v sv
  else (Err.wrongType "symbolp" s).raise

def setValue (s v : Val) (sv : h.Safe v) : Out h :=
  match h.get s with
  | .sym _ _ _ _ fl => if fl &&& 2 != 0 && s != v then (Err.mk "setting-constant" [.v s]).raise
      else setSym h Heap.setValue setValue_ok s v sv
  | _ => (Err.wrongType "symbolp" s).raise

def flagF (k : Nat) : Obj → Obj | .sym n v f p fl => .sym n v f p (fl ||| k) | o => o
theorem flagF_ok (k) : HD.Changes (flagF k) (.ofNat 0) (.ofNat 0) :=
  ⟨fun o => by cases o <;> rfl, fun o c => by cases o <;> simp only [flagF, Obj.child] <;> exact .inl⟩

/-- Leave only the flags `k`. -/
def keepF (k : Nat) : Obj → Obj | .sym n v f p fl => .sym n v f p (fl &&& k) | o => o
theorem keepF_ok (k) : HD.Changes (keepF k) (.ofNat 0) (.ofNat 0) :=
  ⟨fun o => by cases o <;> rfl, fun o c => by cases o <;> simp only [keepF, Obj.child] <;> exact .inl⟩

def symValue (v : Val) : Res := match h.get v with
  | .sym _ x _ _ _ => if x == .unbound then .error ⟨"void-variable", [.v v]⟩ else .ok (.v x)
  | _ => .error (.wrongType "symbolp" v)

/-- Follow function cells that hold symbols. -/
def funcOf : Nat → Val → Val
  | 0, v => v
  | n + 1, v => match h.get v with
    | .sym _ _ f _ _ => if v.isNil then v else funcOf n f
    | _ => v

/-! ## Numbers -/

def nary (io : Int → Int → Int) (fo : Float → Float → Float) (z : Int) (as : Array Val) : Res := do
  if as.all (·.isInt) then return .int (as.foldl (fun r x => io r x.toInt) z)
  let ns ← as.mapM h.num
  if ns.all fun | .i _ => true | _ => false then
    return .int (ns.foldl (fun r x => match x with | .i n => io r n | _ => r) z)
  return .flo (ns.foldl (fun r x => fo r x.toFloat) (.ofInt z))

def minus (as : Array Val) : Res := do
  if as.size = 0 then return .int 0
  let ns ← as.mapM h.num
  if as.size = 1 then return match ns.getD 0 (.i 0) with | .i n => .int (-n) | .f x => .flo (-x)
  let hd := ns.getD 0 (.i 0)
  if ns.all fun | .i _ => true | _ => false then
    let toI : Num → Int := fun | .i n => n | _ => 0
    return .int ((ns.extract 1 ns.size).foldl (fun r x => r - toI x) (toI hd))
  return .flo ((ns.extract 1 ns.size).foldl (fun r x => r - x.toFloat) hd.toFloat)

def divide (as : Array Val) : Res := do
  let ns ← as.mapM h.num
  let toI : Num → Int := fun | .i n => n | _ => 0
  let hd := ns.getD 0 (.i 0)
  if ns.all fun | .i _ => true | _ => false then
    if as.size = 1 then
      if toI hd = 0 then .error ⟨"arith-error", []⟩ else return .int (Int.tdiv 1 (toI hd))
    let r ← (ns.extract 1 ns.size).foldlM (init := toI hd) fun r x =>
      if toI x = 0 then throw (Err.mk "arith-error" []) else pure (Int.tdiv r (toI x))
    return .int r
  else if as.size = 1 then return .flo (1.0 / hd.toFloat)
  else return .flo ((ns.extract 1 ns.size).foldl (fun r x => r / x.toFloat) hd.toFloat)

def cmpN (o : Op2) (as : Array Val) : Res := do
  let ns ← as.mapM h.num
  let one : Num → Num → Bool := fun x y => match x, y with
    | .i x, .i y => Prim.cmpInt o x y
    | x, y => Prim.cmpFloat o x.toFloat y.toFloat
  return bool ((List.range (ns.size - 1)).all fun i => one (ns.getD i (.i 0)) (ns.getD (i + 1) (.i 0)))

def extreme (lt : Num → Num → Bool) (as : Array Val) : Res := do
  let ns ← as.mapM h.num
  let r := (ns.extract 1 ns.size).foldl (fun r x => if (match x with | .f y => y.isNaN | _ => false) then x else if lt x r then x else r) (ns.getD 0 (.i 0))
  return r.tree
def numLt : Num → Num → Bool | .i x, .i y => x < y | x, y => x.toFloat < y.toFloat

/-- Integer bits in two's complement, for any size. -/
def bitop (f : Nat → Nat → Nat) (fb : Bool → Bool → Bool) (x y : Int) : Int :=
  -- For a negative number work on the complement of `-n - 1`.
  let nx := x < 0; let ny := y < 0
  let mx := if nx then (-x - 1).toNat else x.toNat
  let my := if ny then (-y - 1).toNat else y.toNat
  let w := max mx.log2 my.log2 + 1
  let mask := 2 ^ w - 1
  let bx := if nx then mask - mx else mx
  let by_ := if ny then mask - my else my
  let r := f bx by_ &&& mask
  if fb nx ny then -((mask - r : Nat) : Int) - 1 else r

def bits (f : Nat → Nat → Nat) (fb : Bool → Bool → Bool) (z : Int) (as : Array Val) : Res := do
  let ns ← as.mapM (int h)
  return .int (ns.foldl (bitop f fb) z)

def floatToInt (r : Float → Float) (x : Float) (v : Val) : Except Err Int :=
  if x.isNaN || x.isInf then .error ⟨"overflow-error", [.v v]⟩ else
  let y := r x
  let (m, e) := FloatText.parts y.abs
  let n : Nat := if e ≥ 0 then m * 2 ^ e.toNat else m / 2 ^ (-e).toNat
  .ok (if y < 0 then -(n : Int) else n)

/-- Round half to even. -/
def rint (x : Float) : Float :=
  let f := x.floor; let d := x - f
  if d < 0.5 then f else if d > 0.5 then f + 1 else if (f / 2).floor * 2 == f then f else f + 1
def trunc (x : Float) : Float := if x < 0 then x.ceil else x.floor

def roundWith (qi : Int → Int → Int) (qf : Float → Float) (as : Array Val) : Res := do
  let v := a as 0
  let zero : Err := ⟨"arith-error", []⟩
  let x ← h.num v
  if (a as 1).isNil then
    match x with
    | .i n => .ok (.int n)
    | .f x => (floatToInt qf x v).map .int
  else
    let y ← h.num (a as 1)
    match x, y with
    | .i x, .i y => if y = 0 then .error zero else .ok (.int (qi x y))
    | x, y => if y.toFloat == 0 then .error zero else (floatToInt qf (x.toFloat / y.toFloat) v).map .int
def roundI (x y : Int) : Int :=
  let (x, y) := if y < 0 then (-x, -y) else (x, y)
  let q := Int.fdiv x y; let r := 2 * (x - q * y)
  if r < y then q else if r > y then q + 1 else if q % 2 = 0 then q else q + 1

def fl1 (f : Float → Float) : Impl := pure_ fun h as => do return .flo (f (← h.num (a as 0)).toFloat)

def expt (as : Array Val) : Res := do
  match ← h.num (a as 0), ← h.num (a as 1) with
  | .i x, .i y => .ok (if y ≥ 0 then .int (x ^ y.toNat) else .flo (Float.pow (.ofInt x) (.ofInt y)))
  | x, y => return .flo (Float.pow x.toFloat y.toFloat)

def numToStr (v : Val) : Except Err String := do
  match ← h.num v with | .i n => return toString n | .f x => return FloatText.show_ x

def strToNum (as : Array Val) : Res := do
  let s ← str h (a as 0)
  let base := if (a as 1).isNil then 10 else (a as 1).toNat
  let s := (s.toList.dropWhile fun c => c == 32 || c == 9).toArray
  if base ≠ 10 then
    let neg := Read.at_ s 0 == 45
    let (n, _) := Read.digits s base s.size (if neg || Read.at_ s 0 == 43 then 1 else 0) 0
    return .int (if neg then -(n : Int) else n)
  -- The longest prefix that spells a number.
  let ok (c : Nat) := Chars.isDigit c || c == 45 || c == 43 || c == 46 || c == 101
  let p := (s.toList.takeWhile ok).toArray
  let rec try_ : Nat → Tree
    | 0 => .int 0
    | n + 1 => (Read.number (p.extract 0 (n + 1))).getD (try_ n)
  return try_ (min p.size 400)

/-! ## Strings -/

/-- A string of bytes. -/
def isBytes (v : Val) : Bool := match h.get v with | .str _ p => p == .t | _ => false

def cat (as : Array Val) : Res := do
  -- Bytes stay bytes if all the rest is ASCII.
  let some_ := as.any (isBytes h)
  let ascii (x : Tree) : Bool := match x with
    | .int c => decide (c < 128)
    | .v c => !c.isInt || decide (c.toNat < 128)
    | _ => true
  let bytes := some_ && as.all fun v => isBytes h v || (match h.get v with
    | .str s _ => !s.any (· > 127)
    | _ => match elems h v with
      | .ok l => l.all ascii
      | .error _ => true)
  let mut r : Array Nat := #[]
  let mut ps : Props.Ivs := #[]
  for v in as do
    match h.get v with
    | .str s p =>
      if !p.isNil then ps := ps ++ Props.slice (Props.read h p) 0 s.size r.size
      r := r ++ (if some_ && !bytes && p == .t then Chars.widen s else s)
    | _ => for x in ← elems h v do
        match x with
        | .int c => r := r.push c.toNat
        | .v c => if c.isInt then r := r.push c.toNat else throw (.wrongType "characterp" c)
        | _ => pure ()
  return if bytes && ps.isEmpty then .pstr r (.v .t) else if ps.isEmpty then .chars r else .pstr r (Props.tree ps)

/-- Resolve `from` and `to` of `substring` and friends. -/
def range (n : Nat) (v i j : Val) : Except Err (Nat × Nat) := do
  let f (x : Val) (d : Nat) : Except Err Int := do
    if x.isNil then return d else let k ← int h x; return if k < 0 then k + n else k
  let i' ← f i 0
  let j' ← f j n
  if 0 ≤ i' ∧ i' ≤ j' ∧ j' ≤ n then return (i'.toNat, j'.toNat) else .error (.range [.v v, .v i, .v j])

def substring (as : Array Val) : Res := do
  match h.get (a as 0) with
  | .str s p =>
    let (i, j) ← range h s.size (a as 0) (a as 1) (a as 2)
    return if p.isNil then .chars (s.extract i j) else if p == .t then .pstr (s.extract i j) (.v .t) else Props.text (s.extract i j) (Props.slice (Props.read h p) i j)
  | .vec s => let (i, j) ← range h s.size (a as 0) (a as 1) (a as 2); return .vec ((s.extract i j).toList.map .v)
  | _ => .error (.wrongType "arrayp" (a as 0))

def cmpStr (s t : Array Nat) (fold : Bool := false) : Int :=
  go (min s.size t.size + 1) 0
where
  up (c : Nat) := if fold then Chars.upcase c else c
  go : Nat → Nat → Int
    | 0, _ => 0
    | n + 1, i =>
      if i < s.size ∧ i < t.size then
        let x := up (s.getD i 0); let y := up (t.getD i 0)
        if x = y then go n (i + 1) else if x < y then -((i : Int) + 1) else (i : Int) + 1
      else if s.size = t.size then 0 else if s.size < t.size then -((i : Int) + 1) else (i : Int) + 1

/-- First occurrence of `p` in `s` at or after `i`. -/
def search (p s : Array Nat) (i : Nat) : Option Nat :=
  if p.size > s.size then none else
  let first := p.getD 0 0
  let rec here : Nat → Nat → Bool
    | 0, _ => true
    | n + 1, k => p.getD n 0 == s.getD (k + n) 0 && here n k
  let rec go : Nat → Nat → Option Nat
    | 0, _ => none
    | n + 1, k => if k + p.size > s.size then none
        else if (p.size == 0 || s.getD k 0 == first) && here p.size k then some k else go n (k + 1)
  go (s.size + 1 - i) i

def isWs (c : Nat) : Bool := c == 32 || c == 9 || c == 10 || c == 13
def trimL (s : Array Nat) : Array Nat := (s.toList.dropWhile isWs).toArray
def trimR (s : Array Nat) : Array Nat := s.popWhile isWs

def capitalize (s : Array Nat) (rest : Bool) : Array Nat :=
  (s.foldl (fun (r, inWord) c =>
    let w := Chars.isWord c
    (r.push (if w then (if inWord then (if rest then Chars.downcase c else c) else Chars.upcase c) else c), w)) (#[], false)).1

def caseWith (fs : Array Nat → Array Nat) (fc : Nat → Nat) (as : Array Val) : Res :=
  if (a as 0).isInt then .ok (.int (fc (a as 0).toNat)) else
  match h.get (a as 0) with
  | .str s p => .ok (if p.isNil then .chars (fs s) else .pstr (fs s) (.v p))
  | _ => .error (.wrongType "char-or-string-p" (a as 0))

/-! ## Vectors and records -/

def asetF (i : Nat) (v : Val) : Obj → Obj
  | .vec a => .vec (a.setIfInBounds i v)
  | .record a => .record (a.setIfInBounds i v)
  | o => o
theorem asetF_ok (i v) : HD.Changes (asetF i v) v v :=
  ⟨fun o => by cases o <;> rfl, fun o c => by
    cases o <;> simp only [asetF, Obj.child] <;>
      first | exact fun h => (Array.mem_or_eq_of_mem_setIfInBounds h).imp id .inl | exact .inl⟩
def strF (f : Array Nat → Array Nat) : Obj → Obj | .str s p => .str (f s) p | o => o
theorem strF_ok (f) : HD.Changes (strF f) (.ofNat 0) (.ofNat 0) :=
  ⟨fun o => by cases o <;> rfl, fun o c => by cases o <;> simp only [strF, Obj.child] <;> exact .inl⟩

/-- What was kept of the current syntax table is no longer true. -/
@[inline] def forgetSyntax (k : (h : Heap) → (∀ x, h0.Safe x → h.Safe x) → Out h) : Out h0 :=
  (k (h0.setSyn .nil #[]) (h0.setSyn_ext ..).le).after (h0.setSyn_ext ..).le

/-- Give the characters from `lo` to `hi` of a char-table the value `x`. -/
def charTableSet' (v : Val) (lo hi : Nat) (x : Val) (sx : h.Safe x) : Out h :=
  match h.get v with
  | .record a =>
    if !Prim.isCharTable h a then (Err.wrongType "char-table-p" v).raise else
    match h.get (a.getD 1 .nil), h.get (a.getD 2 .nil) with
    | .vec st, .vec vs =>
      let n := st.size
      let old := (Array.range n).map fun i => ((st.getD i .nil).toNat, vs.getD i .nil)
      let after := vs.getD (Prim.rangeOf st (hi + 1) 64 0 n) .nil
      let all := (old.filter (·.1 < lo)).push (lo, x)
      let all := if hi < 0x3fffff then all.push (hi + 1, after) else all
      let all := all ++ old.filter (·.1 > hi + 1)
      -- Neighbours with the same value are one range.
      let all := all.foldl (init := #[]) fun r p => match r.back? with | some q => if q.2 == p.2 then r else r.push p | none => r.push p
      let ⟨(h1, s1v), l1, s1⟩ := h.build (.vec (all.toList.map fun p => .int p.1))
      let ⟨(h2, v2v), l2, s2⟩ := h1.build (.vec (all.toList.map fun p => .v p.2))
      let l := l1.trans l2
      let h3 := h2.write v (asetF 1 s1v) s1v s1v (asetF_ok _ _) (l2 _ s1) (l2 _ s1)
      have l3 : Heap.Le h2 h3 := Heap.write_le h2 v _ s1v s1v _ (l2 _ s1) (l2 _ s1)
      ((Out.wrote (h := h3) v (asetF 2 v2v) v2v v2v (asetF_ok _ _) (l3 _ s2) (l3 _ s2) x (l3 _ (l _ sx))).after l3).after l
    | _, _ => (Err.wrongType "char-table-p" v).raise
  | _ => (Err.wrongType "char-table-p" v).raise

def charTableSet (v : Val) (lo hi : Nat) (x : Val) (sx : h.Safe x) : Out h :=
  forgetSyntax fun h' le => charTableSet' h' v lo hi x (le _ sx)

def aset (v i x : Val) (sx : h.Safe x) : Out h :=
  if !i.isInt then (Err.wrongType "integerp" i).raise else
  let k := i.toNat
  let bad (_ : Unit) : Out h := (Err.range [.v v, .v i]).raise
  if i.toInt < 0 then bad () else
  if (match h.get v with | .record a => Prim.isCharTable h a | _ => false) then charTableSet h v k k x sx else
  let set (n : Nat) : Out h := if k < n then .wrote v (asetF k x) x x (asetF_ok k x) sx sx x sx else bad ()
  let kind := match h.get v with | .vec a => (1, a.size) | .record a => (1, a.size) | .str s _ => (2, s.size) | _ => (0, 0)
  if kind.1 = 1 then set kind.2
  else if kind.1 = 2 then
    if !x.isInt then (Err.wrongType "characterp" x).raise else
    if k < kind.2 then .poked v (strF (·.setIfInBounds k x.toNat)) (strF_ok _) x sx else bad ()
  else (Err.wrongType "arrayp" v).raise

def vec (as : Array Val) (s : h.AllSafe as) : Out h := .ofNew (h.mk (.vec as) s rfl)
def record (as : Array Val) (s : h.AllSafe as) : Out h := .ofNew (h.mk (.record as) s rfl)

/-! ## Hash tables -/

def tbl (v : Val) : Except Err Tbl := match h.get v with | .hash t => .ok t | _ => .error (.wrongType "hash-table-p" v)

def gethash (k v d : Val) (sv : h.Safe v) (sd : h.Safe d) : Out h :=
  match e : h.get v with
  | .hash t =>
    match t.find h k (Equal.hash h t.test k) with
    | some ⟨n, _⟩ => .val (t.vals.getD n .nil) (by
        rw [Array.getD]; split
        · exact child_safe sv e (.inr (.inl (Array.getElem_mem _)))
        · exact h.safe_nil)
    | none => .val d sd
  | _ => (Err.wrongType "hash-table-p" v).raise

def puthash (k x v : Val) (sk : h.Safe k) (sx : h.Safe x) : Out h :=
  let plan : Except Err (Option Nat × Nat) := match h.get v with
    | .hash t => let hash := Equal.hash h t.test k; .ok ((t.find h k hash).map (·.1), hash)
    | _ => .error (.wrongType "hash-table-p" v)
  match plan with
  | .ok (some n, _) => .wrote v (Tbl.setF n x) x x (Tbl.setF_ok n x) sx sx x sx
  | .ok (none, hash) => .wrote v (Tbl.addF k x hash) k x (Tbl.addF_ok k x hash) sk sx x sx
  | .error e => e.raise

def remhash (k v : Val) : Out h :=
  let plan : Except Err (Option Nat × Nat) := match h.get v with
    | .hash t => .ok ((t.find h k (Equal.hash h t.test k)).map (·.1), t.live)
    | _ => .error (.wrongType "hash-table-p" v)
  match plan with
  | .ok (some n, live) =>
    if live ≤ 1 then .wrote v Tbl.clearF .nil .nil Tbl.clearF_ok h.safe_nil h.safe_nil .nil h.safe_nil
    else .wrote v (Tbl.removeF n) .unbound .nil (Tbl.removeF_ok n) h.safe_unbound h.safe_nil .nil h.safe_nil
  | .ok (none, _) => .val .nil h.safe_nil
  | .error e => e.raise

def makeHash (as : Array Val) : Out h :=
  let rec test : Nat → Nat → Nat
    | 0, _ => 1
    | n + 1, i => if h.name (a as i) == ":test" then
        (match h.name (a as (i + 1)) with | "eq" => 0 | "eql" => 1 | _ => 2) else test n (i + 2)
  .ofNew (h.mk (.hash { test := test (as.size / 2 + 1) 0 }) (by
    rintro c (hc | hc | hc)
    · simp at hc
    · simp at hc
    · exact hc ▸ h.safe_nil) rfl)

/-! ## Types -/

def typeOf (v : Val) : String :=
  if v.isInt then "integer" else match h.get v with
  | .cons .. => "cons" | .sym .. => "symbol" | .flo _ => "float" | .str .. => "string" | .vec _ => "vector"
  | .record _ => "record" | .clos c _ => (match h.get (c.ks.getD 0 .nil) with
    | .vec a => (match h.get (a.getD 2 .nil) with | .str .. => "byte-code-function" | _ => "interpreted-function") | _ => "interpreted-function") | .subr _ => "primitive-function" | .hash _ => "hash-table"
  | .buf .. => "buffer" | .marker .. => "marker" | .free _ => "free"

def is (f : Obj → Bool) : Impl := .f1 fun h v _ => .bool (f (h.get v))

def p (name : String) (min : Nat) (max : Option Nat) (f : Heap → Array Val → Res) : Prim := ⟨name, min, max, pure_ f, false⟩

/-- What stands in the function cell of a special form: the compiler knows the form, and nothing can call it. -/
def special (name : String) (min : Nat) : Prim := p name min none fun _ _ => .error ⟨"invalid-function", [.sym name]⟩
def specials : Array Prim := #[special "quote" 1, special "function" 1, special "progn" 0, special "prog1" 1, special "if" 2, special "cond" 0,
  special "and" 0, special "or" 0, special "while" 1, special "let" 1, special "let*" 1, special "setq" 0, special "condition-case" 2,
  special "unwind-protect" 1, special "catch" 1, special "interactive" 0]

def prims : Array Prim := specials ++ #[
  -- Specified by their types
  ⟨"car", 1, some 1, .f1 fun h v s => Prim.car h v s, true⟩,
  ⟨"cdr", 1, some 1, .f1 fun h v s => Prim.cdr h v s, true⟩,
  ⟨"cons", 2, some 2, .f2 fun h x y sx sy => .ofNew (Prim.cons h x y sx sy), true⟩,
  ⟨"list", 0, none, .fn list, true⟩,
  -- Lists
  ⟨"funcall", 1, none, .funcall, true⟩, ⟨"apply", 1, none, .apply, false⟩, ⟨"throw", 2, some 2, .throw, false⟩,
  ⟨"%callers", 0, some 1, .callers, false⟩,
  ⟨"%signal", 2, some 2, .f2 fun h t d st sd => .err h t d (.refl h) ⟨st, sd⟩, true⟩,
  ⟨"%collect", 0, some 1, .collect, true⟩,
  ⟨"car-safe", 1, some 1, .f1 fun h v s => Prim.op1 h .carSafe v s, false⟩,
  ⟨"cdr-safe", 1, some 1, .f1 fun h v s => Prim.op1 h .cdrSafe v s, false⟩,
  ⟨"setcar", 2, some 2, .f2 fun h r v _ s => Prim.setcar h r v s, false⟩,
  ⟨"setcdr", 2, some 2, .f2 fun h r v _ s => Prim.setcdr h r v s, false⟩,
  ⟨"nth", 2, some 2, .f2 fun h n v sn s => Prim.op2 h .nth n v sn s, false⟩,
  ⟨"nthcdr", 2, some 2, .f2 fun h n v sn s => Prim.op2 h .nthcdr n v sn s, false⟩,
  ⟨"elt", 2, some 2, .f2 fun h v n s _ => Prim.elt h v n s, false⟩,
  ⟨"memq", 2, some 2, .f2 fun h k v sk s => Prim.op2 h .memq k v sk s, false⟩,
  ⟨"assq", 2, some 2, .f2 fun h k v sk s => Prim.op2 h .assq k v sk s, false⟩,
  ⟨"member", 2, some 2, .f2 fun h k v _ s => Prim.member h (Equal.eqv h Equal.fuel k) (h.1.objs.size + 1) v s, false⟩,
  ⟨"memql", 2, some 2, .f2 fun h k v _ s => Prim.member h (Equal.eql h k) (h.1.objs.size + 1) v s, false⟩,
  ⟨"%assoc", 2, some 2, .f2 fun h k v _ s => Prim.assoc h (Equal.eqv h Equal.fuel k) (h.1.objs.size + 1) v s, false⟩,
  ⟨"%rassq", 2, some 2, .f2 fun h k v _ s =>
    let w := h.walk v
    .val ((w.elems.find? fun c => match h.get c with | .cons _ d => d == k | _ => false).getD .nil) (by
      cases e : w.elems.find? _ with
      | none => exact h.safe_nil
      | some x => exact w.safe s x (Array.mem_of_find?_eq_some e)), false⟩,
  ⟨"%rassoc", 2, some 2, .f2 fun h k v _ s =>
    let w := h.walk v
    .val ((w.elems.find? fun c => match h.get c with | .cons _ d => Equal.eqv h Equal.fuel d k | _ => false).getD .nil) (by
      cases e : w.elems.find? _ with
      | none => exact h.safe_nil
      | some x => exact w.safe s x (Array.mem_of_find?_eq_some e)), false⟩,
  ⟨"delq", 2, some 2, .f2 fun h k v _ s => filter h (· != k) v s, false⟩,
  ⟨"%delete", 2, some 2, .f2 fun h k v _ s => filter h (fun x => !Equal.eqv h Equal.fuel k x) v s, false⟩,
  ⟨"%sort-known", 2, some 2, .f2 fun h v k s _ => sortKnown h v k s, true⟩,
  ⟨"append", 0, none, .fn append, false⟩, ⟨"nconc", 0, none, .fn nconc, false⟩,
  ⟨"nreverse", 1, some 1, .f1 nreverse, false⟩, p "reverse" 1 (some 1) reverse,
  ⟨"last", 1, some 2, .f2 fun h v n s _ => if n.isNil then nthCell h 1 v s else if n.isInt then nthCell h n.toInt v s
    else (Err.wrongType "integerp" n).raise, false⟩,
  p "length" 1 (some 1) fun h as => do return .int (← length h (a as 0)),
  p "safe-length" 1 (some 1) fun h as => .ok (.int (h.walk (a as 0)).elems.size),
  p "proper-list-p" 1 (some 1) fun h as => let w := h.walk (a as 0); .ok (if w.tail.isNil then .int w.elems.size else nil),
  ⟨"%plist-get", 2, some 2, pure_ plistGet, false⟩,
  ⟨"%plist-put", 3, some 3, .f3 fun h p k v sp sk sv => plistPut h p k v sp sk sv, false⟩,
  p "number-sequence" 1 (some 3) fun h as => do
    let i ← int h (a as 0)
    if (a as 1).isNil then return .list [.int i]
    let j ← int h (a as 1); let s ← if (a as 2).isNil then pure 1 else int h (a as 2)
    if s = 0 then return .list [.int i]
    let n := (Int.fdiv (j - i) s + 1).toNat
    return .list ((List.range n).map fun k : Nat => .int (i + s * (k : Int))),
  -- Equality and types
  ⟨"eq", 2, some 2, .f2 fun _ x y _ _ => .bool (x == y), true⟩,
  ⟨"eql", 2, some 2, .f2 fun h x y _ _ => .bool (Equal.eql h x y), false⟩,
  ⟨"equal", 2, some 2, .f2 fun h x y _ _ => .bool (Equal.eqv h Equal.fuel x y), false⟩,
  ⟨"not", 1, some 1, .f1 fun _ x _ => .bool x.isNil, true⟩, ⟨"null", 1, some 1, .f1 fun _ x _ => .bool x.isNil, true⟩,
  ⟨"consp", 1, some 1, is fun | .cons .. => true | _ => false, false⟩,
  ⟨"atom", 1, some 1, is fun | .cons .. => false | _ => true, false⟩,
  ⟨"listp", 1, some 1, .f1 fun h v _ => .bool (v.isNil || h.isCons v), false⟩,
  ⟨"nlistp", 1, some 1, .f1 fun h v _ => .bool !(v.isNil || h.isCons v), false⟩,
  ⟨"symbolp", 1, some 1, is fun | .sym .. => true | _ => false, false⟩,
  ⟨"stringp", 1, some 1, is fun | .str .. => true | _ => false, false⟩,
  ⟨"integerp", 1, some 1, .f1 fun _ v _ => .bool v.isInt, true⟩,
  ⟨"fixnump", 1, some 1, .f1 fun _ v _ => .bool (v.isInt && v.bits < 2 ^ 63), true⟩,
  ⟨"bignump", 1, some 1, .f1 fun _ v _ => .bool (v.isInt && v.bits ≥ 2 ^ 63), true⟩,
  ⟨"natnump", 1, some 1, .f1 fun _ v _ => .bool (v.isInt && v.toInt ≥ 0), true⟩,
  ⟨"floatp", 1, some 1, is fun | .flo _ => true | _ => false, false⟩,
  ⟨"numberp", 1, some 1, .f1 fun h v _ => .bool (v.isInt || (match h.get v with | .flo _ => true | _ => false)), false⟩,
  ⟨"number-or-marker-p", 1, some 1, .f1 fun h v _ => .bool (v.isInt || (match h.get v with | .flo _ | .marker .. => true | _ => false)), false⟩,
  ⟨"characterp", 1, some 1, .f1 fun _ v _ => .bool (v.isInt && 0 ≤ v.toInt && v.toInt ≤ 0x3FFFFF), false⟩,
  ⟨"vectorp", 1, some 1, is fun | .vec _ => true | _ => false, false⟩,
  ⟨"arrayp", 1, some 1, .f1 fun h v _ => .bool (match h.get v with | .vec _ | .str .. => true | .record a => Prim.isCharTable h a | _ => false), false⟩,
  ⟨"recordp", 1, some 1, is fun | .record _ => true | _ => false, false⟩,
  ⟨"sequencep", 1, some 1, .f1 fun h v _ => .bool (v.isNil || (match h.get v with | .vec _ | .str .. | .cons .. => true | .record a => Prim.isCharTable h a | _ => false)), false⟩,
  ⟨"%function-object-p", 1, some 1, is fun | .clos .. | .subr _ => true | _ => false, false⟩,
  ⟨"closurep", 1, some 1, is fun | .clos .. => true | _ => false, false⟩,
  ⟨"subrp", 1, some 1, is fun | .subr _ => true | _ => false, false⟩,
  ⟨"hash-table-p", 1, some 1, is fun | .hash _ => true | _ => false, false⟩,
  ⟨"bufferp", 1, some 1, is fun | .buf .. => true | _ => false, false⟩,
  ⟨"markerp", 1, some 1, is fun | .marker .. => true | _ => false, false⟩,
  ⟨"keywordp", 1, some 1, .f1 fun h v _ => .bool (h.isSym v && (h.name v).startsWith ":"), false⟩,
  p "type-of" 1 (some 1) fun h as => match h.get (a as 0) with
    | .record r => .ok (.v (r.getD 0 .nil))
    | _ => .ok (.sym (typeOf h (a as 0))),
  p "cl-type-of" 1 (some 1) fun h as =>
    let v := a as 0
    if v.isNil then .ok (.sym "null") else if v == .t then .ok (.sym "boolean")
    else if v.isInt then .ok (.sym (if v.bits < 2 ^ 63 then "fixnum" else "bignum")) else
    match h.get v with | .record r => .ok (.v (r.getD 0 .nil)) | _ => .ok (.sym (typeOf h v)),
  -- Symbols
  ⟨"%intern", 1, some 2, .fn fun h as _ => match str h (a as 0) with
    | .ok s => .ofAfter (h.intern (Read.toStr s)) | .error e => e.raise, false⟩,
  p "%intern-soft" 1 (some 2) fun h as => do
    return match h.lookup (Read.toStr (← strSym h (a as 0))) with | some v => .v v | none => nil,
  ⟨"make-symbol", 1, some 1, .f1 fun h v _ => match str h v with
    | .ok s => .ofNew (h.mk (.sym (Read.toStr s) .unbound .nil .nil 4)
        (by rintro c (rfl | rfl | rfl); exacts [h.safe_unbound, h.safe_nil, h.safe_nil]) rfl)
    | .error e => e.raise, false⟩,
  p "symbol-name" 1 (some 1) fun h as => do return .str (← symName h (a as 0)),
  ⟨"symbol-value", 1, some 1, .value fun h v _ => (symValue h (h.real v)).out, false⟩,
  p "default-value" 1 (some 1) fun h as => symValue h (a as 0),
  p "boundp" 1 (some 1) fun h as => match h.get (h.real (a as 0)) with
    | .sym _ v _ _ fl => .ok (bool (v != .unbound || fl &&& 8 != 0)) | _ => .error (.wrongType "symbolp" (a as 0)),
  p "%symbol-function" 1 (some 1) fun h as => match h.get (a as 0) with
    | .sym _ _ f _ _ => .ok (.v f) | _ => .error (.wrongType "symbolp" (a as 0)),
  p "indirect-function" 1 (some 2) fun h as => .ok (.v (funcOf h 100 (a as 0))),
  p "fboundp" 1 (some 1) fun h as => match h.get (a as 0) with
    | .sym _ _ f _ _ => .ok (bool (!f.isNil)) | _ => .error (.wrongType "symbolp" (a as 0)),
  p "symbol-plist" 1 (some 1) fun h as => match h.get (a as 0) with
    | .sym _ _ _ p _ => .ok (.v p) | _ => .error (.wrongType "symbolp" (a as 0)),
  ⟨"set", 2, some 2, .f2 fun h s v _ sv => setValue h (h.real s) v sv, false⟩,
  ⟨"set-default", 2, some 2, .f2 fun h s v _ sv => setValue h (h.real s) v sv, false⟩,
  ⟨"fset", 2, some 2, .f2 fun h s v _ sv => if s.isNil && !v.isNil then (Err.mk "setting-constant" [.v s]).raise
    else setSym h setFunc setFunc_ok s v sv, false⟩,
  ⟨"setplist", 2, some 2, .f2 fun h s v _ sv => setSym h setPlist setPlist_ok s v sv, false⟩,
  p "%has-value" 1 (some 1) fun h as => match h.get (a as 0) with
    | .sym _ v _ _ _ => .ok (bool (v != .unbound)) | _ => .error (.wrongType "symbolp" (a as 0)),
  ⟨"makunbound", 1, some 1, .f1 fun h s ss => match setSym h Heap.setValue setValue_ok (h.real s) .unbound h.safe_unbound with
    | .ok h' _ l _ => (Out.poked (h := h') (h'.real s) (keepF 39) (keepF_ok 39) s (l _ ss)).after l
    | e => e, false⟩,
  p "get" 2 (some 2) fun h as => match h.get (a as 0) with
    | .sym _ _ _ p _ => .ok (.v (M.hasCond.plistGet h (a as 1) (h.1.objs.size + 1) p)) | _ => .error (.wrongType "symbolp" (a as 0)),
  ⟨"%late", 1, some 1, .f1 fun h s ss => .poked s (flagF 9) (flagF_ok 9) s ss, false⟩,
  p "%real" 1 (some 1) fun h as => .ok (.v (h.real (a as 0))),
  ⟨"%alias", 2, some 2, .f2 fun h s v ss sv => match setSym h Heap.setValue setValue_ok s v sv with
    | .ok h' _ l _ => (Out.poked (h := h') s (flagF 17) (flagF_ok 17) s (l _ ss)).after l
    | e => e, false⟩,
  ⟨"%auto-flag", 1, some 1, .f1 fun h s ss => .poked s (flagF 32) (flagF_ok 32) s ss, false⟩,
  ⟨"%special", 1, some 1, .f1 fun h s ss => .poked s (flagF 1) (flagF_ok 1) s ss, false⟩,
  p "special-variable-p" 1 (some 1) fun h as => match h.get (a as 0) with
    | .sym _ _ _ _ fl => .ok (bool (fl &&& 1 != 0)) | _ => .error (.wrongType "symbolp" (a as 0)),
  p "%all-symbols" 0 (some 0) fun h _ => .ok (.list (h.1.syms.toList.map .v)),
  p "%arglist" 1 (some 1) fun h as => match h.get (a as 0) with
    | .clos c _ => .ok (.v (h.arglist c)) | _ => .ok nil,
  -- The elements of a function that keeps its source.
  p "%parts" 1 (some 1) fun h as => match h.get (a as 0) with
    | .clos c caps => .ok (match h.parts c caps with | some l => .list l | none => nil) | _ => .ok nil,
  -- Whether one of two symbols is somewhere in a tree of lists and vectors.
  p "%holds" 3 (some 3) fun h as => .ok (bool (holds h (a as 1) (a as 2) 1000000 [a as 0])),
  -- What a function of a compiled file captured: `make-closure` puts it before the other constants.
  p "%closure-ref" 2 (some 2) fun h as => match h.get (a as 0) with
    | .clos c _ => return .v (c.ks.getD ((a as 1).toNat + 1) .nil)
    | _ => .error (.wrongType "closurep" (a as 0)),
  p "%code" 1 (some 1) fun h as => match h.get (a as 0) with
    | .clos c _ => .ok (.list (c.is.toList.map fun i => .str (((toString (repr i)).replace "Instr." "").replace "\n" "")))
    | _ => .ok nil,
  p "%subr-id" 1 (some 1) fun h as => match h.get (a as 0) with | .subr i => .ok (.int i) | _ => .ok nil,
  -- Numbers
  p "+" 0 none (nary · (· + ·) (· + ·) 0), p "*" 0 none (nary · (· * ·) (· * ·) 1),
  p "-" 0 none minus, p "/" 1 none divide,
  p "%" 2 (some 2) fun h as => do
    let y ← int h (a as 1); if y = 0 then .error ⟨"arith-error", []⟩ else return .int (Int.tmod (← int h (a as 0)) y),
  p "mod" 2 (some 2) fun h as => do
    match ← h.num (a as 0), ← h.num (a as 1) with
    | .i x, .i y => if y = 0 then .error ⟨"arith-error", []⟩ else return .int (Int.fmod x y)
    | x, y => let (x, y) := (x.toFloat, y.toFloat); let r := x - y * (x / y).floor; return .flo r,
  p "1+" 1 (some 1) fun h as => Prim.arith h (· + ·) (· + ·) (a as 0) (.ofNat 1),
  p "1-" 1 (some 1) fun h as => Prim.arith h (· - ·) (· - ·) (a as 0) (.ofNat 1),
  p "=" 1 none (cmpN · .numEq), p "<" 1 none (cmpN · .lt), p "<=" 1 none (cmpN · .le),
  p ">" 1 none (cmpN · .gt), p ">=" 1 none (cmpN · .ge),
  p "/=" 2 (some 2) fun h as => do return bool (match ← h.num (a as 0), ← h.num (a as 1) with
    | .i x, .i y => x != y | x, y => x.toFloat != y.toFloat),
  p "max" 1 none (extreme · fun x r => numLt r x), p "min" 1 none (extreme · numLt),
  p "abs" 1 (some 1) fun h as => do return match ← h.num (a as 0) with | .i n => .int n.natAbs | .f x => .flo x.abs,
  p "logand" 0 none (bits · (· &&& ·) (· && ·) (-1)), p "logior" 0 none (bits · (· ||| ·) (· || ·) 0),
  p "logxor" 0 none (bits · (· ^^^ ·) (· != ·) 0),
  p "lognot" 1 (some 1) fun h as => do return .int (-(← int h (a as 0)) - 1),
  p "ash" 2 (some 2) fun h as => do
    let x ← int h (a as 0); let n ← int h (a as 1)
    if n ≥ 0 then return .int (x * 2 ^ n.toNat) else return .int (Int.fdiv x (2 ^ n.natAbs)),
  p "logcount" 1 (some 1) fun h as => do
    let x ← int h (a as 0); let n := (if x < 0 then -x - 1 else x).toNat
    return .int ((List.range (n.log2 + 1)).filter (n.testBit ·)).length,
  p "logb" 1 (some 1) fun h as => do return match ← h.num (a as 0) with
    | .i n => .int n.natAbs.log2 | .f x => let (m, e) := FloatText.parts x.abs; .int (m.log2 + e),
  p "truncate" 1 (some 2) (roundWith · Int.tdiv trunc), p "floor" 1 (some 2) (roundWith · Int.fdiv Float.floor),
  p "ceiling" 1 (some 2) (roundWith · (fun x y => -(Int.fdiv (-x) y)) Float.ceil), p "round" 1 (some 2) (roundWith · roundI rint),
  ⟨"ffloor", 1, some 1, fl1 Float.floor, false⟩, ⟨"fceiling", 1, some 1, fl1 Float.ceil, false⟩,
  ⟨"fround", 1, some 1, fl1 rint, false⟩, ⟨"ftruncate", 1, some 1, fl1 trunc, false⟩,
  ⟨"float", 1, some 1, fl1 id, false⟩, ⟨"sqrt", 1, some 1, fl1 Float.sqrt, false⟩, ⟨"exp", 1, some 1, fl1 Float.exp, false⟩,
  ⟨"sin", 1, some 1, fl1 Float.sin, false⟩, ⟨"cos", 1, some 1, fl1 Float.cos, false⟩, ⟨"tan", 1, some 1, fl1 Float.tan, false⟩,
  ⟨"asin", 1, some 1, fl1 Float.asin, false⟩, ⟨"acos", 1, some 1, fl1 Float.acos, false⟩,
  p "atan" 1 (some 2) fun h as => do
    let y := (← h.num (a as 0)).toFloat
    if (a as 1).isNil then return .flo y.atan else return .flo (Float.atan2 y (← h.num (a as 1)).toFloat),
  p "log" 1 (some 2) fun h as => do
    let x := (← h.num (a as 0)).toFloat
    if (a as 1).isNil then return .flo x.log else
    let b := (← h.num (a as 1)).toFloat
    return .flo (if b == 10 then x.log10 else if b == 2 then x.log2 else x.log / b.log),
  p "expt" 2 (some 2) expt,
  p "isnan" 1 (some 1) fun h as => do return bool (← h.num (a as 0)).toFloat.isNaN,
  p "copysign" 2 (some 2) fun h as => do
    let x := (← h.num (a as 0)).toFloat; let y := (← h.num (a as 1)).toFloat
    return .flo (if (x.toBits >>> 63) == (y.toBits >>> 63) then x else -x),
  p "ldexp" 2 (some 2) fun h as => do return .flo (Float.scaleB (← h.num (a as 0)).toFloat (← int h (a as 1))),
  p "number-to-string" 1 (some 1) fun h as => do return .str (← numToStr h (a as 0)),
  p "string-to-number" 1 (some 2) strToNum,
  -- Strings
  p "concat" 0 none cat, p "substring" 1 (some 3) substring, p "substring-no-properties" 1 (some 3) fun h as => do
    let s ← str h (a as 0); let (i, j) ← range h s.size (a as 0) (a as 1) (a as 2); return .chars (s.extract i j),
  p "string-equal" 2 (some 2) fun h as => do return bool ((← strSym h (a as 0)) == (← strSym h (a as 1))),
  p "string-lessp" 2 (some 2) fun h as => do return bool (cmpStr (← strSym h (a as 0)) (← strSym h (a as 1)) < 0),
  p "%string-compare" 3 (some 3) fun h as => do return .int (cmpStr (← strSym h (a as 0)) (← strSym h (a as 1)) (!(a as 2).isNil)),
  p "string-search" 2 (some 3) fun h as => do
    let s ← str h (a as 1); let i ← if (a as 2).isNil then pure 0 else nat h (a as 2)
    if i > s.size then .error (.range [.v (a as 2)]) else
    return match search (← str h (a as 0)) s i with | some k => .int k | none => nil,
  p "string-prefix-p" 2 (some 3) fun h as => do
    let p ← str h (a as 0); let s ← str h (a as 1); let s := s.extract 0 p.size
    return bool (p.size == s.size && cmpStr p s ((!(a as 2).isNil)) == 0),
  p "string-suffix-p" 2 (some 3) fun h as => do
    let p ← str h (a as 0); let s ← str h (a as 1)
    return bool (p.size ≤ s.size && cmpStr p (s.extract (s.size - p.size) s.size) ((!(a as 2).isNil)) == 0),
  p "%string-trim" 2 (some 2) fun h as => do
    let s ← str h (a as 0); let k := (a as 1).toNat
    let r := if k = 0 then trimL (trimR s) else if k = 1 then trimL s else trimR s
    let i := if k = 2 || r.isEmpty then 0 else s.size - (trimL s).size
    return if isBytes h (a as 0) then .pstr r (.v .t) else Props.text r (Props.part h (a as 0) i (i + r.size)),
  p "string-to-list" 1 (some 1) fun h as => do return .list (((← str h (a as 0)).map fun c : Nat => Tree.int c).toList),
  p "string-to-char" 1 (some 1) fun h as => do return .int ((← str h (a as 0)).getD 0 0),
  p "char-to-string" 1 (some 1) fun h as => do return .chars #[← nat h (a as 0)],
  p "string" 0 none fun h as => do return .chars (← as.mapM (nat h)),
  p "make-string" 2 (some 3) fun h as => do return .chars (Array.replicate (← nat h (a as 0)) (← nat h (a as 1))),
  p "string-width" 1 (some 3) fun h as => do return .int ((← str h (a as 0)).foldl (fun n c => n + Chars.width c) 0),
  p "char-width" 1 (some 1) fun h as => do return .int (Chars.width (← nat h (a as 0))),
  p "string-bytes" 1 (some 1) fun h as => do 
    let s ← str h (a as 0)
    -- A byte among characters takes two.
    return .int ((Chars.encode s (isBytes h (a as 0))).size + (if isBytes h (a as 0) then 0 else (s.filter (· ≥ Chars.rawByte)).size)),
  p "multibyte-string-p" 1 (some 1) fun h as => match h.get (a as 0) with | .str s q => .ok (bool (q != .t && s.any (· > 127))) | _ => .ok nil,
  -- The bytes of a string in UTF-8; and the characters of a string of bytes, or with a second argument
  -- each byte as it is.
  p "%to-bytes" 1 (some 2) fun h as => do
    let s ← str h (a as 0)
    if !s.any (· > 127) || isBytes h (a as 0) then return .v (a as 0)
    return .pstr ((Chars.encode s (!(a as 1).isNil)).data.map (·.toNat)) (.v .t),
  p "%from-bytes" 1 (some 2) fun h as => do
    let s ← str h (a as 0)
    return if !(a as 1).isNil then .chars (if isBytes h (a as 0) then Chars.widen s else s) else .chars (Chars.decode (Chars.encode s (isBytes h (a as 0)))),
  p "upcase" 1 (some 1) (caseWith · (·.map Chars.upcase) Chars.upcase),
  p "downcase" 1 (some 1) (caseWith · (·.map Chars.downcase) Chars.downcase),
  p "capitalize" 1 (some 1) (caseWith · (capitalize · true) Chars.upcase),
  p "upcase-initials" 1 (some 1) (caseWith · (capitalize · false) Chars.upcase),
  p "copy-sequence" 1 (some 1) fun h as => do
    match h.get (a as 0) with
    | .str s p => return if p.isNil then .chars s else .pstr s (.v p)
    | .vec s => return .vec (s.toList.map .v)
    | .record s => return .record (s.toList.map .v)
    | _ => return .list (← elems h (a as 0)).toList,
  -- Vectors, records
  ⟨"vector", 0, none, .fn vec, false⟩, ⟨"record", 1, none, .fn record, false⟩,
  ⟨"make-vector", 2, some 2, .f2 fun h n v _ sv => match nat h n with
    | .ok n => vec h (Array.replicate n v) (fun x hx => (Array.mem_replicate.1 hx).2 ▸ sv) | .error e => e.raise, false⟩,
  p "vconcat" 0 none fun h as => do
    return .vec (← as.foldlM (init := #[]) fun r v => do return r ++ (← elems h v)).toList,
  ⟨"aref", 2, some 2, .f2 fun h v i s _ => Prim.aref h v i s, false⟩,
  ⟨"aset", 3, some 3, .f3 fun h v i x _ _ sx => aset h v i x sx, false⟩,
  -- Char-tables as what they are, records.
  p "%ct-slot" 2 (some 2) fun h as => match h.get (a as 0) with
    | .record r => if Prim.isCharTable h r then .ok (.v (r.getD (a as 1).toNat .nil)) else .error (.wrongType "char-table-p" (a as 0))
    | _ => .error (.wrongType "char-table-p" (a as 0)),
  ⟨"%ct-put", 3, some 3, .f3 fun h v i x _ _ sx => match h.get v with
    | .record r => if Prim.isCharTable h r then forgetSyntax fun _ le => .wrote v (asetF i.toNat x) x x (asetF_ok _ _) (le _ sx) (le _ sx) x (le _ sx) else (Err.wrongType "char-table-p" v).raise
    | _ => (Err.wrongType "char-table-p" v).raise, false⟩,
  ⟨"%ct-set", 4, some 4, .fn fun h as sa => charTableSet h (as.getD 0 .nil) (as.getD 1 .nil).toNat (as.getD 2 .nil).toNat (as.getD 3 .nil) (sa.getD _), false⟩,
  -- Hash tables
  ⟨"make-hash-table", 0, none, .fn fun h as _ => makeHash h as, false⟩,
  ⟨"gethash", 2, some 3, .f3 fun h k v d _ sv sd => gethash h k v d sv sd, false⟩,
  ⟨"puthash", 3, some 3, .f3 fun h k x v sk sx _ => puthash h k x v sk sx, false⟩,
  ⟨"remhash", 2, some 2, .f2 fun h k v _ _ => remhash h k v, false⟩,
  ⟨"clrhash", 1, some 1, .f1 fun h v sv => match tbl h v with
    | .ok _ => .wrote v Tbl.clearF .nil .nil Tbl.clearF_ok h.safe_nil h.safe_nil v sv
    | .error e => e.raise, false⟩,
  p "hash-table-count" 1 (some 1) fun h as => do return .int (← tbl h (a as 0)).live,
  p "hash-table-test" 1 (some 1) fun h as => do
    return .sym (match (← tbl h (a as 0)).test with | 0 => "eq" | 1 => "eql" | _ => "equal"),
  p "%hash-keys" 1 (some 1) fun h as => do return .list ((← tbl h (a as 0)).entries.toList.map (.v ·.1)),
  p "hash-table-values" 1 (some 1) fun h as => do return .list ((← tbl h (a as 0)).entries.toList.map (.v ·.2)),
  p "sxhash-equal" 1 (some 1) fun h as => .ok (.int (Equal.hash h 2 (a as 0))),
  p "sxhash-eq" 1 (some 1) fun h as => .ok (.int (Equal.hash h 0 (a as 0))),
  p "sxhash-eql" 1 (some 1) fun h as => .ok (.int (Equal.hash h 1 (a as 0)))
]

end PD
