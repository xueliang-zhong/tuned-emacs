import Lemacs.Buffer
/-!
# Text properties

A string or a buffer holds a list of intervals `(START END . PLIST)`, in order, or `nil`.  Here
they are read into an array, changed as plain data, and described as a tree again.  A buffer with
properties logs its edits; the intervals are brought up to date when somebody asks.
-/

open Heap
namespace Props

structure Iv where
  s : Nat
  e : Nat
  pl : Array (Val × Val)

abbrev Ivs := Array Iv

def readPlist (h : Heap) (v : Val) : Array (Val × Val) :=
  let l := (h.walk v).elems
  (Array.range (l.size / 2)).map fun i => (l.getD (2 * i) .nil, l.getD (2 * i + 1) .nil)

def read (h : Heap) (v : Val) : Ivs :=
  if v.isNil then #[] else
  (h.walk v).elems.filterMap fun x => match h.get x with
    | .cons s r => match h.get r with
      | .cons e pl => some ⟨s.toNat, e.toNat, readPlist h pl⟩
      | _ => none
    | _ => none

def samePl (a b : Array (Val × Val)) : Bool := a.size == b.size && a.all fun x => b.contains x

/-- Leave out what is empty, and join neighbours that say the same. -/
def norm (l : Ivs) : Ivs := l.foldl (init := #[]) fun o i =>
  if i.s ≥ i.e || i.pl.isEmpty then o else
  match o.back? with
  | some p => if p.e == i.s && samePl p.pl i.pl then o.pop.push { p with e := i.e } else o.push i
  | none => o.push i

def tree (l : Ivs) : Tree := .list (l.toList.map fun i =>
  .cons (.int i.s) (.cons (.int i.e) (.list (i.pl.toList.flatMap fun (k, v) => [.v k, .v v]))))

/-- The part from `i` to `j`, moved to start at `at_`. -/
def slice (l : Ivs) (i j : Nat) (at_ : Nat := 0) : Ivs := l.filterMap fun x =>
  let s := max x.s i; let e := min x.e j
  if s < e then some ⟨s - i + at_, e - i + at_, x.pl⟩ else none

/-- Text of length `n` came in at `p`: it has no properties of its own. -/
def inserted (l : Ivs) (p n : Nat) : Ivs := l.flatMap fun x =>
  if p ≤ x.s then #[⟨x.s + n, x.e + n, x.pl⟩] else if p ≥ x.e then #[x] else #[⟨x.s, p, x.pl⟩, ⟨p + n, x.e + n, x.pl⟩]
def deleted (l : Ivs) (p n : Nat) : Ivs := l.filterMap fun x =>
  let f (q : Nat) := if q ≤ p then q else if q ≤ p + n then p else q - n
  if f x.s < f x.e then some ⟨f x.s, f x.e, x.pl⟩ else none

def replay (l : Ivs) (log : Array (Nat × Nat × Nat)) : Ivs :=
  norm (log.foldl (fun l (p, d, i) => let l := if d = 0 then l else deleted l p d; if i = 0 then l else inserted l p i) l)

/-- Change the properties between `s` and `e`, also where there are none yet. -/
def change (l : Ivs) (s e : Nat) (f : Array (Val × Val) → Array (Val × Val)) : Ivs :=
  let (o, at_) := l.foldl (init := (#[], s)) fun (o, at_) x =>
    let o := if x.s < s then o.push ⟨x.s, min x.e s, x.pl⟩ else o
    let a := max x.s s; let b := min x.e e
    let o := if a < b && at_ < a then o.push ⟨at_, a, f #[]⟩ else o
    let o := if a < b then o.push ⟨a, b, f x.pl⟩ else if x.s ≥ e && at_ < e then o.push ⟨at_, e, f #[]⟩ else o
    let at_ := if a < b then b else if x.s ≥ e then max at_ e else at_
    (if x.e > e then o.push ⟨max x.s e, x.e, x.pl⟩ else o, at_)
  norm (if at_ < e then o.push ⟨at_, e, f #[]⟩ else o)

/-- Set one property: in place, or in front as Emacs does. -/
def put (pl : Array (Val × Val)) (k v : Val) : Array (Val × Val) :=
  match pl.findIdx? (·.1 == k) with
  | some i => pl.setIfInBounds i (k, v)
  | none => #[(k, v)] ++ pl
def putAll (new pl : Array (Val × Val)) : Array (Val × Val) := new.foldl (fun pl (k, v) => put pl k v) pl

/-- Properties of a string, or of a buffer with its log taken into account. -/
def of (h : Heap) (v : Val) : Ivs := match h.get v with
  | .str _ p => read h p
  | .buf b p => if b.log.isEmpty then read h p else replay (read h p) b.log
  | _ => #[]

def setF (v : Val) : Obj → Obj
  | .str s _ => .str s v
  | .buf b _ => .buf { b with track := !v.isNil, log := #[] } v
  | o => o
theorem setF_ok (v) : HD.Changes (setF v) v v :=
  ⟨fun o => by cases o <;> rfl, fun o c => by cases o <;> simp only [setF, Obj.child] <;> grind⟩

/-- Store intervals in a string or buffer. -/
def store {h : Heap} (x : Val) (l : Ivs) (r : Val) (sr : h.Safe r) : Out h :=
  let ⟨(h1, p), l1, sp⟩ := h.build (if l.isEmpty then .v .nil else tree l)
  (Out.wrote (h := h1) x (setF p) p p (setF_ok p) sp sp r (l1 _ sr)).after l1

/-- A string with properties, if there are any. -/
def text (s : Array Nat) (l : Ivs) : Tree := let l := norm l; if l.isEmpty then .chars s else .pstr s (tree l)

end Props
