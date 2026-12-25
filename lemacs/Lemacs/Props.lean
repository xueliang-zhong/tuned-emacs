import Lemacs.Buffer
import Lemacs.Ops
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

/-- How many hints begin at `i` or before. -/
def upTo (l : Array (Nat × Val)) (i : Nat) : (fuel lo hi : Nat) → Nat
  | 0, lo, _ => lo
  | f + 1, lo, hi => if hi ≤ lo then lo else
    let m := (lo + hi) / 2
    if (l.getD m (0, .nil)).1 ≤ i then upTo l i f (m + 1) hi else upTo l i f lo m

/-- Remember places in the list. -/
def hinting {h : Heap} (key : Val) (l : Array (Nat × Val)) : Out h → Out h
  | .ok h1 v l0 s => (Out.val (h := h1.setHint key l) v ((h1.setHint_ext ..).le _ s)).after ((h1.setHint_ext ..).le) |>.after l0
  | r => r

/-- Remember the ranges with a syntax of their own. -/
def marking {h : Heap} (key : Val) (l : Array (Nat × Nat × Val)) : Out h → Out h
  | .ok h1 v l0 s => (Out.val (h := h1.setMarks key l) v ((h1.setMarks_ext ..).le _ s)).after ((h1.setMarks_ext ..).le) |>.after l0
  | r => r

/-- What a property list says about syntax: the property itself, or the symbol that is the category. -/
def markOf (pl : Array (Val × Val)) : Val :=
  match pl.find? (·.1 == S.syntaxTable) with
  | some (_, v) => if v.isNil then other else v
  | none => other
where other := match pl.find? (·.1 == S.category) with | some (_, v) => v | none => .nil

/-- The ranges with a syntax of their own. -/
def marks (l : Ivs) : Array (Nat × Nat × Val) :=
  l.filterMap fun i => let v := markOf i.pl; if v.isNil then none else some (i.s, i.e, v)

/-- Store intervals in a string or buffer. -/
def store {h : Heap} (x : Val) (l : Ivs) (r : Val) (sr : h.Safe r) : Out h :=
  let ⟨(h1, p), l1, sp⟩ := h.build (if l.isEmpty then .v .nil else tree l)
  marking .nil #[] <| hinting .nil #[] (Out.wrote (h := h1) x (setF p) p p (setF_ok p) sp sp r (l1 _ sr)) |>.after l1

/-! The list itself, read only as far as the question goes. -/

/-- The first interval of a list, and the rest. -/
def next? (h : Heap) (v : Val) : Option (Nat × Nat × Val × Val) :=
  match h.get v with
  | .cons x r => match h.get x with
    | .cons s q => match h.get q with
      | .cons e pl => some (s.toNat, e.toNat, pl, r)
      | _ => none
    | _ => none
  | _ => none

/-- Where to start in the list `p` to look for `i`: at the last hint before it.  Hints are kept right by
the only function that links cells (`changeBuffer`) and dropped with the list. -/
def near (h : Heap) (p : Val) (i : Nat) : Val :=
  if p.isNil || h.1.hintKey != p then p else
  let n := upTo h.1.hints i 64 0 h.1.hints.size
  if n = 0 then p else (h.1.hints.getD (n - 1) (0, p)).2

/-- The hints for the list `p` with the cell `c` among them, unless one is close before it. -/
def noted (h : Heap) (p c : Val) : Array (Nat × Val) :=
  let l := if h.1.hintKey == p then h.1.hints else #[]
  match next? h c with
  | some (s, _) =>
    let n := upTo l s 64 0 l.size
    if n > 0 && (l.getD (n - 1) (0, .nil)).1 + 100 > s then l else l.insertIdx! n (s, c)
  | none => l

/-- The last cell that begins at `i` or before, from the cell `v` on, and how far it was. -/
def seek (h : Heap) (i : Nat) : (fuel : Nat) → (v : Val) → (n : Nat) → Val × Nat
  | 0, v, n => (v, n)
  | f + 1, v, n => match h.get v with
    | .cons _ r => (match h.get r with
      | .cons x _ => (match h.get x with
        | .cons s _ => if s.toNat ≤ i then seek h i f r (n + 1) else (v, n)
        | _ => (v, n))
      | _ => (v, n))
    | _ => (v, n)

/-- The list of an object whose log is empty: nothing has to be brought up to date first. -/
def clean? (h : Heap) (v : Val) : Option Val := match h.get v with
  | .str _ p => some p
  | .buf b p => if b.log.isEmpty then some p else none
  | _ => none

/-- The property list at `i`. -/
def find (h : Heap) (i : Nat) : (fuel : Nat) → Val → Val
  | 0, _ => .nil
  | f + 1, v => match next? h v with
    | some (s, e, pl, r) => if s ≤ i ∧ i < e then pl else if s > i then .nil else find h i f r
    | none => .nil

/-- The part of an object's properties between `i` and `j`, moved to start at `at_`.  Without a log
only that part is read. -/
def part (h : Heap) (v : Val) (i j : Nat) (at_ : Nat := 0) : Ivs :=
  let rec go : (fuel : Nat) → Val → Ivs → Ivs
    | 0, _, o => o
    | f + 1, v, o => match next? h v with
      | some (s, e, pl, r) =>
        if s ≥ j then o else if e ≤ i then go f r o else go f r (o.push ⟨max s i - i + at_, min e j - i + at_, readPlist h pl⟩)
      | none => o
  match clean? h v with
  | some p => go (h.1.objs.size + 1) (near h p i) #[]
  | none => slice (of h v) i j at_

/-- The first place after `i` and before `size` where the properties are no longer the `same`. -/
def cutAfter (h : Heap) (same : Array (Val × Val) → Array (Val × Val) → Bool) (i size : Nat) :
    (fuel : Nat) → Val → (here : Array (Val × Val)) → (last : Nat) → Option Nat
  | 0, _, _, _ => none
  | f + 1, v, here, last =>
    let gap := i < last ∧ last < size ∧ same here #[] = false
    match next? h v with
    | none => if gap then some last else none
    | some (s, e, pl, r) =>
      if e ≤ i then cutAfter h same i size f r here last
      else if s ≤ i then cutAfter h same i size f r (readPlist h pl) e
      else if last < s ∧ gap then some last
      else if s ≥ size then none
      else if same here (readPlist h pl) then cutAfter h same i size f r here e else some s

/-- The last place before `i` and after 0 where the properties are no longer the `same`. -/
def cutBefore (l : Ivs) (same : Array (Val × Val) → Array (Val × Val) → Bool) (i : Nat) : Option Nat :=
  let at_ (q : Nat) := ((l.find? fun x => x.s ≤ q && q < x.e).map (·.pl)).getD #[]
  let here := at_ (i - 1)
  (l.foldr (init := (none, i)) fun x (r, last) =>
    if r.isSome || x.s ≥ i then (r, last) else
    -- `last` is where the interval after this one starts.
    if x.e < last && x.e < i && last < i && !same here #[] then (some last, x.s)
    else if x.e < i && !same here x.pl then (some x.e, x.s)
    else (none, x.s)) |> fun (r, last) => r <|> (if 0 < last ∧ last < i ∧ !same here #[] then some last else none)

/-- Change the properties of a buffer between `s` and `e`.  Only the cells around that place are made
anew and linked into the list, which belongs to the buffer alone. -/
def changeBuffer (h : Heap) (bv p : Val) (s e : Nat) (f : Array (Val × Val) → Array (Val × Val)) : Out h :=
  let known := !p.isNil && h.1.hintKey == p
  -- The last hint whose interval ends before the place: that cell stays.
  let n := if known && s > 0 then upTo h.1.hints (s - 1) 64 0 h.1.hints.size else 0
  let (v0, prev0) : Val × Val := (List.range (min n 4)).findSome? (fun k =>
    let c := (h.1.hints.getD (n - 1 - k) (0, .nil)).2
    match next? h c with | some (_, b, _, r) => if b < s then some (r, c) else none | none => none) |>.getD (p, .nil)
  let (prev, old, rest) := around (h.1.objs.size + 1) v0 prev0 #[]
  let new := change old s e f
  let same := old.size == new.size && (old.zip new).all fun (x, y) => x.s == y.s && x.e == y.e && samePl x.pl y.pl
  if same then .bool false else
  -- The cells that go are those of `old`, which begin after `prev` and not after `e`.
  let l := if prev.isNil then (if known then h.1.hints else #[]) else noted h p prev
  let from_ := match next? h prev with | some (a, _) => upTo l a 64 0 l.size | none => 0
  let l := l.extract 0 from_ ++ l.extract (upTo l e 64 0 l.size) l.size
  let ⟨(h1, x), l1, sx⟩ := h.build (new.foldr (init := .v rest) fun i t =>
    .cons (.cons (.int i.s) (.cons (.int i.e) (.list (i.pl.toList.flatMap fun (k, v) => [.v k, .v v])))) t)
  -- Faces come and go often; what counts for syntax is left alone then.
  let marked := !p.isNil && h.1.marksKey == p
  let ms := if marked then
      let (a, b) := (marks old, marks new)
      if a.isEmpty && b.isEmpty then h.1.marks_ else
      let from_ := (old.getD 0 ⟨s, e, #[]⟩).s; let to := (old.back?.getD ⟨s, e, #[]⟩).e
      (h.1.marks_.filter fun m => m.2.1 ≤ from_) ++ b ++ h.1.marks_.filter fun m => to ≤ m.1
    else h.1.marks_
  marking (if marked && prev.isNil then x else h.1.marksKey) ms <| hinting (if prev.isNil then x else p) l (if prev.isNil then Out.wrote (h := h1) bv (setF x) x x (setF_ok x) sx sx .t (h1.safe_bool true)
   else Out.wrote (h := h1) prev (Prim.setCdrF x) x x (Prim.setCdrF_ok x) sx sx .t (h1.safe_bool true)) |>.after l1
where
  /-- The cell before the place, the intervals that touch it, and the list after them. -/
  around : (fuel : Nat) → (v prev : Val) → Ivs → Val × Ivs × Val
    | 0, v, prev, l => (prev, l, v)
    | n + 1, v, prev, l => match next? h v with
      | none => (prev, l, v)
      | some (a, b, pl, r) =>
        if b < s then around n r v l
        else if a > e then (prev, l, v)
        else around n r prev (l.push ⟨a, b, readPlist h pl⟩)

/-- The cell where the place `i` of an object is, or nothing when the log comes first; and whether to
remember it, with the list it is in.  This is asked before the heap changes. -/
def place (h : Heap) (v : Val) (i : Nat) : Option Val × Bool × Val :=
  match clean? h v with
  | some p =>
    let (c, n) := seek h i (h.1.objs.size + 1) (near h p i) 0
    (some c, n > 16 && (match h.get v with | .buf .. => true | _ => false), p)
  | none => (none, false, .nil)

/-- A string with properties, if there are any. -/
def text (s : Array Nat) (l : Ivs) : Tree := let l := norm l; if l.isEmpty then .chars s else .pstr s (tree l)

end Props
