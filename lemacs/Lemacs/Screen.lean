import Lemacs.Props
import Lemacs.Chars
/-!
# Lines of a window as text for a terminal

`rows` lays out the text of a buffer from a position on: it wraps or cuts long lines, expands tabs,
shows control characters as `^X`, leaves out what is hidden, and colors by faces.  A row is a string
with escape sequences that fills the width of the window, so rows can be compared and written one by
one.  It is plain computation; `edit.el` decides what to show and writes only what has changed.
-/

namespace Screen

/-- Text from `s` to `e` with the attributes `sgr`; later ones win. -/
structure Span where
  s : Nat
  e : Nat
  sgr : Array Nat

structure Extra where
  pos : Nat
  text : Array Nat
  sgr : Array Nat

structure In where
  buf : Buf
  start : Nat
  width : Nat
  height : Nat
  /-- Columns cut off on the left, or `none` to wrap long lines. -/
  cut : Option Nat
  tab : Nat
  point : Nat
  /-- Colors of the text, in order and without overlap. -/
  text : Array Span
  /-- Overlays, the most important last. -/
  over : Array Span
  hidden : Array (Nat × Nat)
  extra : Array Extra

structure Out where
  rows : Array (Array Nat) := #[]
  row : Array Nat := #[]
  col : Nat := 0
  /-- Column in the line, for tabs and for lines that are cut. -/
  line : Nat := 0
  sgr : Array Nat := #[]
  cursor : Option (Nat × Nat) := none
  /-- The next span of the text to look at. -/
  next : Nat := 0

def esc (sgr : Array Nat) : Array Nat := if sgr.isEmpty then #[27, 91, 109] else (#[27, 91, 48, 59] ++ sgr).push 109

def color (o : Out) (sgr : Array Nat) : Out := if o.sgr == sgr then o else { o with row := o.row ++ esc sgr, sgr }

/-- Finish a row: fill it up with blanks. -/
def endRow (i : In) (o : Out) : Out :=
  let o := color o #[]
  { o with rows := o.rows.push (o.row ++ Array.replicate (i.width - o.col) 32), row := #[], col := 0 }

/-- The colors at `p`; `next` is moved past the spans before `p`. -/
def sgrAt (i : In) (p : Nat) : (fuel next : Nat) → Array Nat × Nat
  | 0, n => (#[], n)
  | f + 1, n =>
    match i.text[n]? with
    | some x => if x.e ≤ p then sgrAt i p f (n + 1) else if x.s ≤ p then (x.sgr, n) else (#[], n)
    | none => (#[], n)

def join (a b : Array Nat) : Array Nat := if a.isEmpty then b else if b.isEmpty then a else a.push 59 ++ b

/-- Put a glyph `g` of `w` columns.  `last` says that nothing follows it in its line. -/
def put (i : In) (sgr g : Array Nat) (w : Nat) (last : Bool) (o : Out) : Out :=
  match i.cut with
  | some k =>
    let o' := { o with line := o.line + w }
    if o.line < k ∨ o.col ≥ i.width then o'
    else if o.col + w > i.width ∨ (o.col + w = i.width ∧ !last) then
      -- The last column says that there is more.
      let o' := color o' #[]
      { o' with row := (o'.row ++ Array.replicate (i.width - o.col - 1) 32).push 36, col := i.width }
    else let o' := color o' sgr; { o' with row := o'.row ++ g, col := o.col + w }
  | none =>
    let o := if o.col + w > i.width ∨ (o.col + w = i.width ∧ !last) then
        let o := color o #[]
        endRow i { o with row := (o.row ++ Array.replicate (i.width - o.col - 1) 32).push 92, col := i.width }
      else o
    let o := color o sgr
    { o with row := o.row ++ g, col := o.col + w, line := o.line + w }

/-- What a character looks like, and how wide it is. -/
def glyph (tab line c : Nat) : Array Nat × Nat :=
  if c = 9 then let n := tab - line % tab; (Array.replicate n 32, n)
  else if c < 32 then (#[94, c + 64], 2) else if c = 127 then (#[94, 63], 2)
  else if 128 ≤ c ∧ c < 160 then (#[92] ++ ((Nat.toDigits 8 c).map Char.toNat).toArray, 4)
  else if c ≥ 0x110000 then (#[63], 1)
  else (#[c], Chars.width c)

def go (i : In) (stop : Nat) : (fuel p : Nat) → Out → Nat × Out
  | 0, p, o => (p, o)
  | f + 1, p, o =>
    if o.rows.size ≥ i.height then (p, o) else
    let o := i.extra.foldl (init := o) fun o x =>
      if x.pos = p then x.text.foldl (init := o) fun o c =>
        if c = 10 then { endRow i o with line := 0 } else let (g, w) := glyph i.tab o.line c; put i x.sgr g w true o
      else o
    match i.hidden.find? fun (a, b) => a ≤ p && p < b with
    | some (_, b) =>
      let o := if o.cursor.isNone ∧ i.point ≥ p ∧ i.point < b then { o with cursor := some (o.rows.size, o.col) } else o
      go i stop f (max b (p + 1)) o
    | none =>
    let c := i.buf.at_ p
    let ended := p ≥ stop
    let (g, w) := if ended ∨ c = 10 then (#[], 0) else glyph i.tab o.line c
    let last := p + 1 ≥ stop ∨ i.buf.at_ (p + 1) = 10
    -- A character that goes to the next row takes the cursor along.
    let wraps := i.cut.isNone ∧ w > 0 ∧ (o.col + w > i.width ∨ (o.col + w = i.width ∧ !last))
    let o := if o.cursor.isNone ∧ i.point = p then
        { o with cursor := some (if wraps then (o.rows.size + 1, 0) else if o.col ≥ i.width then (if i.cut.isNone then (o.rows.size, i.width - 1) else (o.rows.size, i.width - 1)) else (o.rows.size, o.col)) }
      else o
    if ended then (p, endRow i o)
    else if c = 10 then go i stop f (p + 1) { endRow i o with line := 0 }
    else
      let (base, next) := sgrAt i p (i.text.size + 1) o.next
      let sgr := i.over.foldl (init := base) fun r x => if x.s ≤ p ∧ p < x.e then join r x.sgr else r
      go i stop f (p + 1) (put i sgr g w last { o with next })

/-- The rows from `i.start` on, where they end in the buffer, and the place of the cursor. -/
def rows (i : In) : Nat × Option (Nat × Nat) × Array (Array Nat) :=
  let stop := i.buf.zv
  let (p, o) := go i stop (stop + 2) i.start {}
  let blank := Array.replicate i.width 32
  let cur := match o.cursor with | some (r, c) => if r < i.height then some (r, c) else none | none => none
  (p, cur, (o.rows ++ Array.replicate (i.height - o.rows.size) blank).extract 0 i.height)

end Screen
