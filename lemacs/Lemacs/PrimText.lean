import Lemacs.PrimData
import Lemacs.Regex
import Lemacs.Syntax
import Lemacs.Screen
import Lemacs.Buffer
/-! # Primitives on text: searching, formatting, buffers -/

open Heap
namespace PT
open PD (a pure_ str int nat p bool nil)

variable (h : Heap)

/-! ## Formatting -/

structure Spec where
  minus : Bool := false
  plus : Bool := false
  space : Bool := false
  zero : Bool := false
  sharp : Bool := false
  width : Nat := 0
  prec : Option Nat := none

def textWidth (s : Array Nat) : Nat := s.foldl (fun n c => n + Chars.width c) 0

def pad (sp : Spec) (s : Array Nat) (numeric : Bool := false) : Array Nat :=
  let n := sp.width - textWidth s
  if n = 0 then s else
  if sp.minus then s ++ Array.replicate n 32
  else if sp.zero && numeric then
    -- Zeros go between the sign and the digits.
    let k := if s.getD 0 0 == 45 || s.getD 0 0 == 43 || s.getD 0 0 == 32 then 1 else 0
    s.extract 0 k ++ Array.replicate n 48 ++ s.extract k s.size
  else Array.replicate n 32 ++ s

def signed (sp : Spec) (neg : Bool) (body : String) : Array Nat :=
  Read.ofString ((if neg then "-" else if sp.plus then "+" else if sp.space then " " else "") ++ body)

def radix (b : Nat) (n : Nat) (upper : Bool) : String :=
  let s := String.ofList (Nat.toDigits b n)
  if upper then s.map Char.toUpper else s

/-- Where a padded text starts. -/
def padAt (sp : Spec) (s : Array Nat) : Nat := if sp.minus then 0 else sp.width - textWidth s

def directive (sp : Spec) (c : Nat) (v : Val) : Except Err (Array Nat) := do
  let number : Except Err Num := match h.num v with
    | .ok n => .ok n | .error _ => .error (.msg "Format specifier doesn’t match argument type")
  match Char.ofNat c with
  | 's' | 'S' =>
    let s := if c = 115 then Print.princ h v else Print.prin1 h v
    return pad sp (match sp.prec with | some k => s.extract 0 k | none => s)
  | 'c' => match ← number with
    | .i n => return pad sp #[n.toNat] | _ => throw (.msg "Format specifier doesn’t match argument type")
  | 'd' | 'o' | 'x' | 'X' =>
    let n ← match ← number with | .i n => pure n | .f x => PD.floatToInt PD.trunc x v
    let b := if c = 100 then 10 else if c = 111 then 8 else 16
    let ds := radix b n.natAbs (c = 88)
    let ds := match sp.prec with | some k => FloatText.padL ds k | none => ds
    let ds := if sp.sharp && n != 0 then (if c = 111 then "0" else if c = 120 then "0x" else if c = 88 then "0X" else "") ++ ds else ds
    return pad { sp with zero := sp.zero && sp.prec.isNone } (signed sp (n < 0) ds) true
  | 'f' | 'e' | 'g' =>
    let x := (← number).toFloat
    let y := x.abs
    let k := sp.prec.getD 6
    let body := if x.isNaN then "nan" else if x.isInf then "inf"
      else if c = 102 then FloatText.fixed y k else if c = 101 then FloatText.expForm y k else FloatText.general y k sp.sharp
    return pad { sp with zero := sp.zero && !x.isNaN && !x.isInf } (signed sp (x.toBits >>> 63 == 1) body) true
  | _ => throw (.msg "Invalid format operation %" )

/-- The text, the place in it of every character of the format, and the properties of arguments. -/
structure Fmt where
  o : Array Nat := #[]
  places : Array Nat := #[]
  ps : Props.Ivs := #[]

def Fmt.add (o : Fmt) (track : Bool) (n : Nat) (s : Array Nat) : Fmt :=
  match o with
  | ⟨o, places, ps⟩ =>
    let places := if track then places ++ Array.replicate n o.size else places
    ⟨o ++ s, places, ps⟩

def format (f : Array Nat) (args : Array Val) (track : Bool := false) : Except Err Fmt := go (f.size + 1) 0 0 {}
where
  spec : Nat → Nat → Spec → Spec × Nat
    | 0, i, sp => (sp, i)
    | n + 1, i, sp => match Char.ofNat (f.getD i 0) with
      | '-' => spec n (i + 1) { sp with minus := true }
      | '+' => spec n (i + 1) { sp with plus := true }
      | ' ' => spec n (i + 1) { sp with space := true }
      | '0' => spec n (i + 1) { sp with zero := true }
      | '#' => spec n (i + 1) { sp with sharp := true }
      | _ => (sp, i)
  go : Nat → (i k : Nat) → Fmt → Except Err Fmt
    | 0, _, _, o => .ok o
    | n + 1, i, k, o =>
      if i ≥ f.size then .ok o else
      let c := f.getD i 0
      if c ≠ 37 then go n (i + 1) k (o.add track 1 #[c]) else
      if f.getD (i + 1) 0 = 37 then go n (i + 2) k (o.add track 2 #[37]) else do
      -- `%3$s` picks an argument.
      let (num, j) := Regex.nat f (i + 1) 9 0
      let (k, i0) := if f.getD j 0 = 36 ∧ num > 0 then (num - 1, j + 1) else (k, i + 1)
      let (sp, i1) := spec 8 i0 {}
      let (w, i2) := Regex.nat f i1 9 0
      let (prec, i3) := if f.getD i2 0 = 46 then let (q, z) := Regex.nat f (i2 + 1) 9 0; (some q, z) else (none, i2)
      if i3 ≥ f.size then throw (.msg "Format string ends in middle of format specifier")
      if k ≥ args.size then throw (.msg "Not enough arguments for format string")
      let c := f.getD i3 0
      if !(c = 115 ∨ c = 83 ∨ c = 99 ∨ c = 100 ∨ c = 111 ∨ c = 120 ∨ c = 88 ∨ c = 102 ∨ c = 101 ∨ c = 103) then
        throw (.msg s!"Invalid format operation %{Char.ofNat c}")
      let s ← directive h { sp with width := w, prec } c (args.getD k .nil)
      let o := if track && c = 115 then
          let v := args.getD k .nil
          let l := Props.of h v
          if l.isEmpty then o else
          let t := (Print.princ h v).extract 0 (prec.getD (2 ^ 60))
          -- Blanks added on the right continue the last interval.
          let l := if sp.minus then l.map fun x => if x.e ≥ t.size then { x with e := s.size } else x else l
          { o with ps := o.ps ++ Props.slice l 0 (if sp.minus then s.size else t.size) (o.o.size + padAt { sp with width := w } t) }
        else o
      go n (i3 + 1) (k + 1) (o.add track (i3 + 1 - i) s)

/-! ## The current buffer -/

/-- `v`, or `nil` should it not be safe. -/
def orNil (v : Val) : Val := if h.Safe v then v else .nil
theorem orNil_safe (v) : h.Safe (orNil h v) := by
  unfold orNil; split
  · assumption
  · exact h.safe_nil

def cur : Val := orNil h (match h.get S.currentBuffer with | .sym _ v .. => v | _ => .nil)
theorem cur_safe : h.Safe (cur h) := orNil_safe h _
def fold : Bool := match h.get S.caseFold with | .sym _ v .. => !v.isNil | _ => true

def buf : Except Err Buf := match h.get (cur h) with | .buf b _ => .ok b | _ => .error (.msg "No current buffer")

@[inline] def bufF (f : Buf → Buf) : Obj → Obj | .buf b p => .buf (f b) p | o => o
theorem bufF_ok (f) : HD.Changes (bufF f) (.ofNat 0) (.ofNat 0) :=
  ⟨fun o => by cases o <;> rfl, fun o c => by cases o <;> simp only [bufF, Obj.child] <;> exact .inl⟩

/-- Change the current buffer. -/
@[inline] def edit {h : Heap} (f : Buf → Buf) (v : Val := .nil) (s : h.Safe v := by exact h.safe_nil) : Out h :=
  .poked (cur h) (bufF f) (bufF_ok f) v s

/-- A position argument, counted from 0 and inside the accessible part. -/
def pos (b : Buf) (v : Val) : Except Err Nat := do
  let n ← int h v
  if n - 1 < b.begv ∨ n - 1 > b.zv then .error (.range [.v v, .v v]) else return (n - 1).toNat
def posOr (b : Buf) (v : Val) (d : Nat) : Except Err Nat := if v.isNil then .ok d else pos h b v

@[inline] def with_ {h : Heap} (r : Except Err α) (k : α → Out h) : Out h := match r with | .ok x => k x | .error e => e.raise

/-! ## Undo

An edit of the current buffer is noted in `buffer-undo-list` when that is a list, the way Emacs does:
`(BEG . END)` for text that came in, `(TEXT . POS)` for text that went, with a negative position when
point stood after it, and `(t . 0)` before the first change of a buffer that was saved. -/

structure Undo where
  on : Bool := false
  gone : Option Tree := none
  first : Bool := false
  pt : Nat := 0

/-- What there is to know before the text from `i` to `j` goes. -/
def undoBefore (i j : Nat) : Undo :=
  match h.get S.undoList with
  | .sym _ v .. =>
    if !(v.isNil || h.isCons v) then {} else
    match buf h with
    | .ok b => { on := true, first := !b.modified, pt := b.pt
                 gone := if i < j then some (if b.track then Props.text (b.slice i j) (Props.part h (cur h) i j) else .chars (b.slice i j)) else none }
    | _ => {}
  | _ => {}

/-- Note the edit that `r` made at `p`: `n` characters came in. -/
def undoAfter {h : Heap} (u : Undo) (p n : Nat) (gone : Nat) (r : Out h) : Out h :=
  if !u.on || (u.gone.isNone && n == 0) then r else
  match r with
  | .ok h1 v l s =>
    let old := match h1.get S.undoList with | .sym _ v .. => v | _ => .nil
    let (head, joins) := match h1.get old with
      | .cons a _ => (a, match h1.get a with | .cons x y => x.isInt && y.isInt && y.toNat == p + 1 | _ => false)
      | _ => (.nil, false)
    if joins && u.gone.isNone && !u.first then
      (Out.wrote (h := h1) head (Prim.setCdrF (.ofNat (p + 1 + n))) (.ofNat (p + 1 + n)) (.ofNat (p + 1 + n))
        (Prim.setCdrF_ok _) (h1.safe_ofNat _) (h1.safe_ofNat _) v s).after l
    else
      let t : Tree := .v old
      -- Where point was at the last boundary, as `(POINT . BUFFER)`.
      let point := match h1.lookup "%undo-point" with
        | some q => match h1.get q with
          | .sym _ v .. => match h1.get v with | .cons x b => if b == cur h1 then x else .nil | _ => .nil
          | _ => .nil
        | none => .nil
      let t := if u.first then .cons (.cons (.v .t) (.int 0)) t else t
      let t := if head.isNil && point.isInt && point.toNat != p + 1 then .cons (.v point) t else t
      let t := match u.gone with
        | some x =>
          .cons (.cons x (.int (if u.pt == p + gone then -((p : Int) + 1) else (p : Int) + 1))) t
        | none => t
      let t := if n > 0 then .cons (.cons (.int (p + 1 : Nat)) (.int (p + 1 + n : Nat))) t else t
      let ⟨(h2, x), l2, sx⟩ := h1.build t
      (Out.wrote (h := h2) S.undoList (Heap.setValue x) x x (setValue_ok x) sx sx v (l2 _ s)).after (l.trans l2)
  | e => e

def insert (as : Array Val) (advance : Bool := false) : Out h :=
  let text : Except Err (Array Nat) := as.foldlM (init := #[]) fun r v =>
    if v.isInt then .ok (r.push v.toNat) else match h.get v with
    | .str s q => let s := if q == .t then Chars.widen s else s; .ok (if r.isEmpty then s else r ++ s) | _ => .error (.wrongType "char-or-string-p" v)
  with_ text fun s =>
    let u := undoBefore h 0 0
    undoAfter u u.pt s.size 0 <|
    let has := as.any fun v => match h.get v with | .str _ p => !p.isNil | _ => false
    if !has then edit fun b => (b.insert s advance).1 else
    -- Bring the properties of the buffer up to date, and add those of the new text.
    let p := match buf h with | .ok b => b.pt | _ => 0
    let new := (as.foldl (init := ((#[] : Props.Ivs), p)) fun (l, q) v => match h.get v with
      | .str t pr => (l ++ Props.slice (Props.read h pr) 0 t.size q, q + t.size)
      | _ => (l, q + 1)).1
    let old := Props.inserted (Props.of h (cur h)) p s.size
    let all := Props.norm (old.filter (·.e ≤ p) ++ new ++ old.filter (·.s ≥ p + s.size))
    match (edit fun b => (b.insert s advance).1 : Out h) with
    | .ok h1 _ l _ => (Props.store (h := h1) (cur h) all .nil h1.safe_nil).after l
    | e => e

/-- Text of a buffer; it is bytes where `set-buffer-multibyte` said so. -/
def part (b : Buf) (i j : Nat) : Tree :=
  let s := b.slice i j
  if s.any (· > 127) && (match (h.lookup "enable-multibyte-characters").map h.get with | some (.sym _ v ..) => v.isNil | _ => false)
  then .pstr (s.map (· % 256)) (.v .t) else .chars s

def region (f : Buf → Nat → Nat → Except Err Tree) : Impl := pure_ fun h as => do
  let b ← buf h
  let i ← posOr h b (a as 0) b.begv
  let j ← posOr h b (a as 1) b.zv
  f b (min i j) (max i j)

def goto (n : Int) {h : Heap} (b : Buf) (v : Val := .nil) (s : h.Safe v := by exact h.safe_nil) : Out h :=
  let k := (max (b.begv : Int) (min n b.zv)).toNat
  edit (fun b => (b.moveTo k).1) v s

def move (sign : Int) : Impl := .f1 fun h n _ =>
  with_ (do return (← buf h, ← if n.isNil then pure 1 else int h n)) fun (b, n) =>
    let k := (b.pt : Int) + sign * n
    if k < b.begv then match (goto k b : Out h) with
      | .ok h' _ l _ => (Err.mk "beginning-of-buffer" []).raise.after l | e => e
    else if k > b.zv then match (goto k b : Out h) with
      | .ok h' _ l _ => (Err.mk "end-of-buffer" []).raise.after l | e => e
    else goto k b

/-- The start of the line `n` lines on, and how many lines were missing. -/
def lineFrom (b : Buf) (n : Int) (p : Nat) : Nat × Nat :=
  if n ≤ 0 then
    let rec back : Nat → Nat → Nat × Nat
      | 0, i => (b.bol i, 0)
      | k + 1, i => let s := b.bol i; if s ≤ b.begv then (s, k + 1) else back k (s - 1)
    back n.natAbs p
  else
    let rec fwd : Nat → Nat → Nat × Nat
      | 0, i => (i, 0)
      | k + 1, i => let e := b.eol i; if e ≥ b.zv then (e, k + 1) else fwd k (e + 1)
    fwd n.toNat p

def forwardLine : Impl := .f1 fun h n _ =>
  with_ (do return (← buf h, ← if n.isNil then pure 1 else int h n)) fun (b, n) =>
    let (q, miss) := lineFrom b n b.pt
    -- A last line without newline counts as a line passed.
    let miss := if n > 0 ∧ miss > 0 ∧ b.pt < b.zv ∧ q > b.begv ∧ b.at_ (q - 1) ≠ 10 then miss - 1 + (if q = b.pt then 1 else 0) else miss
    -- What is missing on the way back is negative.
    goto q b (.ofInt (if n ≤ 0 then -(miss : Int) else miss)) (h.safe_ofInt _)

def linePos (end_ : Bool) (v : Val) : Except Err (Buf × Nat) := do
  let b ← buf h
  let n ← if v.isNil then pure 1 else int h v
  let (s, _) := if n = 1 then (b.bol b.pt, 0) else lineFrom b (n - 1) b.pt
  return (b, if end_ then b.eol s else s)

/-! ## Syntax tables -/

def value (s : Val) : Val := match h.get s with | .sym _ v .. => v | _ => .nil

/-- What a syntax table says of a character, packed as `Syntax.lean` wants it. -/
def packed (v : Val) (c : Nat) : Nat := match h.get v with
  | .cons a d => a.toNat % 2 ^ 24 + (if d.isInt then (d.toNat + 1) <<< 24 else 0)
  | _ => if c < 128 then 0 else Chars.cls c

def ofTable (a : Array Val) (c : Nat) : Nat := packed h (Prim.charTableGet h c 100 a) c

/-- The current syntax table.  Without one the standard classes hold. -/
def descriptor : Nat → Nat :=
  let v := value h S.curSyntax
  match h.get v with
  | .record a =>
    if h.1.synKey == v then
      let t := h.1.syn
      fun c => if hc : c < t.size then t[c] else ofTable h a c
    else ofTable h a
  | _ => Chars.cls

def classes : Nat → Nat := let d := descriptor h; fun c => Syn.cls (d c)

/-- Keep the first characters of a table at hand. -/
def snap : Impl := .f1 fun h v sv => match h.get v with
  | .record a =>
    if h.1.synKey == v && h.1.syn.size == 128 then .val v sv else
    let t := (Array.range 128).map (ofTable h a)
    (Out.val (h := h.setSyn v t) v ((h.setSyn_ext ..).le _ sv)).after (h.setSyn_ext ..).le
  | _ => .val v sv

def plistOf (h : Heap) (key : Val) : (fuel : Nat) → Val → Val
  | 0, _ => .nil
  | n + 1, v => match h.get v with
    | .cons k r => match h.get r with
      | .cons x r => if k == key then x else plistOf h key n r
      | _ => .nil
    | _ => .nil

/-- The last of the ranges that begins at `p` or before. -/
def rangeAt (l : Array (Nat × Nat × Val)) (p : Nat) : (fuel lo hi : Nat) → Option Val
  | 0, _, _ => none
  | f + 1, lo, hi =>
    if hi ≤ lo + 1 then (match l[lo]? with | some (s, e, v) => if s ≤ p && p < e then some v else none | none => none) else
    let m := (lo + hi) / 2
    if (l.getD m (0, 0, .nil)).1 ≤ p then rangeAt l p f m hi else rangeAt l p f lo m

/-- The ranges between `lo` and `hi` that have a syntax of their own, or a category. -/
def marks (lo hi : Nat) : Array (Nat × Nat × Val) :=
  let rec go : (fuel : Nat) → Val → Array (Nat × Nat × Val) → Array (Nat × Nat × Val)
    | 0, _, o => o
    | f + 1, v, o => match Props.next? h v with
      | some (s, e, pl, r) =>
        if s ≥ hi then o else if e ≤ lo then go f r o else
        let x := plistOf h S.syntaxTable 1000 pl
        let x := if x.isNil then plistOf h S.category 1000 pl else x
        go f r (if x.isNil then o else o.push (s, e, x))
      | none => o
  match Props.clean? h (cur h) with
  | some p => go (h.1.objs.size + 1) (Props.near h p lo) #[]
  | none => Props.marks (Props.part h (cur h) lo hi lo)

/-- Keep the ranges of the current buffer at hand; `Props.changeBuffer` keeps them right. -/
def snapMarks : Impl := .f0 fun h =>
  if (value h S.syntaxProps).isNil then .val .nil h.safe_nil else
  match Props.clean? h (cur h) with
  | some p => if p.isNil || h.1.marksKey == p then .val .nil h.safe_nil else
    let l := marks h 0 (2 ^ 60)
    Props.marking p l (.val .nil h.safe_nil)
  | none => .val .nil h.safe_nil

/-- The syntax of the text: the table, and the property `syntax-table` where it counts.  The ranges are
read as far as a scan really goes, in rings around `at_`, where it begins: each is four times as wide as
the one before.  What a ring gives must not refer to the heap, which would then count as shared. -/
def env (b : Buf) (at_ : Nat) : Syn.Env :=
  let d := descriptor h
  let plain (p : Nat) := d (b.at_ p)
  if (value h S.syntaxProps).isNil then { syn := plain, ch := b.at_ } else
  -- The syntax at `p` when the ranges around it are `l`.
  let with_ (l : Array (Nat × Nat × Val)) (p : Nat) := match rangeAt l p 64 0 l.size with
    | some v => (match h.get v with
      | .cons .. => packed h v 0
      | .record a => ofTable h a (b.at_ p)
      | .sym _ _ _ q _ => (match h.get (plistOf h S.syntaxTable 1000 q) with
        | .cons .. => packed h (plistOf h S.syntaxTable 1000 q) 0
        | .record a => ofTable h a (b.at_ p)
        | _ => plain p)
      | _ => plain p)
    | none => plain p
  let known := match Props.clean? h (cur h) with | some p => p.isNil || h.1.marksKey == p | none => false
  if known then
    let l := if (Props.clean? h (cur h)).any (·.isNil) then #[] else h.1.marks_
    if l.isEmpty then { syn := plain, ch := b.at_ } else { syn := with_ l, ch := b.at_ }
  else
  let edge (k : Nat) : Nat := if k ≥ 8 then 2 ^ 60 else 64 * (4 ^ k - 1)
  let ring (k : Nat) : Thunk (Array (Nat × Nat × Val)) := .mk fun _ =>
    if k < 8 then marks h (at_ + edge k) (at_ + edge (k + 1)) else marks h (at_ + 1 - edge (k - 7)) (at_ + 1 - edge (k - 8))
  let rings := (Array.range 16).map ring
  { ch := b.at_
    syn := fun p =>
      let k (d : Nat) := min 7 (Nat.log2 (d / 64 + 1) / 2)
      with_ (match rings[if at_ ≤ p then k (p - at_) else 8 + k (at_ - p)]? with | some l => l.get | none => #[]) p }

def scanTree (st : Syn.St) : Tree :=
  let opt (x : Option Nat) : Tree := match x with | some p => .int (p + 1 : Nat) | none => nil
  let com := st.mode == .com
  let str := match st.mode with | .str _ => true | _ => false
  let quoted := st.mode == .quote || st.mode == .str true || (com && Syn.quoting (Syn.cls st.prev))
  let prev := if com then quoted || Syn.end1 st.prev || (st.nest > 0 && Syn.start1 st.prev) else quoted || Syn.start1 st.prev || Syn.end1 st.prev
  .list [.int st.depth, opt st.opens.head?, opt (if st.mode == .sym then st.last else st.whole),
    if str then (match st.term with | some c => .int c | none => .v .t) else nil,
    if com then (if st.nest > 0 then .int st.nest else .v .t) else nil,
    bool quoted, .int st.low,
    if !com || st.style = 0 then nil else if st.style = Syn.fence then .v S.syntaxTable else .int st.style,
    if com || str then .int (st.start + 1 : Nat) else nil,
    .list (st.opens.reverse.map fun p => .int (p + 1 : Nat)),
    if prev then .int (st.prev % 2 ^ 24) else nil]

/-- The state a program passes to continue from. -/
def scanState (keep : Bool) (v : Val) : Syn.St :=
  let l := (h.walk v).elems
  let g (i : Nat) := l.getD i .nil
  let int (v : Val) (d : Int) := if v.isInt then v.toInt else d
  let quoted := !(g 5).isNil
  let depth := int (g 0) 0
  let mode : Syn.Mode := if !(g 4).isNil then .com else if !(g 3).isNil then .str quoted else if quoted then .quote else .code
  -- `keep`: this goes on where another scan stopped, so its lowest depth and last expression count.
  { depth, low := if keep then min depth (int (g 6) depth) else depth, whole := if keep && (g 2).isInt then some ((g 2).toNat - 1) else none, mode,
    last := if keep && !(g 3).isNil then some ((g 8).toNat - 1) else none, term := if (g 3).isInt then some (g 3).toNat else none
    nest := int (g 4) (-1), style := if (g 7).isNil then 0 else if (g 7).isInt then (g 7).toNat else Syn.fence
    start := ((g 8).toNat - 1), prev := if (g 10).isInt then (g 10).toNat else Syn.used
    opens := ((h.walk (g 9)).elems.toList.map fun x => x.toNat - 1).reverse }

/-- Arguments: from, to, depth to stop at, whether to stop before an expression, state, comment-stop. -/
def parseSexp : Impl := .fn fun h as _ =>
  with_ (do
    let b ← buf h
    let i ← pos h b (a as 0); let j ← pos h b (a as 1)
    if j < i then throw (.msg "End position is smaller than start position")
    let depth ← if (a as 2).isNil then pure none else (int h (a as 2)).map some
    let k := a as 5
    let w : Syn.Stops := { depth, before := !(a as 3).isNil, comment := !k.isNil && k != S.syntaxTable, bounds := k == S.syntaxTable }
    let (st, q) := Syn.run (env h b i) w j (scanState h (!(a as 6).isNil) (a as 4)) i
    return (b, scanTree st, q)) fun (b, t, q) =>
    match h.build t with
    | ⟨(h1, v), l, s⟩ => (goto (h := h1) q b v s).after l

/-- Arguments: from, count, depth, whether symbols and strings count. -/
def scan : Impl := pure_ fun h as => do
  let b ← buf h
  let from_ ← int h (a as 0); let count ← int h (a as 1); let depth ← int h (a as 2)
  let o : Syn.Opts := { beg := b.begv, stop := b.zv, sexp := !(a as 3).isNil, comments := !(value h S.skipComments).isNil }
  match Syn.scan (env h b (from_ - 1).toNat) o (from_ - 1).toNat count depth with
  | .at_ p => return .int (p + 1 : Nat)
  | .none => return nil
  | .bad early x y => throw ⟨"scan-error", [.str (if early then "Containing expression ends prematurely" else "Unbalanced parentheses"),
      .int (x + 1 : Nat), .int (y + 1 : Nat)]⟩

def forwardComment : Impl := .fn fun h as _ =>
  with_ (do
    let b ← buf h; let n ← int h (a as 0)
    return (b, Syn.comments (env h b b.pt) b.begv b.zv b.pt n)) fun (b, q, ok) =>
    goto q b (if ok then .t else .nil) (by split; exact h.safe_t; exact h.safe_nil)

/-- The letters for the classes. -/
def letters : Array Nat := " .w_()'\"$\\/<>@!|".toList.toArray.map Char.toNat

def skipSyntax (back : Bool) : Impl := .fn fun h as _ =>
  with_ (do
    let b ← buf h; let t ← str h (a as 0)
    let neg := t.getD 0 0 == 94
    let ks := (if neg then t.extract 1 t.size else t).map fun c => (letters.idxOf? (if c == 45 then 32 else c)).getD 99
    let lim ← if (a as 1).isNil then pure (if back then b.begv else b.zv) else do
      let k ← int h (a as 1); pure (max (b.begv : Int) (min (k - 1) b.zv)).toNat
    let e := env h b b.pt
    let has (i : Nat) := ks.contains (Syn.cls (e.syn i)) != neg
    let rec fwd : Nat → Nat → Nat
      | 0, i => i
      | n + 1, i => if i < lim && has i then fwd n (i + 1) else i
    let rec bwd : Nat → Nat → Nat
      | 0, i => i
      | n + 1, i => if i > lim && has (i - 1) then bwd n (i - 1) else i
    return (b, if back then bwd (b.size + 1) b.pt else fwd (b.size + 1) b.pt)) fun (b, q) =>
    goto q b (.ofInt ((q : Int) - b.pt)) (h.safe_ofInt _)

def prefixChars : Impl := .fn fun h _ _ =>
  with_ (do
    let b ← buf h
    let e := env h b b.pt
    let rec go : Nat → Nat → Nat
      | 0, i => i
      | n + 1, i => if i > b.begv && !Syn.quoted e b.begv (i - 1) && (Syn.cls (e.syn (i - 1)) == 6 || Syn.isPrefix (e.syn (i - 1))) then go n (i - 1) else i
    return (b, go (b.size + 1) b.pt)) fun (b, q) => goto q b

/-! ## Searching -/

def src (b : Buf) (stop : Nat) (r : Regex.Re) (from_ : Nat) : Regex.Src :=
  let cls : Nat → Nat → Nat :=
    if (value h S.syntaxProps).isNil || !r.asks then let t := classes h; fun _ c => t c
    else let e := env h b from_; fun i _ => Syn.cls (e.syn i)
  { pre := b.pre, post := b.post, point := b.pt, start := b.begv, stop, cls }

def parseRe (v : Val) : Except Err Regex.Re := do
  let t ← str h v
  match Regex.parse t (fold h) with | .ok r => .ok r | .error e => .error ⟨"invalid-regexp", [.str e]⟩

/-- Whole match and groups, as match data with positions moved by `base`. -/
def mdata (i j : Nat) (c : Regex.Caps) (base : Nat) : Array Nat :=
  let up (x : Nat) := if x = 0 then 0 else x + base
  #[i + 1 + base, j + 1 + base] ++ ((c.extract 2 c.size).map up)

/-- Record match data and return a safe value. -/
def matched {h : Heap} (m : Array Nat) (v : Val) (s : h.Safe v) : Out h :=
  .ok (h.setMatch m) v (h.tune_ext ..).le s

def stringMatch (keep : Bool) : Impl := .fn fun h as _ =>
  with_ (do
    let r ← parseRe h (a as 0)
    let s ← str h (a as 1)
    let i ← if (a as 2).isNil then pure 0 else int h (a as 2)
    let i := if i < 0 then i + s.size else i
    if i < 0 ∨ i > s.size then throw (.range [.v (a as 1), .v (a as 2)])
    return (r, s, i.toNat)) fun (r, s, i) =>
    let src : Regex.Src := { pre := s, cls := let t := classes h; fun _ c => t c }
    match Regex.forward src r r.lead (s.size + 1 - i) i with
    | some ⟨(i, j, c), _⟩ =>
      if keep then .int i else matched (mdata i j c 0) (.ofNat i) (h.safe_ofNat _)
    | none => .val .nil h.safe_nil

def lookingAt (keep : Bool) : Impl := .fn fun h as _ =>
  with_ (do return (← parseRe h (a as 0), ← buf h)) fun (r, b) =>
    match Regex.matchAt (src h b b.zv r b.pt) r b.pt with
    | some ⟨(i, j, c), _⟩ => if keep then .bool true else matched (mdata i j c 1) .t h.safe_t
    | none => .bool false

/-- `re-search-forward` and its relatives.  Arguments: pattern, bound, noerror, count. -/
def searchBuf (back literal : Bool) : Impl := .fn fun h as _ =>
  with_ (do
    let b ← buf h
    let r ← if literal then do
        let t ← str h (a as 0); pure (Regex.seqs (t.toList.map (Regex.lit (fold h))))
      else parseRe h (a as 0)
    let n ← if (a as 3).isNil then pure 1 else int h (a as 3)
    let (back, n) := if n < 0 then (!back, n.natAbs) else (back, n.toNat)
    let bound ← if (a as 1).isNil then pure (if back then b.begv else b.zv) else do
      let k ← int h (a as 1); pure (max (b.begv : Int) (min (k - 1) b.zv)).toNat
    let rec go : Nat → Nat → Option (Nat × Nat × Regex.Caps) → Option (Nat × Nat × Regex.Caps)
      | 0, _, m => m
      | n + 1, p, _ =>
        let m := if back then (Regex.backward (src h b (max p b.pt) r bound) r bound p).map (·.1)
          else if p > bound then none else (Regex.forward (src h b bound r p) r r.lead (bound + 1 - p) p).map (·.1)
        match m with
        | some m => go n (if back then m.1 else m.2.1) (some m)
        | none => none
    return (b, back, bound, go n b.pt none)) fun (b, back, bound, m) =>
    match m with
    | some (i, j, c) =>
      let to := if back then i else j
      let h1 := h.setMatch (mdata i j c 1)
      (goto (h := h1) to b (.ofNat (to + 1)) (h1.safe_ofNat _)).after (h.tune_ext ..).le
    | none =>
      if (a as 2).isNil then (Err.mk "search-failed" [.v (a as 0)]).raise
      else if a as 2 == .t then .val .nil h.safe_nil else goto bound b

def matchPos (which : Nat) : Impl := pure_ fun h as => do
  let k ← nat h (a as 0)
  let x := h.1.mdata.getD (2 * k + which) 0
  return if x = 0 then nil else .int (x - 1 : Nat)

/-- `\1`, `\&` and `\\` in a replacement. -/
def expand (t : Array Nat) (get : Nat → Array Nat) : Except Err (Array Nat) := go (t.size + 1) 0 #[]
where
  go : Nat → Nat → Array Nat → Except Err (Array Nat)
    | 0, _, o => .ok o
    | n + 1, i, o =>
      if i ≥ t.size then .ok o else
      let c := t.getD i 0
      if c ≠ 92 then go n (i + 1) (o.push c) else
      let d := t.getD (i + 1) 0
      if d = 38 then go n (i + 2) (o ++ get 0) else
      if 48 ≤ d ∧ d ≤ 57 then go n (i + 2) (o ++ get (d - 48)) else
      if d = 92 then go n (i + 2) (o.push 92) else
      if d = 63 then go n (i + 2) (o.push 63) else .error (.msg "Invalid use of `\\' in replacement text")

/-- Give `new` the case of the text it replaces. -/
def adaptCase (old new : Array Nat) : Array Nat :=
  let letters := old.filter Chars.isAlpha
  let someLower := letters.any Chars.isLower
  let words := (old.foldl (fun (ws, inW) c => let w := Chars.isWord c; (if w && !inW then ws.push c else ws, w)) (#[], false)).1
  let capitals := words.all Chars.isUpper
  if letters.isEmpty then new
  else if !someLower && letters.size > 1 then new.map Chars.upcase
  else if capitals && !words.isEmpty then PD.capitalize new false else new

/-- Arguments: new text, fixedcase, literal, string, group. -/
def replaceMatch : Impl := .fn fun h as _ =>
  let md := h.1.mdata
  with_ (do
    let new ← str h (a as 0)
    let g ← if (a as 4).isNil then pure 0 else nat h (a as 4)
    let i := md.getD (2 * g) 0
    let j := md.getD (2 * g + 1) 0
    if i = 0 then throw (.msg "replace-match subexpression does not exist")
    let onStr := !(a as 3).isNil
    let base := if onStr then 1 else 2
    let get ← if onStr then do let s ← str h (a as 3); pure fun x y => s.extract x y
      else do let b ← buf h; pure fun x y => b.slice x y
    let grp (n : Nat) := let x := md.getD (2 * n) 0; if x = 0 then #[] else get (x - base) (md.getD (2 * n + 1) 0 - base)
    let new ← if (a as 2).isNil then expand new grp else pure new
    let new := if (a as 1).isNil && fold h then adaptCase (get (i - base) (j - base)) new else new
    return (new, i - base, j - base, onStr, get)) fun (new, i, j, onStr, part) =>
    if onStr then
      let l := Props.of h (a as 3)
      let k := i + new.size
      Res.out (.ok (Props.text (part 0 i ++ new ++ part j (2 ^ 60))
        (Props.slice l 0 i ++ (if new.size = (match str h (a as 0) with | .ok t => t.size | _ => 0) then
          Props.slice (Props.of h (a as 0)) 0 new.size i else #[]) ++ Props.slice l j (2 ^ 60) k)))
    else
      -- Later searches count from the new end.
      let h1 := h.setMatch (md.map fun x => if x ≥ j + 2 then x - (j - i) + new.size else x)
      let u := undoBefore h1 i j
      (undoAfter u i new.size (j - i) (edit (h := h1) fun b => (((b.delete i j).insert new).1))).after (h.tune_ext ..).le

def quote (s : Array Nat) : Array Nat := s.foldl (fun o c =>
  if c == 91 || c == 42 || c == 46 || c == 92 || c == 63 || c == 43 || c == 94 || c == 36 then (o.push 92).push c else o.push c) #[]

/-- The set of `skip-chars-forward`.  `Regex.bracket` reads what follows a `[`,
so give it the contents, a closing `]`, and `first` true. -/
def skipSet (t : Array Nat) : Regex.CharSet :=
  let neg := t.getD 0 0 == 94
  let body := (if neg then t.extract 1 t.size else t).push 93
  match Regex.bracket body (body.size + 1) 0 true { neg } with | .ok (s, _) => s | _ => {}

def skipChars (back : Bool) : Impl := .fn fun h as _ =>
  with_ (do
    let b ← buf h; let set := skipSet (← str h (a as 0)); let t := classes h
    let lim ← if (a as 1).isNil then pure (if back then b.begv else b.zv) else pos h b (a as 1)
    let rec fwd : Nat → Nat → Nat
      | 0, i => i
      | n + 1, i => if i < lim && set.has t (b.at_ i) then fwd n (i + 1) else i
    let rec bwd : Nat → Nat → Nat
      | 0, i => i
      | n + 1, i => if i > lim && set.has t (b.at_ (i - 1)) then bwd n (i - 1) else i
    return (b, if back then bwd (b.size + 1) b.pt else fwd (b.size + 1) b.pt)) fun (b, q) =>
    goto q b (.ofInt ((q : Int) - b.pt)) (h.safe_ofInt _)

def column (b : Buf) (i : Nat) : Nat :=
  (b.slice (b.bol i) i).foldl (fun n c => if c = 9 then (n / 8 + 1) * 8 else n + Chars.width c) 0

def replaceMarks (f : Array Nat → Array Nat) (b : Buf) : Buf :=
  match b with
  | { name, pre, post, begv, hid, marks, modified, file, live, track, log, tick, low, tail } =>
    { name, pre, post, begv, hid, marks := f marks, modified, file, live, track, log, tick, low, tail }

/-- A marker needs a slot in its buffer's table; positions are kept there and move with the text. -/
def newMarker (h : Heap) (bv : Val) (sb : h.Safe bv) (at_ : Nat) : Out h :=
  match h.get bv with
  | .buf b _ =>
    let slot := b.marks.size
    let h1 := h.poke bv (bufF (replaceMarks (·.push (2 * at_)))) (bufF_ok _)
    have l : Le h h1 := poke_le h bv _ (bufF_ok _)
    (Out.ofNew (h1.mk (.marker bv slot) (by rintro c rfl; exact l _ sb) rfl)).after l
  | _ => (Err.wrongType "bufferp" bv).raise


/-- A definition starts with `(def` in the first column. -/
def definitions (s : Array Nat) (start stop : Nat) : Array Tree := go (stop + 1) start #[]
where
  at_ (i : Nat) : Nat := s.getD i 0
  find (c : Nat) : Nat → Nat → Nat
    | 0, i => i
    | f + 1, i => if i ≥ s.size ∨ at_ i = c then i else find c f (i + 1)
  go : Nat → Nat → Array Tree → Array Tree
    | 0, _, r => r
    | f + 1, i, r =>
      let n := find 10 (s.size + 1) i
      if n + 6 ≥ s.size ∨ n ≥ stop then r else
      if at_ (n + 1) = 40 ∧ at_ (n + 2) = 100 ∧ at_ (n + 3) = 101 ∧ at_ (n + 4) = 102 then
        let k := at_ (n + 5)
        if k = 117 ∨ k = 109 then
          let b := find 32 (s.size + 1) (n + 1) + 1
          let e := find 32 (s.size + 1) b
          go f (n + 1) (r.push (.cons (.sym (Read.toStr (s.extract b e)))
            (.list [.sym "%lazy", .int (n + 1 : Nat), bool (k = 109)])))
        else go f (n + 1) (r.push (.cons nil (.int (n + 1 : Nat))))
      else go f (n + 1) r

/-- The macros and inline functions, and the variables, that a file defines at the start of a line. -/
def defined (s : Array Nat) : Array Tree × Array Tree := go (s.size + 1) 0 (#[], #[])
where
  line : Nat → Nat → Nat
    | 0, i => i
    | f + 1, i => if i ≥ s.size ∨ s.getD i 0 = 10 then i + 1 else line f (i + 1)
  word (p : Nat → Bool) : Nat → Nat → Nat
    | 0, i => i
    | f + 1, i => if i < s.size ∧ p (s.getD i 0) then word p f (i + 1) else i
  isName (c : Nat) : Bool := 32 < c && c != 40 && c != 41
  go : Nat → Nat → Array Tree × Array Tree → Array Tree × Array Tree
    | 0, _, r => r
    | f + 1, i, (ms, vs) =>
      if i ≥ s.size then (ms, vs) else
      let next := line (s.size + 1) i
      if s.getD i 0 = 40 ∧ (s.getD (i + 1) 0 = 100 ∨ s.getD (i + 1) 0 = 99) then
        let e := word isName 40 (i + 1)
        let b := word (· == 32) 9 e
        let n := s.extract b (word isName 200 b)
        match Read.toStr (s.extract (i + 1) e) with
        | "defmacro" | "defsubst" | "cl-defmacro" | "cl-defsubst" | "define-inline" => go f next (ms.push (.chars n), vs)
        | "defvar" | "defcustom" | "defconst" | "defvar-local" => go f next (ms, vs.push (.chars n))
        | _ => go f next (ms, vs)
      else go f next (ms, vs)

def readFrom (_ : Heap) (t : Array Nat) (i : Nat) : Except Err (Tree × Nat) := do
  let ⟨r, _⟩ ← Read.form t i 1500; return r

def bufName (v : Val) : Except Err String := match h.get v with
  | .buf b _ => .ok b.name | .str s _ => .ok (Read.toStr s) | _ => .error (.wrongType "stringp" v)

def flagsF (f : Buf → Buf) (v : Val) (h : Heap) : Out h := .poked v (bufF f) (bufF_ok f) .nil h.safe_nil

def setMarkF (b : Val) (s : Nat) : Obj → Obj | .marker _ _ => .marker b s | o => o
theorem setMarkF_ok (b s) : HD.Changes (setMarkF b s) b b :=
  ⟨fun o => by cases o <;> rfl, fun o c => by cases o <;> simp only [setMarkF, Obj.child] <;> grind⟩

def setMarker (h : Heap) (m at_ bv : Val) (sm : h.Safe m) : Out h :=
  let tv := if bv.isNil then cur h else bv
  with_ (do
    match h.get m with | .marker .. => pure () | _ => throw (.wrongType "markerp" m)
    if at_.isNil then return none
    match h.get tv with
    | .buf b _ => let n ← int h at_; return if b.live then some (max 0 (min (n - 1) b.size)).toNat else none
    | _ => throw (.wrongType "bufferp" bv)) fun k =>
    match k with
    | none =>
      let ⟨h1, l⟩ := release h m
      (point_ h1 m .nil 0 (l _ sm) h1.safe_nil).after l
    | some k =>
      if (match h.get m with | .marker b _ => b == tv | _ => false) then
        .poked tv (bufF (replaceMarks fun a => match h.get m with
          | .marker _ s => let i := a.getD s 0 % 2; a.setIfInBounds s (2 * k + i)
          | _ => a)) (bufF_ok _) m sm
      else
        let ⟨h1, l⟩ := release h m
        if st : h1.Safe tv then
          let slot := match h1.get tv with | .buf b _ => b.marks.size | _ => 0
          let h2 := h1.poke tv (bufF (replaceMarks (·.push (2 * k)))) (bufF_ok _)
          have l2 : Le h1 h2 := poke_le h1 tv _ (bufF_ok _)
          (point_ h2 m tv slot (l2 _ (l _ sm)) (l2 _ st)).after (l.trans l2)
        else ((Err.wrongType "bufferp" bv).raise (h := h1)).after l
where
  /-- Give back the slot of the marker `m`.  Free slots at the end of the table go, so that the
  markers of nested `save-excursion`s cost nothing once they are done. -/
  release (h : Heap) (m : Val) : (h' : Heap) ×' Le h h' :=
    match h.get m with
    | .marker b s => ⟨h.poke b (bufF (replaceMarks fun a => trim (a.setIfInBounds s hole))) (bufF_ok _), poke_le h b _ (bufF_ok _)⟩
    | _ => ⟨h, .refl h⟩
  trim (a : Array Nat) : Array Nat := a.popWhile (hole ≤ ·)
  point_ (h : Heap) (m b : Val) (s : Nat) (sm : h.Safe m) (sb : h.Safe b) : Out h :=
    .ok (h.write m (setMarkF b s) b b (setMarkF_ok b s) sb sb) m (write_le h m _ b b _ sb sb) (write_le h m _ b b _ sb sb _ sm)

def insertionType (h : Heap) (m t : Val) (st : h.Safe t) : Out h :=
  match h.get m with
  | .marker b s => .poked b (bufF (replaceMarks fun a => let k := a.getD s 0; if k < hole then a.setIfInBounds s (k / 2 * 2 + if t.isNil then 0 else 1) else a)) (bufF_ok _) t st
  | _ => (Err.wrongType "markerp" m).raise

def caseRegion (f : Array Nat → Array Nat) : Impl := .f2 fun h x y _ _ =>
  with_ (do let b ← buf h; let i ← pos h b x; let j ← pos h b y; return (b.pt, min i j, max i j)) fun (q, i, j) =>
    let u := undoBefore h i j
    undoAfter u i (j - i) (j - i) (edit fun b => let new := f (b.slice i j); (((b.delete i j).insert new).1.moveTo q).1)

def prims : Array Prim := #[
  p "format" 1 none fun h as => do
    let f ← str h (a as 0)
    let track := as.any fun v => match h.get v with | .str _ p => !p.isNil | _ => false
    let r ← format h f (as.extract 1 as.size) track
    if !track then return .chars r.o
    if r.ps.isEmpty && (Props.of h (a as 0)).isEmpty then return Read.text r.o
    -- Properties of the format cover what became of it; those of arguments come on top.
    let to (i : Nat) := r.places.getD i r.o.size
    let base := Props.norm ((Props.of h (a as 0)).map fun x => { x with s := to x.s, e := to x.e })
    return Props.text r.o (r.ps.foldl (fun l x => Props.change l x.s x.e (Props.putAll x.pl.reverse)) base),
  p "prin1-to-string" 1 (some 3) fun h as => .ok (Read.text (if (a as 1).isNil then Print.prin1 h (a as 0) else Print.princ h (a as 0))),
  p "%princ-to-string" 1 (some 1) fun h as => .ok (Read.text (Print.princ h (a as 0))),
  p "%read" 2 (some 2) fun h as => do
    let (t, j) ← readFrom h (← str h (a as 0)) (← nat h (a as 1)); return .cons t (.int j),
  p "%read-buffer" 0 (some 0) fun h _ => do
    let b ← buf h; let (t, j) ← readFrom h (b.slice b.pt b.zv) 0; return .cons t (.int (b.pt + j + 1 : Nat)),
  p "%defined-names" 1 (some 1) fun h as => do
    let (ms, vs) := defined (← str h (a as 0)); return .cons (.list ms.toList) (.list vs.toList),
  -- Where each definition of the library starts: (NAME %lazy START MACRO) for functions and macros,
  -- (nil . START) for everything else.
  p "%definitions" 3 (some 3) fun h as => do return .list (definitions (← str h (a as 0)) (← nat h (a as 1)) (← nat h (a as 2))).toList,
  -- The distinct values of `face` and `font-lock-face` in a part of a buffer.
  p "%tty-faces" 3 (some 3) fun h as =>
    let l := Props.part h (a as 0) ((a as 1).toNat - 1) ((a as 2).toNat - 1)
    .ok (.list ((l.foldl (init := (#[] : Array Val)) fun r x => x.pl.foldl (init := r) fun r (k, v) =>
      let n := h.name k
      if (n == "face" || n == "font-lock-face") && !r.contains v then r.push v else r).toList.map .v)),
  -- Buffer, start, width, height, columns cut off or nil, tab width, point, colors of faces as
  -- (FACE . "1;31"), overlays as (START END "7"), hidden parts as (START . END), strings to put
  -- before a position as (POSITION STRING "2"): (END (ROW . COLUMN) ROW-TEXT ...)
  p "%tty-rows" 11 (some 11) fun h as => do
    let b ← match h.get (a as 0) with | .buf b _ => pure b | _ => throw (.wrongType "bufferp" (a as 0))
    let l (v : Val) := (h.walk v).elems
    let at_ (v : Val) (k : Nat) := (l v).getD k .nil
    let text (v : Val) : Array Nat := match h.get v with | .str s _ => s | _ => #[]
    let colors := (l (a as 7)).filterMap fun x => match h.get x with | .cons f s => some (f, text s) | _ => none
    let start := (a as 1).toNat - 1
    let width := max 2 (a as 2).toNat; let height := (a as 3).toNat
    let far := start + 4 * width * height + 1000
    let spans := (Props.part h (a as 0) start far start).filterMap fun x =>
      let get (n : String) := (x.pl.find? fun (k, _) => h.name k == n).map (·.2)
      match (get "face").or (get "font-lock-face") with
      | some f => (colors.find? (·.1 == f)).map fun c => { s := x.s, e := x.e, sgr := c.2 : Screen.Span }
      | none => none
    let (e, cur, rows) := Screen.rows
      { buf := b, start, width, height, cut := if (a as 4).isNil then none else some (a as 4).toNat, tab := max 1 (a as 5).toNat, point := (a as 6).toNat - 1
        text := spans, over := (l (a as 8)).map fun x => { s := (at_ x 0).toNat - 1, e := (at_ x 1).toNat - 1, sgr := text (at_ x 2) }
        hidden := (l (a as 9)).filterMap fun x => match h.get x with | .cons i j => some (i.toNat - 1, j.toNat - 1) | _ => none
        extra := (l (a as 10)).map fun x => { pos := (at_ x 0).toNat - 1, text := text (at_ x 1), sgr := text (at_ x 2) } }
    return .list (.int (e + 1 : Nat) :: (match cur with | some (r, c) => .cons (.int r) (.int c) | none => nil) :: rows.toList.map .chars),
  p "%skip-blanks" 2 (some 2) fun h as => do
    let s ← str h (a as 0); let ⟨j, _⟩ := Read.skip s (← nat h (a as 1)); return if j ≥ s.size then nil else .int j,
  -- Regular expressions
  ⟨"string-match", 2, some 4, stringMatch false, true⟩, ⟨"string-match-p", 2, some 3, stringMatch true, true⟩,
  ⟨"looking-at", 1, some 2, lookingAt false, true⟩, ⟨"looking-at-p", 1, some 1, lookingAt true, true⟩,
  ⟨"re-search-forward", 1, some 4, searchBuf false false, true⟩, ⟨"re-search-backward", 1, some 4, searchBuf true false, true⟩,
  ⟨"search-forward", 1, some 4, searchBuf false true, true⟩, ⟨"search-backward", 1, some 4, searchBuf true true, true⟩,
  ⟨"match-beginning", 1, some 1, matchPos 0, false⟩, ⟨"match-end", 1, some 1, matchPos 1, false⟩,
  p "match-data" 0 (some 3) fun h _ => .ok (.list (h.1.mdata.toList.map fun x => if x = 0 then nil else .int (x - 1 : Nat))),
  ⟨"set-match-data", 1, some 2, .fn fun h as _ =>
    let l := (h.walk (a as 0)).elems.map fun v => if v.isNil then 0 else (match int h v with | .ok n => n.toNat + 1 | _ => 0)
    matched l .nil h.safe_nil, false⟩,
  ⟨"replace-match", 1, some 5, replaceMatch, false⟩,
  p "regexp-quote" 1 (some 1) fun h as => do return .chars (quote (← str h (a as 0))),
  -- Buffers
  ⟨"current-buffer", 0, some 0, .f0 fun h => .val (cur h) (cur_safe h), false⟩,
  ⟨"%set-buffer", 1, some 1, .f1 fun h v s => PD.setSym h setValue setValue_ok S.currentBuffer v s, false⟩,
  p "%buffer-live-p" 1 (some 1) fun h as => match h.get (a as 0) with | .buf b _ => .ok (bool b.live) | _ => .ok nil,
  ⟨"%make-buffer", 1, some 1, .f1 fun h n _ => with_ (str h n) fun s =>
    .ofNew (h.mk (.buf { name := Read.toStr s } .nil) (fun _ e => e ▸ h.safe_nil) rfl), false⟩,
  ⟨"%kill-buffer", 1, some 1, .f1 fun h v _ => Props.marking .nil #[] <| Props.hinting .nil #[] (flagsF (fun b => { name := b.name, live := false }) v h), false⟩,
  p "%buffer-name" 1 (some 1) fun h as => do return .str (← bufName h (a as 0)),
  ⟨"%rename-buffer", 1, some 1, .f1 fun h n _ => with_ (str h n) fun s => edit fun b => { b with name := Read.toStr s }, false⟩,
  p "buffer-file-name" 0 (some 1) fun h as => match h.get (if (a as 0).isNil then cur h else a as 0) with
    | .buf b _ => .ok (match b.file with | some f => .str f | none => nil) | _ => .ok nil,
  ⟨"%set-file-name", 1, some 1, .f1 fun h n _ => with_ (str h n) fun s => edit fun b => { b with file := some (Read.toStr s) }, false⟩,
  p "buffer-modified-p" 0 (some 1) fun h as => match h.get (if (a as 0).isNil then cur h else a as 0) with
    | .buf b _ => .ok (bool b.modified) | _ => .ok nil,
  p "buffer-chars-modified-tick" 0 (some 1) ticks,
  p "buffer-modified-tick" 0 (some 1) ticks,
  ⟨"%changed", 0, some 0, .fn fun h _ _ => with_ (buf h) fun b =>
    if b.low ≥ hole then .val .nil h.safe_nil else
    match h.build (.cons (.int (b.low + 1 : Nat)) (.int (max b.low (b.size - b.tail) + 1 : Nat))) with
    | ⟨(h1, v), l, s⟩ => (edit (h := h1) (fun b => { b with low := hole, tail := hole }) v s).after l, false⟩,
  ⟨"set-buffer-modified-p", 1, some 1, .f1 fun h v _ => edit fun b => { b with modified := !v.isNil }, false⟩,
  ⟨"insert", 0, none, .fn fun h as _ => insert h as, true⟩,
  ⟨"insert-before-markers", 0, none, .fn fun h as _ => insert h as true, true⟩,
  ⟨"point", 0, some 0, pure_ fun h _ => do return .int ((← buf h).pt + 1 : Nat), false⟩,
  p "point-min" 0 (some 0) fun h _ => do return .int ((← buf h).begv + 1 : Nat),
  p "point-max" 0 (some 0) fun h _ => do return .int ((← buf h).zv + 1 : Nat),
  p "buffer-size" 0 (some 1) fun h as => match h.get (if (a as 0).isNil then cur h else a as 0) with
    | .buf b _ => .ok (.int b.size) | _ => .error (.wrongType "bufferp" (a as 0)),
  ⟨"goto-char", 1, some 1, .f1 fun h v s => with_ (do return (← buf h, ← int h v)) fun (b, n) => goto (n - 1) b v s, true⟩,
  ⟨"forward-char", 0, some 1, move 1, false⟩, ⟨"backward-char", 0, some 1, move (-1), false⟩,
  ⟨"forward-line", 0, some 1, forwardLine, false⟩,
  p "line-beginning-position" 0 (some 1) fun h as => do return .int ((← linePos h false (a as 0)).2 + 1 : Nat),
  p "line-end-position" 0 (some 1) fun h as => do return .int ((← linePos h true (a as 0)).2 + 1 : Nat),
  ⟨"beginning-of-line", 0, some 1, .f1 fun h v _ => with_ (linePos h false v) fun (b, k) => goto k b, false⟩,
  ⟨"end-of-line", 0, some 1, .f1 fun h v _ => with_ (linePos h true v) fun (b, k) => goto k b, false⟩,
  p "char-after" 0 (some 1) fun h as => do
    let b ← buf h; let i ← if (a as 0).isNil then pure (b.pt : Int) else return (← char b (← int h (a as 0) >>= fun n => pure (n - 1)))
    char b i,
  p "char-before" 0 (some 1) fun h as => do
    let b ← buf h; let i ← if (a as 0).isNil then pure (b.pt : Int) else do pure ((← int h (a as 0)) - 1)
    if i ≤ b.begv ∨ i > b.zv then return nil else return .int (b.at_ (i - 1).toNat),
  p "buffer-substring-no-properties" 2 (some 2) fun h as => do
    let b ← buf h
    let i ← posOr h b (a as 0) b.begv; let j ← posOr h b (a as 1) b.zv
    return part h b (min i j) (max i j),
  p "buffer-substring" 2 (some 2) fun h as => do
    let b ← buf h
    let i ← posOr h b (a as 0) b.begv; let j ← posOr h b (a as 1) b.zv
    let (i, j) := (min i j, max i j)
    return if b.track then Props.text (b.slice i j) (Props.part h (cur h) i j) else part h b i j,
  -- Text properties.  Positions count from 0; Lisp takes care of buffers.
  p "%props" 1 (some 1) fun h as => .ok (Props.tree (Props.of h (a as 0))),
  ⟨"%props-at", 2, some 2, .fn fun h as _ =>
    let i := (a as 1).toNat
    let (at_, far, p) := Props.place h (a as 0) i
    let hs := if far then Props.noted h p (at_.getD .nil) else #[]
    let r : Res := match at_ with
      | some l =>
        let pl := Props.find h i 2 l
        if pl.isNil then .ok nil else .ok (.list ((h.walk pl).elems.toList.map .v))
      | none => match (Props.of h (a as 0)).find? fun x => x.s ≤ i && i < x.e with
        | some x => .ok (.list (x.pl.toList.flatMap fun (k, v) => [.v k, .v v]))
        | none => .ok nil
    if far then Props.hinting p hs (Res.out r) else Res.out r, false⟩,
  -- Object, place, its size, property or nil for all of them, whether to look back: where the
  -- properties change next, or nil.
  ⟨"%props-next", 5, some 5, .fn fun h as _ =>
    let i := (a as 1).toNat; let size := (a as 2).toNat; let k := a as 3
    let get (l : Array (Val × Val)) : Val := ((l.find? (·.1 == k)).map (·.2)).getD .nil
    let same (x y : Array (Val × Val)) : Bool := if k.isNil then Props.samePl x y else get x == get y
    let back := !(a as 4).isNil
    let (at_, far, p) := if back then (none, false, .nil) else Props.place h (a as 0) i
    let hs := if far then Props.noted h p (at_.getD .nil) else #[]
    let r : Option Nat := if back then Props.cutBefore (Props.of h (a as 0)) same i
      else at_.bind fun l => Props.cutAfter h same i size (h.1.objs.size + 1) l #[] 0
    let r : Res := .ok (match r with | some n => .int n | none => nil)
    if far then Props.hinting p hs (Res.out r) else Res.out r, false⟩,
  -- Bring the properties of a buffer up to date.
  ⟨"%props-sync", 1, some 1, .fn fun h as _ => match Props.clean? h (a as 0) with
    | some _ => .bool false
    | none => Props.store (a as 0) (Props.of h (a as 0)) .t (h.safe_bool true), false⟩,
  -- Object, start, end, property list, and 0 to add, 1 to replace all, 2 to remove
  ⟨"%props-change", 5, some 5, .fn fun h as _ =>
    let new := Props.readPlist h (a as 3)
    let f : Array (Val × Val) → Array (Val × Val) := match (a as 4).toNat with
      | 0 => Props.putAll new
      | 1 => fun _ => new
      | _ => fun pl => pl.filter fun (k, _) => !new.any (·.1 == k)
    let s := (a as 1).toNat; let e := (a as 2).toNat
    match (match h.get (a as 0) with | .buf b p => if b.log.isEmpty && s < e then some p else none | _ => none) with
    | some p => Props.changeBuffer h (a as 0) p s e f
    | none =>
    let l := Props.of h (a as 0)
    let l' := if s < e then Props.change l s e f else l
    let same := l.size == l'.size && (l.zip l').all fun (x, y) => x.s == y.s && x.e == y.e && Props.samePl x.pl y.pl
    Props.store (a as 0) l' (.ofBool !same) (h.safe_bool _), false⟩,
  ⟨"%delete-region", 2, some 2, .f2 fun h x y _ _ =>
    with_ (do let b ← buf h; return (b.pt, ← pos h b x, ← pos h b y)) fun (q, i, j) =>
      let lo := min i j; let hi := max i j
      let q := if q ≤ lo then q else if q ≤ hi then lo else q - (hi - lo)
      let u := undoBefore h lo hi
      undoAfter u lo 0 (hi - lo) (edit fun b => ((b.delete i j).moveTo q).1), true⟩,
  ⟨"narrow-to-region", 2, some 2, .f2 fun h x y _ _ =>
    with_ (do
      let b ← buf h; let i ← int h x; let j ← int h y
      let (i, j) := (min i j - 1, max i j - 1)
      if i < 0 ∨ j > b.size then throw (.range [.v x, .v y]) else return (b.pt, i.toNat, j.toNat, b.size)) fun (q, i, j, n) =>
      edit fun b => { (b.moveTo (max i (min q j))).1 with begv := i, hid := n - j }, false⟩,
  ⟨"widen", 0, some 0, .f0 fun h => edit (h := h) fun b => { b with begv := 0, hid := 0 }, false⟩,
  ⟨"skip-chars-forward", 1, some 2, skipChars false, false⟩, ⟨"skip-chars-backward", 1, some 2, skipChars true, false⟩,
  p "current-column" 0 (some 0) fun h _ => do let b ← buf h; return .int (column b b.pt),
  p "line-number-at-pos" 0 (some 2) fun h as => do
    let b ← buf h; let i ← posOr h b (a as 0) b.pt
    return .int ((b.slice (if (a as 1).isNil then b.begv else 0) i).foldl (fun n c => if c = 10 then n + 1 else n) 1),
  p "count-lines" 2 (some 3) fun h as => do
    let b ← buf h; let i ← pos h b (a as 0); let j ← pos h b (a as 1)
    let s := b.slice (min i j) (max i j)
    let n := s.foldl (fun n c => if c = 10 then n + 1 else n) 0
    return .int (if s.size > 0 ∧ s.back?.getD 0 ≠ 10 then n + 1 else n),
  ⟨"upcase-region", 2, some 3, caseRegion (·.map Chars.upcase), false⟩,
  ⟨"downcase-region", 2, some 3, caseRegion (·.map Chars.downcase), false⟩,
  ⟨"capitalize-region", 2, some 3, caseRegion (PD.capitalize · true), false⟩,
  p "char-syntax" 1 (some 1) fun h as => do
    let c ← nat h (a as 0)
    return .int (letters.getD (classes h c) 32),
  ⟨"%marks-snap", 0, some 0, snapMarks, false⟩,
  ⟨"%syntax-snap", 1, some 1, snap, false⟩,
  ⟨"%parse-sexp", 6, some 7, parseSexp, false⟩,
  ⟨"%scan", 4, some 4, scan, false⟩,
  ⟨"forward-comment", 1, some 1, forwardComment, false⟩,
  ⟨"skip-syntax-forward", 1, some 2, skipSyntax false, false⟩,
  ⟨"skip-syntax-backward", 1, some 2, skipSyntax true, false⟩,
  ⟨"backward-prefix-chars", 0, some 0, prefixChars, false⟩,
  -- Markers
  ⟨"%marker", 2, some 2, .f2 fun h n b _ sb => with_ (int h n) fun n => newMarker h b sb (n - 1).toNat, false⟩,
  ⟨"%set-marker", 3, some 3, .f3 fun h m n b sm _ _ => setMarker h m n b sm, false⟩,
  p "marker-position" 1 (some 1) fun h as => match h.get (a as 0) with
    | .marker .. => .ok (match h.markerPos (a as 0) with | some n => .int n | none => nil) | _ => .error (.wrongType "markerp" (a as 0)),
  p "marker-buffer" 1 (some 1) fun h as => match h.get (a as 0) with
    | .marker b _ => .ok (if (h.markerPos (a as 0)).isSome then .v b else nil) | _ => .error (.wrongType "markerp" (a as 0)),
  ⟨"make-marker", 0, some 0, .f0 fun h => .ofNew (h.mk (.marker .nil 0) (by rintro c rfl; exact h.safe_nil) rfl), false⟩,
  p "marker-insertion-type" 1 (some 1) fun h as => match h.get (a as 0) with
    | .marker b s => .ok (match h.get b with | .buf b _ => bool (b.marks.getD s 0 % 2 = 1) | _ => nil) | _ => .error (.wrongType "markerp" (a as 0)),
  ⟨"set-marker-insertion-type", 2, some 2, .f2 fun h m t _ st => insertionType h m t st, false⟩
]
where
  ticks (h : Heap) (as : Array Val) : Res := match h.get (if (a as 0).isNil then cur h else a as 0) with
    | .buf b _ => .ok (.int b.tick) | _ => .error (.wrongType "bufferp" (a as 0))
  char (b : Buf) (i : Int) : Except Err Tree := .ok (if i < b.begv ∨ i ≥ b.zv then nil else .int (b.at_ i.toNat))

end PT
