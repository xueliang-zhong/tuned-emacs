import Lemacs.Read
import Lemacs.Symbols
/-! # Printing: numbers, strings and forms -/

open Heap

namespace FloatText

/-- `m * 2^e` for a positive finite float. -/
def parts (x : Float) : Nat × Int :=
  let b := x.toBits.toNat
  let e := (b >>> 52) &&& 0x7FF
  let m := b &&& 0xFFFFFFFFFFFFF
  if e = 0 then (m, -1074) else (m + 0x10000000000000, (e : Int) - 1075)

/-- Digits of `num / den` rounded half to even at `10^-k`. -/
def scaled (m : Nat) (e k : Int) : Nat :=
  let num := m * (if e ≥ 0 then 2 ^ e.toNat else 1) * (if k ≥ 0 then 10 ^ k.toNat else 1)
  let den := (if e < 0 then 2 ^ (-e).toNat else 1) * (if k < 0 then 10 ^ (-k).toNat else 1)
  let q := num / den
  let r := 2 * (num % den)
  if r > den ∨ (r = den ∧ q % 2 = 1) then q + 1 else q

/-- The decimal exponent of the first digit when `p` digits are kept, and the digits. -/
def sci (x : Float) (p : Nat) : Nat × Int :=
  let (m, e) := parts x
  if m = 0 then (0, 0) else
  -- An estimate that is at most one too low, corrected by looking at the digits.
  let est : Int := ((m.log2 : Int) + e) * 30103 / 100000
  let try_ (d : Int) : Nat × Int := (scaled m e ((p : Int) - 1 - d), d)
  let rec go : Nat → Int → Nat × Int
    | 0, d => try_ d
    | f + 1, d => let r := try_ d
      if r.1 ≥ 10 ^ p then (if scaled m e ((p : Int) - 1 - (d + 1)) ≥ 10 ^ (p - 1) then go f (d + 1) else (10 ^ (p - 1), d + 1))
      else if r.1 < 10 ^ (p - 1) then go f (d - 1) else r
  go 4 est

def zeros (n : Nat) : String := String.ofList (List.replicate n '0')
def padL (s : String) (n : Nat) (c : Char := '0') : String := String.ofList (List.replicate (n - s.length) c) ++ s

def fixed (x : Float) (prec : Nat) : String :=
  let (m, e) := parts x
  let s := padL (toString (scaled m e prec)) (prec + 1)
  let n := s.length - prec
  let cs := s.toList
  if prec = 0 then s else String.ofList (cs.take n) ++ "." ++ String.ofList (cs.drop n)

def expo (d : Int) : String := (if d < 0 then "e-" else "e+") ++ padL (toString d.natAbs) 2

def expForm (x : Float) (prec : Nat) (strip : Bool := false) : String :=
  let (ds, d) := sci x (prec + 1)
  let cs := (padL (toString ds) (prec + 1)).toList
  let frac := cs.drop 1
  let frac := if strip then (frac.reverse.dropWhile (· == '0')).reverse else frac
  String.ofList (cs.take 1) ++ (if frac.isEmpty then "" else "." ++ String.ofList frac) ++ expo d

/-- `%g` with `p` significant digits. -/
def general (x : Float) (p : Nat) (alt : Bool := false) : String :=
  let p := if p = 0 then 1 else p
  let (ds, d) := sci x p
  if d < -4 ∨ d ≥ p then expForm x (p - 1) (!alt) else
  let cs := (padL (toString ds) p).toList
  let (ip, fp) := if d ≥ 0 then (cs.take (d.toNat + 1), cs.drop (d.toNat + 1))
    else (['0'], List.replicate ((-d).toNat - 1) '0' ++ cs)
  let fp := if alt then fp else (fp.reverse.dropWhile (· == '0')).reverse
  String.ofList ip ++ (if fp.isEmpty then "" else "." ++ String.ofList fp)

/-- The fewest digits that read back as the same float, the way Emacs prints it. -/
def show_ (x : Float) : String :=
  if x.isNaN then (if x.toBits >>> 63 = 1 then "-0.0e+NaN" else "0.0e+NaN") else
  let neg := x.toBits >>> 63 = 1
  let a := x.abs
  let body :=
    if a.isInf then "1.0e+INF" else if a == 0.0 then "0.0" else
    let same (p : Nat) : Bool :=
      let (ds, d) := sci a p
      let e : Int := d - ((p : Int) - 1)
      Float.ofScientific ds (e < 0) e.natAbs == a
    let rec find : Nat → Nat → Nat
      | 0, _ => 17
      | f + 1, p => if same p then p else find f (p + 1)
    -- Emacs starts at 15 digits, or at 1 for a subnormal number.
    let p := if a < 2.2250738585072014e-308 then find 17 1 else find 3 15
    let s := general a p
    if s.contains 'e' then s else if s.contains '.' then s else s ++ ".0"
  if neg then "-" ++ body else body

end FloatText

namespace Print

abbrev Out := Array Nat
@[inline] def puts (o : Out) (s : String) : Out := s.foldl (fun o c => o.push c.toNat) o

def symChars (s : String) (o : Out) : Out :=
  let t := Read.ofString s
  let looksNumber := (Read.number t).isSome
  if s.isEmpty then puts o "##" else
  let o := if looksNumber || Read.at_ t 0 == 63 && t.size > 0 || (s == ".") then o.push 92 else o
  t.foldl (fun o c =>
    if c == 34 || c == 92 || c == 39 || c == 59 || c == 35 || c == 40 || c == 41 || c == 44 || c == 96 || c == 91 || c == 93 || c <= 32 || c == 0xA0
    then (o.push 92).push c else o.push c) o

/-- What `print-escape-newlines` and `print-escape-multibyte` ask for. -/
structure Opts where
  esc : Bool
  newlines : Bool := false
  multibyte : Bool := false

/-- The characters of a string literal.  After a hexadecimal escape a hexadecimal digit would be
read as part of it, so an escape that stands for nothing goes between. -/
def literal (p : Opts) (s : Array Nat) (o : Out) (bytes : Bool := false) : Out :=
  (s.foldl (fun (o, hex) c =>
    if c == 34 || c == 92 then ((o.push 92).push c, false)
    else if p.newlines && c == 10 then (puts o "\\n", false)
    else if p.newlines && c == 12 then (puts o "\\f", false)
    else if c ≥ Chars.rawByte || (bytes && c > 127) then
      let c := c % 256; (puts o ("\\" ++ String.ofList (Nat.toDigits 8 c)), false)
    else if p.multibyte && c > 127 then (puts o ("\\x" ++ FloatText.padL (String.ofList (Nat.toDigits 16 c)) 4), true)
    else if hex && Read.digit c < 16 then ((puts o "\\ ").push c, false)
    else (o.push c, false)) (o, false)).1

/-- Print `v`; `p.esc` for `prin1`, without for `princ`.  `fuel` bounds the depth. -/
def value (h : Heap) (p : Opts) : (fuel : Nat) → Val → Out → Out
  | 0, _, o => puts o "..."
  | fuel + 1, v, o =>
    if v.isInt then puts o (toString v.toInt) else
    match h.get v with
    | .cons a d =>
      let one := match h.get d with | .cons x r => if r.isNil then some x else none | _ => none
      let pre (s : String) (x : Val) := value h p fuel x (puts o s)
      match one with
      | some x =>
        if a == S.quote then pre "'" x else if a == S.function then pre "#'" x
        else if a == S.backquote then pre "`" x else if a == S.comma then pre "," x
        else if a == S.commaAt then pre ",@" x
        else ((value h p fuel x ((value h p fuel a (o.push 40)).push 32))).push 41
      | none =>
        (cells fuel a d (o.push 40)).push 41
    | .sym n _ _ _ _ => if p.esc then symChars n o else puts o n
    | .flo x => puts o (FloatText.show_ x)
    | .str s q =>
      if p.esc && q == .t then (literal p s (o.push 34) true).push 34 else
      if p.esc && !q.isNil then
        -- `#("text" 0 4 (face bold))`
        let o := (literal p s (puts o "#(\"")).push 34
        ((h.walk q).elems.foldl (fun o x => match h.get x with
          | .cons a r => match h.get r with
            | .cons b pl => value h p fuel pl ((value h p fuel b ((value h p fuel a (o.push 32)).push 32)).push 32)
            | _ => o
          | _ => o) o).push 41
      else
      if p.esc then (literal p s (o.push 34)).push 34
      else o ++ (if q == .t then Chars.widen s else s)
    | .vec a => (elems fuel a (o.push 91)).push 93
    | .record a =>
      if a.size == 24 && (match h.get (a.getD 0 .nil) with | .sym n _ _ _ _ => n == "window" | _ => false) then
        let o := value h { esc := false } fuel (a.getD 1 .nil) (puts o "#<window ")
        match h.get (a.getD 9 .nil) with
        | .buf b _ => (puts o s!" on {b.name}").push 62
        | _ => o.push 62
      else if a.size == 20 && (match h.get (a.getD 0 .nil) with | .sym n _ _ _ _ => n == "process" | _ => false) then
        let name := value h { esc := false } fuel (a.getD 1 .nil)
        if p.esc then (name (puts o "#<process ")).push 62 else name o
      else (elems fuel a (puts o "#s(")).push 41
    | .clos c caps => match h.parts c caps with
      | some l =>
        let o := (l.foldl (fun (o, first) x => (tree fuel x (if first then o else o.push 32), false)) (puts o "#[", true)).1
        o.push 93
      | none => (value h p fuel (h.arglist c) (puts o "#<function ")).push 62
    | .subr id => puts o s!"#<subr {id}>"
    | .hash t =>
      let o := puts o "#s(hash-table"
      let o := if t.test = 1 then o else puts o (if t.test = 0 then " test eq" else " test equal")
      let kv := t.keys.zip t.vals |>.filter fun (k, _) => k != .unbound
      if kv.isEmpty then o.push 41 else
      let o := puts o " data ("
      let o := (kv.foldl (fun (o, first) (k, x) =>
        (value h p fuel x ((value h p fuel k (if first then o else o.push 32)).push 32), false)) (o, true)).1
      puts o "))"
    | .buf b _ => if b.live then puts o (if p.esc then s!"#<buffer {b.name}>" else b.name) else puts o "#<killed buffer>"
    | .marker b s => match h.get b with
      | .buf b _ => match b.marks[s]? with
        | some k => puts o s!"#<marker {if k % 2 = 1 then "(moves after insertion) " else ""}at {k / 2 + 1} in {b.name}>"
        | none => puts o "#<marker in no buffer>"
      | _ => puts o "#<marker in no buffer>"
    | .free _ => puts o "#<free>"
where
  /-- The elements and the tail of the list `(a . d)`. -/
  cells (fuel : Nat) (a d : Val) (o : Out) : Out :=
    let o := value h p fuel a o
    let w := h.walk d
    -- What the compiler wants to know about a function is not shown.
    let elems := if a == S.lambda then w.elems.filter fun x => match h.get x with
        | .cons s _ => (match h.get s with | .sym n _ _ _ _ => n != "%src" | _ => true)
        | _ => true
      else w.elems
    let o := elems.foldl (fun o x => value h p fuel x (o.push 32)) o
    if w.tail.isNil then o else value h p fuel w.tail (puts o " . ")
  /-- An element of a function: a value, or a list of them, or of pairs. -/
  tree (fuel : Nat) : Tree → Out → Out
    | .v v, o => value h p fuel v o
    | .list l, o =>
      ((l.foldl (fun (o, first) x =>
        let o := if first then o else o.push 32
        (match x with
          | .cons (.v a) (.v d) => (cells fuel a d (o.push 40)).push 41
          | .v v => value h p fuel v o
          | _ => o, false)) (o.push 40, true)).1).push 41
    | _, o => o
  elems (fuel : Nat) (a : Array Val) (o : Out) : Out :=
    (a.foldl (fun (o, first) x => (value h p fuel x (if first then o else o.push 32), false)) (o, true)).1

def depth : Nat := 5000
def flag (h : Heap) (name : String) : Bool :=
  match h.lookup name with
  | some s => match h.get s with | .sym _ v .. => !v.isNil && v != .unbound | _ => false
  | none => false
def prin1 (h : Heap) (v : Val) : Out :=
  value h { esc := true, newlines := flag h "print-escape-newlines", multibyte := flag h "print-escape-multibyte" } depth v #[]
def princ (h : Heap) (v : Val) : Out := value h { esc := false } depth v #[]
end Print
