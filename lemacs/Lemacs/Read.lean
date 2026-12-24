import Lemacs.Api
/-!
# The reader

Text is an array of characters, a form is a `Tree`.  Every parsing function returns the
position after what it read together with the proof that it moved forward and stayed inside
the text.  That proof is what makes the recursion well-founded: without it the reader would
not be accepted as a function at all.
-/

open Heap (Tree)

namespace Read

abbrev Text := Array Nat

def ofString (s : String) : Text := Chars.codes s.toUTF8
def toStr (s : Text) : String :=
  s.foldl (fun r c => r.push (if c < 0xD800 ∨ (0xDFFF < c ∧ c < 0x110000) then Char.ofNat c else '\uFFFD')) ""

variable (s : Text)

@[inline] def at_ (i : Nat) : Nat := s.getD i 0

def isSpace (c : Nat) : Bool := c == 32 || c == 10 || c == 9 || c == 13 || c == 12 || c == 0xA0
/-- Characters that end a symbol or a number. -/
def isDelim (c : Nat) : Bool :=
  c <= 32 || c == 0xA0 || c == 34 || c == 39 || c == 59 || c == 40 || c == 41 || c == 91 || c == 93 || c == 96 || c == 44

/-- A result with the position after it. -/
abbrev After (i : Nat) (α : Type) := { r : α × Nat // i < r.2 ∧ r.2 ≤ s.size }

/-- The rest of a line. -/
def line (b i : Nat) (hb : b ≤ i) : { j : Nat // b ≤ j } :=
  if h : i < s.size then
    if s[i] = 10 then ⟨i + 1, by omega⟩ else line b (i + 1) (by omega)
  else ⟨i, hb⟩
termination_by s.size - i

/-- After the next byte 31, which ends a documentation string in a compiled file. -/
def past (b i : Nat) (hb : b ≤ i) : { j : Nat // b ≤ j } :=
  if h : i < s.size then if s[i] = 31 then ⟨i + 1, by omega⟩ else past b (i + 1) (by omega) else ⟨i, hb⟩
termination_by s.size - i

/-- Skip blanks and comments, `#@N ...` too.  Loops carry the bound for their starting point `b`, so that
every one of them is a tail call. -/
def skipFrom (b i : Nat) (hb : b ≤ i) : { j : Nat // b ≤ j } :=
  if h : i < s.size then
    if isSpace s[i] then skipFrom b (i + 1) (by omega)
    else if s[i] = 59 then
      let ⟨k, hk⟩ := line s (i + 1) (i + 1) (Nat.le_refl _); skipFrom b k (by omega)
    else if s[i] = 35 ∧ at_ s (i + 1) = 64 then
      let ⟨k, hk⟩ := past s (i + 1) (i + 1) (Nat.le_refl _); skipFrom b k (by omega)
    else ⟨i, hb⟩
  else ⟨i, hb⟩
termination_by s.size - i
def skip (i : Nat) : { j : Nat // i ≤ j } := skipFrom s i i (Nat.le_refl _)

def digit (c : Nat) : Nat :=
  if 48 ≤ c ∧ c ≤ 57 then c - 48 else if 97 ≤ c ∧ c ≤ 122 then c - 87 else if 65 ≤ c ∧ c ≤ 90 then c - 55 else 99

/-- Digits in base `b`, at most `n` of them. -/
def digits (b : Nat) : Nat → (i acc : Nat) → Nat × { j : Nat // i ≤ j }
  | 0, i, acc => (acc, ⟨i, Nat.le_refl _⟩)
  | n + 1, i, acc =>
    let d := digit (at_ s i)
    if i < s.size ∧ d < b then
      let (r, ⟨j, hj⟩) := digits b n (i + 1) (acc * b + d); (r, ⟨j, by omega⟩)
    else (acc, ⟨i, Nat.le_refl _⟩)

def eof : Err := ⟨"end-of-file", []⟩
def bad (what : String) : Err := ⟨"invalid-read-syntax", [.str what]⟩

def control (c : Nat) (inStr : Bool) : Nat :=
  -- Bits above the character are modifiers, and stay.
  let mods := c / 0x400000 * 0x400000
  let c := c % 0x400000
  mods + if c = 63 then 127
  else if 64 ≤ c ∧ c ≤ 95 then c - 64 else if 97 ≤ c ∧ c ≤ 122 then c - 96
  else if inStr then c % 32 else c + 0x4000000

/-- Characters that programs write by name.  The letters of Latin and Greek are found by rule, and
so are ideographs and variation selectors; for the rest there is `\\N{U+...}`. -/
def names : List (String × Nat) := [
  ("SPACE", 0x20),
  ("COLON", 0x3A),
  ("LATIN SMALL LETTER R", 0x72),
  ("NO-BREAK SPACE", 0xA0),
  ("COPYRIGHT SIGN", 0xA9),
  ("SOFT HYPHEN", 0xAD),
  ("DEGREE SIGN", 0xB0),
  ("MIDDLE DOT", 0xB7),
  ("LATIN LETTER GLOTTAL STOP", 0x294),
  ("MODIFIER LETTER GLOTTAL STOP", 0x2C0),
  ("COMBINING MACRON BELOW", 0x331),
  ("COMBINING LOW LINE", 0x332),
  ("OGHAM SPACE MARK", 0x1680),
  ("KHMER SIGN CAMNUC PII KUUH", 0x17D6),
  ("EN QUAD", 0x2000),
  ("EM QUAD", 0x2001),
  ("EN SPACE", 0x2002),
  ("EM SPACE", 0x2003),
  ("THREE-PER-EM SPACE", 0x2004),
  ("FOUR-PER-EM SPACE", 0x2005),
  ("SIX-PER-EM SPACE", 0x2006),
  ("FIGURE SPACE", 0x2007),
  ("PUNCTUATION SPACE", 0x2008),
  ("THIN SPACE", 0x2009),
  ("HAIR SPACE", 0x200A),
  ("ZERO WIDTH SPACE", 0x200B),
  ("ZERO WIDTH NON-JOINER", 0x200C),
  ("ZERO WIDTH JOINER", 0x200D),
  ("LEFT-TO-RIGHT MARK", 0x200E),
  ("RIGHT-TO-LEFT MARK", 0x200F),
  ("EN DASH", 0x2013),
  ("EM DASH", 0x2014),
  ("LEFT SINGLE QUOTATION MARK", 0x2018),
  ("RIGHT SINGLE QUOTATION MARK", 0x2019),
  ("LEFT DOUBLE QUOTATION MARK", 0x201C),
  ("RIGHT DOUBLE QUOTATION MARK", 0x201D),
  ("BULLET", 0x2022),
  ("HORIZONTAL ELLIPSIS", 0x2026),
  ("POP DIRECTIONAL FORMATTING", 0x202C),
  ("LEFT-TO-RIGHT OVERRIDE", 0x202D),
  ("RIGHT-TO-LEFT OVERRIDE", 0x202E),
  ("NARROW NO-BREAK SPACE", 0x202F),
  ("MEDIUM MATHEMATICAL SPACE", 0x205F),
  ("FIRST STRONG ISOLATE", 0x2068),
  ("POP DIRECTIONAL ISOLATE", 0x2069),
  ("LEFTWARDS ARROW", 0x2190),
  ("UPWARDS ARROW", 0x2191),
  ("RIGHTWARDS ARROW", 0x2192),
  ("DOWNWARDS ARROW", 0x2193),
  ("FOR ALL", 0x2200),
  ("THERE EXISTS", 0x2203),
  ("INFINITY", 0x221E),
  ("NOT EQUAL TO", 0x2260),
  ("LESS-THAN OR EQUAL TO", 0x2264),
  ("GREATER-THAN OR EQUAL TO", 0x2265),
  ("SNOWMAN", 0x2603),
  ("WARNING SIGN", 0x26A0),
  ("CHECK MARK", 0x2713),
  ("HEAVY CHECK MARK", 0x2714),
  ("MULTIPLICATION X", 0x2715),
  ("CIRCLE WITH HORIZONTAL BAR", 0x29B5),
  ("IDEOGRAPHIC SPACE", 0x3000),
  ("PRESENTATION FORM FOR VERTICAL COLON", 0xFE13),
  ("SMALL COLON", 0xFE55),
  ("ZERO WIDTH NO-BREAK SPACE", 0xFEFF),
  ("FULLWIDTH COLON", 0xFF1A),
  ("REPLACEMENT CHARACTER", 0xFFFD),
  ("EYE", 0x1F441)]

def greek : List String := ["ALPHA", "BETA", "GAMMA", "DELTA", "EPSILON", "ZETA", "ETA", "THETA", "IOTA", "KAPPA", "LAMDA", "MU", "NU",
  "XI", "OMICRON", "PI", "RHO", "FINAL SIGMA", "SIGMA", "TAU", "UPSILON", "PHI", "CHI", "PSI", "OMEGA"]

def charNamed (s : String) : Option Nat :=
  let after (p : String) : Option (List Char) := if s.startsWith p then some (s.toList.drop p.length) else none
  let hex (l : List Char) : Option Nat := if l.isEmpty then none else l.foldlM (init := 0) fun r c =>
    if c.isDigit then some (16 * r + (c.toNat - 48)) else if 'A' ≤ c ∧ c ≤ 'F' then some (16 * r + (c.toNat - 55)) else none
  let letter (l : List Char) (base : Nat) : Option Nat := match l with | [c] => if 'A' ≤ c ∧ c ≤ 'Z' then some (base + (c.toNat - 65)) else none | _ => none
  let gr (l : List Char) (base : Nat) : Option Nat := (greek.findIdx? (· == String.ofList l)).map (base + ·)
  (names.lookup s) <|> ((after "LATIN SMALL LETTER ").bind (letter · 97)) <|> ((after "LATIN CAPITAL LETTER ").bind (letter · 65))
    <|> ((after "GREEK SMALL LETTER ").bind (gr · 0x3B1)) <|> ((after "GREEK CAPITAL LETTER ").bind (gr · 0x391))
    <|> ((after "CJK IDEOGRAPH-").bind hex)
    <|> ((after "VARIATION SELECTOR-").bind fun l => (String.ofList l).toNat?.bind fun n =>
      if 1 ≤ n ∧ n ≤ 16 then some (0xFE00 + n - 1) else if 17 ≤ n ∧ n ≤ 256 then some (0xE0100 + n - 17) else none)

/-- The escape after a backslash at `i - 1`.  `none` for an escape that stands for nothing. -/
def escape (inStr : Bool) : (fuel i : Nat) → Except Err (Option Nat × { j : Nat // i < j })
  | 0, _ => .error (bad "?")
  | fuel + 1, i =>
    if ¬ i < s.size then .error eof else
    let c := at_ s i
    let one (r : Nat) : Except Err (Option Nat × { j : Nat // i < j }) := .ok (some r, ⟨i + 1, by omega⟩)
    let modified (k : Nat) (hk : i < k) (f : Nat → Nat) : Except Err (Option Nat × { j : Nat // i < j }) := do
      if at_ s k = 92 then
        let (r, ⟨j, hj⟩) ← escape inStr fuel (k + 1); .ok (r.map f, ⟨j, by omega⟩)
      else if k < s.size then .ok (some (f (at_ s k)), ⟨k + 1, by omega⟩) else .error eof
    -- In a string a number like this can be a byte instead of a character.
    let raw (r : Nat) : Nat := if inStr ∧ 128 ≤ r ∧ r < 256 then r + Chars.rawByte else r
    let hex (n : Nat) : Except Err (Option Nat × { j : Nat // i < j }) :=
      let (r, ⟨j, hj⟩) := digits s 16 n (i + 1) 0
      -- `\xE9` is a byte, `\x00E9` and `\u00E9` are characters.
      .ok (some (if n = 16 ∧ j < i + 4 then raw r else r), ⟨if at_ s j = 92 ∧ at_ s (j + 1) = 32 ∧ inStr then j else j, by split <;> omega⟩)
    match Char.ofNat c with
    | 'n' => one 10 | 't' => one 9 | 'r' => one 13 | 'e' => one 27 | 'a' => one 7 | 'b' => one 8
    | 'f' => one 12 | 'v' => one 11 | 'd' => one 127
    | '\n' => if inStr then .ok (none, ⟨i + 1, by omega⟩) else one 10
    | ' ' => if inStr then .ok (none, ⟨i + 1, by omega⟩) else one 32
    | 's' => if at_ s (i + 1) = 45 ∧ !inStr then modified (i + 2) (by omega) (· + 0x800000) else one 32
    | 'x' => hex 16
    | 'u' => hex 4
    | 'U' => hex 8
    | 'N' =>
      if at_ s (i + 1) = 123 ∧ at_ s (i + 2) = 85 ∧ at_ s (i + 3) = 43 then
        let (r, ⟨j, hj⟩) := digits s 16 8 (i + 4) 0; .ok (some r, ⟨j + 1, by omega⟩)
      else if at_ s (i + 1) = 123 then
        let text := (s.extract (i + 2) (i + 100)).takeWhile (· ≠ 125)
        match charNamed (toStr text) with
        | some c => .ok (some c, ⟨i + 2 + text.size + 1, by omega⟩)
        | none => .error (bad ("\\N{" ++ toStr text ++ "}"))
      else .error (bad "\\N{")
    | '^' => modified (i + 1) (by omega) (control · inStr)
    | 'C' => if at_ s (i + 1) = 45 then modified (i + 2) (by omega) (control · inStr) else one c
    | 'M' => if at_ s (i + 1) = 45 then modified (i + 2) (by omega) (fun k => if inStr ∧ k < 128 then k + 128 + Chars.rawByte else k + 0x8000000) else one c
    | 'S' => if at_ s (i + 1) = 45 then modified (i + 2) (by omega) (· + 0x2000000) else one c
    | 'H' => if at_ s (i + 1) = 45 then modified (i + 2) (by omega) (· + 0x1000000) else one c
    | 'A' => if at_ s (i + 1) = 45 then modified (i + 2) (by omega) (· + 0x400000) else one c
    | _ =>
      if 48 ≤ c ∧ c ≤ 55 then
        let (r, ⟨j, hj⟩) := digits s 8 3 i 0
        .ok (some (raw r), ⟨max j (i + 1), by omega⟩)
      else one c

/-- The rest of a string literal. -/
def string (b i : Nat) (hb : b ≤ i) (acc : Text) : Except Err (After s b Text) :=
  if h : i < s.size then
    if s[i] = 34 then .ok ⟨(acc, i + 1), by simp; omega⟩
    else if s[i] = 92 then
      match escape s true 8 (i + 1) with
      | .error e => .error e
      | .ok (some c, ⟨j, hj⟩) => string b j (by omega) (acc.push c)
      | .ok (none, ⟨j, hj⟩) => string b j (by omega) acc
    else string b (i + 1) (by omega) (acc.push s[i])
  else .error eof
termination_by s.size - i

/-- The characters of a symbol or number, and whether a backslash was among them. -/
def token (b i : Nat) (hb : b ≤ i) (acc : Text) (q : Bool) : { r : (Text × Bool) × Nat // b ≤ r.2 } :=
  if h : i < s.size then
    if s[i] = 92 ∧ i + 1 < s.size then token b (i + 2) (by omega) (acc.push (at_ s (i + 1))) true
    else if isDelim s[i] then ⟨((acc, q), i), hb⟩
    else token b (i + 1) (by omega) (acc.push s[i]) q
  else ⟨((acc, q), i), hb⟩
termination_by s.size - i

/-- The number a token spells, if it is one. -/
def number (t : Text) : Option Tree :=
  let neg := at_ t 0 == 45
  let i0 := if neg || at_ t 0 == 43 then 1 else 0
  let n := t.size
  let (ip, ⟨i1, _⟩) := digits t 10 n i0 0
  let sgn (m : Nat) : Int := if neg then -(m : Int) else m
  let fl (x : Float) : Option Tree := some (.flo (if neg then -x else x))
  if i1 > i0 ∧ (i1 = n ∨ (i1 + 1 = n ∧ at_ t i1 = 46)) then some (.int (sgn ip)) else
  let more := digits t 10 n (i1 + 1) ip
  let fp := if at_ t i1 = 46 then more.1 else ip
  let i2 := if at_ t i1 = 46 then more.2.1 else i1
  let frac := if at_ t i1 = 46 then i2 - (i1 + 1) else 0
  if (i1 = i0 ∧ frac = 0) ∨ (at_ t i1 = 46 ∧ frac = 0) then none else
  if i2 = n then (if frac = 0 then none else fl (Float.ofScientific fp true frac)) else
  if at_ t i2 = 101 ∨ at_ t i2 = 69 then
    let rest := toStr (t.extract (i2 + 1) n)
    if rest == "+INF" then fl (1.0 / 0.0) else if rest == "+NaN" then fl (0.0 / 0.0) else
    let eneg := at_ t (i2 + 1) == 45
    let j := if eneg || at_ t (i2 + 1) == 43 then i2 + 2 else i2 + 1
    let (e, ⟨k, _⟩) := digits t 10 n j 0
    if k = n ∧ k > j then
      let e : Int := (if eneg then -(e : Int) else e) - frac
      fl (Float.ofScientific fp (e < 0) e.natAbs)
    else none
  else none

def quoteLike (name : String) (t : Tree) : Tree := .list [.sym name, t]

/-- Close a list of `acc` (last first) with the tail `t`. -/
def dotted (acc : List Tree) (t : Tree) : Tree := acc.foldl (fun d a => .cons a d) t

def boolVec (n : Nat) (t : Text) : Tree :=
  .vec ((List.range n).map fun i => .sym (if (at_ t (i / 8)).testBit (i % 8) then "t" else "nil"))

/-- A string with bytes and no other characters than ASCII is a string of bytes, marked by `t` in the
place of properties. -/
def text (s : Text) : Tree :=
  if s.any (· ≥ Chars.rawByte) && s.all (fun c => c < 128 || c ≥ Chars.rawByte) then .pstr (s.map (· % 256)) (.v .t) else .chars s

/-- `("text" START END PLIST ...)` as a string with properties. -/
def match_ : Tree → Tree
  | .list (.chars s :: r) => .pstr s (.list (go r))
  | t => t
where
  go : List Tree → List Tree
    | a :: b :: pl :: r => .cons a (.cons b pl) :: go r
    | _ => []

/-- `#[ARGS BODY ...]`: a list that `read` replaces by the function. -/
def toFn : Tree → Tree | .vec l => .list (.sym "%fn" :: l) | t => t

/-- A hash table is made by `read` too: it has to look at the keys. -/
def toRecord : Tree → Tree
  | .list (.sym "hash-table" :: l) => .list (.sym "%fn" :: .sym "%hash" :: l)
  | .list l => .record l | t => t

mutual
/-- One form, starting at or after `i`. -/
def form (i : Nat) (fuel : Nat) : Except Err (After s i Tree) :=
  match fuel with
  | 0 => .error ⟨"excessive-lisp-nesting", []⟩
  | fuel + 1 =>
  let ⟨i', hi'⟩ := skip s i
  if h : i' < s.size then
    let c := s[i']
    let wrap (n : String) (k : Nat) (hk : i' < k) : Except Err (After s i Tree) := do
      let ⟨(t, j), hj⟩ ← form k fuel; .ok ⟨(quoteLike n t, j), by simp at hj ⊢; omega⟩
    if c = 40 then do
      let ⟨(t, j), hj⟩ ← list (i' + 1) (i' + 1) (Nat.le_refl _) 41 [] fuel; .ok ⟨(t, j), by simp at hj ⊢; omega⟩
    else if c = 91 then do
      let ⟨(t, j), hj⟩ ← list (i' + 1) (i' + 1) (Nat.le_refl _) 93 [] fuel; .ok ⟨(t, j), by simp at hj ⊢; omega⟩
    else if c = 41 then .error (bad ")")
    else if c = 93 then .error (bad "]")
    else if c = 39 then wrap "quote" (i' + 1) (by omega)
    else if c = 96 then wrap "`" (i' + 1) (by omega)
    else if c = 44 then
      if at_ s (i' + 1) = 64 then wrap ",@" (i' + 2) (by omega) else wrap "," (i' + 1) (by omega)
    else if c = 34 then do
      let ⟨(t, j), hj⟩ ← string s (i' + 1) (i' + 1) (Nat.le_refl _) #[]; .ok ⟨(text t, j), by simp at hj ⊢; omega⟩
    else if c = 63 then
      if h2 : i' + 1 < s.size then
        if s[i' + 1] = 92 then do
          let (c, ⟨j, hj⟩) ← escape s false 8 (i' + 2)
          if hs : j ≤ s.size then .ok ⟨(.int (c.getD 0), j), by simp; omega⟩ else .error eof
        else .ok ⟨(.int s[i' + 1], i' + 2), by simp; omega⟩
      else .error eof
    else if c = 35 then
      let d := at_ s (i' + 1)
      let radix (b : Nat) : Except Err (After s i Tree) :=
        let neg := at_ s (i' + 2) == 45
        let k := if neg ∨ at_ s (i' + 2) = 43 then i' + 3 else i' + 2
        let (n, ⟨j, hj⟩) := digits s b (s.size + 1) k 0
        if hs : k < j ∧ j ≤ s.size then
          .ok ⟨(.int (if neg then -(n : Int) else n), j), by
            have : i' + 2 ≤ k := by simp only [k]; split <;> omega
            simp; omega⟩
        else .error (bad "integer, radix")
      if d = 39 then wrap "function" (i' + 2) (by omega)
      else if d = 120 ∨ d = 88 then radix 16
      else if d = 111 ∨ d = 79 then radix 8
      else if d = 98 ∨ d = 66 then radix 2
      else if hd : d = 36 ∧ i' + 2 ≤ s.size then .ok ⟨(.sym "load-file-name", i' + 2), by simp; omega⟩
      else if d = 58 then
        let ⟨((t, _), j), hj⟩ := token s (i' + 2) (i' + 2) (Nat.le_refl _) #[] false
        -- Each `#:NAME` is a symbol of its own; `%make-function` makes it.
        if hs : j ≤ s.size then .ok ⟨(.list [.sym "%fn", .sym "%new", .str (toStr t)], j), by simp at hj ⊢; omega⟩ else .error eof
      else if hd : d = 35 ∧ i' + 2 ≤ s.size then .ok ⟨(.sym "", i' + 2), by simp; omega⟩
      else if hd : d = 33 then
        -- A line that starts with `#!` is a comment.
        let ⟨k, hk⟩ := line s (i' + 2) (i' + 2) (Nat.le_refl _)
        do let ⟨(t, j), hj⟩ ← form k fuel; .ok ⟨(t, j), by simp at hj ⊢; omega⟩
      else if d = 38 then
        -- A bool-vector, `#&8"..."`: a vector of `t` and `nil` here.
        let (n, ⟨j, hj⟩) := digits s 10 9 (i' + 2) 0
        if at_ s j = 34 then do
          let ⟨(t, k), hk⟩ ← string s (j + 1) (j + 1) (Nat.le_refl _) #[]
          .ok ⟨(boolVec n t, k), by simp at hk ⊢; omega⟩
        else .error (bad "#&...")
      else if d = 40 then do
        -- A string with text properties.
        let ⟨(t, j), hj⟩ ← list (i' + 2) (i' + 2) (Nat.le_refl _) 41 [] fuel
        .ok ⟨(match_ t, j), by simp at hj ⊢; omega⟩
      else if 48 ≤ d ∧ d ≤ 57 then
        -- `#1=FORM` names a form, and `#1#` is that form again; `#24rXYZ` is a number.
        let (n, ⟨j, hj⟩) := digits s 10 9 (i' + 1) 0
        if at_ s j = 61 then do
          let ⟨(t, k), hk⟩ ← form (j + 1) fuel; .ok ⟨(.list [.sym "%label", .int n, t], k), by simp at hk ⊢; omega⟩
        else if at_ s j = 35 then
          if hs : j + 1 ≤ s.size then .ok ⟨(.list [.sym "%label", .int n], j + 1), by simp; omega⟩ else .error eof
        else if at_ s j = 114 ∧ 2 ≤ n ∧ n ≤ 36 then
          let neg := at_ s (j + 1) == 45
          let k := if neg then j + 2 else j + 1
          let (r, ⟨e, he⟩) := digits s n (s.size + 1) k 0
          if hs : k < e ∧ e ≤ s.size then .ok ⟨(.int (if neg then -(r : Int) else r), e), by
            have : j + 1 ≤ k := by simp only [k]; split <;> omega
            simp; omega⟩ else .error (bad "integer, radix")
        else .error (bad "#")
      else if d = 91 then do
        let ⟨(t, j), hj⟩ ← list (i' + 2) (i' + 2) (Nat.le_refl _) 93 [] fuel
        .ok ⟨(toFn t, j), by simp at hj ⊢; omega⟩
      else if d = 115 ∧ at_ s (i' + 2) = 40 then do
        let ⟨(t, j), hj⟩ ← list (i' + 3) (i' + 3) (Nat.le_refl _) 41 [] fuel
        .ok ⟨(toRecord t, j), by simp at hj ⊢; omega⟩
      else .error (bad "#")
    else
      let ⟨((t, q), j), hj⟩ := token s i' i' (Nat.le_refl _) #[] false
      if hs : i' < j ∧ j ≤ s.size then
        let r := if q then .sym (toStr t) else (number t).getD (.sym (toStr t))
        .ok ⟨(r, j), by simp at hj ⊢; omega⟩
      else .error (bad (toStr #[c]))
  else .error eof
termination_by 2 * (s.size - i)

/-- Elements up to the character `close`; `acc` holds those read so far, last first. -/
def list (b i : Nat) (hb : b ≤ i) (close : Nat) (acc : List Tree) (fuel : Nat) : Except Err (After s b Tree) :=
  let ⟨i', hi'⟩ := skip s i
  if h : i' < s.size then
    if s[i'] = close then
      .ok ⟨(if close = 93 then .vec acc.reverse else .list acc.reverse, i' + 1), by simp; omega⟩
    else if s[i'] = 46 ∧ close = 41 ∧ acc.isEmpty = false ∧ isDelim (at_ s (i' + 1)) then do
      let ⟨(t, j), hj⟩ ← form (i' + 1) fuel
      let ⟨k, hk⟩ := skip s j
      if h2 : k < s.size then
        if s[k] = 41 then .ok ⟨(dotted acc t, k + 1), by simp at hj ⊢; omega⟩ else .error (bad ". in wrong context")
      else .error eof
    else match form i' fuel with
      | .error e => .error e
      | .ok ⟨(t, j), hj⟩ => list b j (by simp at hj; omega) close (t :: acc) fuel
  else .error eof
termination_by 2 * (s.size - i) + 1
end

end Read
