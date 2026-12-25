import Lemacs.Chars
/-!
# Regular expressions

`Match s r i c j c'` says what it means for `r` to match from `i` to `j`.  The matcher hands
its continuation a `Match`, so the only way for it to report a match is to have one: the
search result *is* a derivation.
-/

namespace Regex

/-- Text in two parts, as a gap buffer has it; a string has an empty second part. -/
structure Src where
  pre : Array Nat
  post : Array Nat := #[]
  point : Nat := 0
  /-- The accessible part: a narrowed buffer, or the bound of a search. -/
  start : Nat := 0
  stop : Nat := 2 ^ 60
  /-- The syntax class of the character at a place: a text property can change it. -/
  cls : Nat → Nat → Nat := fun _ => Chars.cls

namespace Src
@[inline] def size (s : Src) : Nat := min s.stop (s.pre.size + s.post.size)
@[inline] def at_ (s : Src) (i : Nat) : Nat :=
  if h : i < s.pre.size then s.pre[i] else s.post.getD (s.post.size - 1 - (i - s.pre.size)) 0
end Src

/-- `stx k`: the class `k` of the syntax table; the others do not depend on it. -/
inductive Class | stx (k : Nat) | punct | alpha | alnum | digit | xdigit | upper | lower | cntrl | graph | nonascii | blank
deriving Repr, DecidableEq

def Class.has (t : Nat → Nat) : Class → Nat → Bool
  | stx k, c => t c == k
  | punct, c => if c < 128 then 32 < c && c != 127 && !Chars.isAlnum c else t c != 2
  | alpha, c => Chars.isAlpha c
  | alnum, c => Chars.isAlnum c
  | digit, c => Chars.isDigit c
  | xdigit, c => Chars.isDigit c || (65 ≤ c && c ≤ 70) || (97 ≤ c && c ≤ 102)
  | upper, c => Chars.isUpper c
  | lower, c => Chars.isLower c
  | cntrl, c => c < 32 || c == 127
  | graph, c => 32 < c && c != 127
  | nonascii, c => 127 < c
  | blank, c => c == 32 || c == 9 || c == 0xA0 || c == 0x1680 || (0x2000 ≤ c && c ≤ 0x200A) || c == 0x202F || c == 0x205F || c == 0x3000

structure CharSet where
  neg : Bool := false
  ranges : List (Nat × Nat) := []
  classes : List (Class × Bool) := []
  fold : Bool := false
deriving Repr

def CharSet.has (t : Nat → Nat) (s : CharSet) (c : Nat) : Bool :=
  let one (c : Nat) := s.ranges.any fun (a, b) => a ≤ c && c ≤ b
  let r := one c || s.classes.any (fun (k, yes) => k.has t c == yes) ||
    (s.fold && (one (Chars.downcase c) || one (Chars.upcase c) ||
      s.classes.any fun (k, yes) => yes && (k == .upper || k == .lower) && (Chars.isUpper c || Chars.isLower c)))
  r != s.neg

inductive Assert | bol | eol | bos | eos | point | wordB | notWordB | wordStart | wordEnd | symStart | symEnd
deriving Repr, DecidableEq

inductive Re
  | eps
  | chr (c : Nat)
  | set (s : CharSet)
  | assert (a : Assert)
  | seq (a b : Re)
  | alt (a b : Re)
  | star (greedy : Bool) (a : Re)
  | group (n : Nat) (a : Re)
  | back (n : Nat) (fold : Bool)
deriving Repr

def test (s : Src) (i : Nat) : Assert → Bool
  | .bol => i == s.start || s.at_ (i - 1) == 10
  | .eol => i == s.size || s.at_ i == 10
  | .bos => i == s.start
  | .eos => i == s.size
  | .point => i == s.point
  | .wordB => edge
  | .notWordB => !edge
  | .wordStart => !w (i - 1) (0 < i) && w i true
  | .wordEnd => w (i - 1) (0 < i) && !w i true
  | .symStart => !y (i - 1) (0 < i) && y i true
  | .symEnd => y (i - 1) (0 < i) && !y i true
where
  /-- The ends of the text count as such. -/
  edge : Bool := i == s.start || i == s.size || w (i - 1) true != w i true
  w (i : Nat) (ok : Bool) : Bool := ok && i < s.size && s.cls i (s.at_ i) == 2
  y (i : Nat) (ok : Bool) : Bool := ok && i < s.size && (let k := s.cls i (s.at_ i); k == 2 || k == 3)

/-- Groups: start and end, plus one, two for each; 0 is a group that did not take part. -/
abbrev Caps := Array Nat

def Caps.put (c : Caps) (n i j : Nat) : Caps :=
  let c := if c.size < 2 * n + 2 then c ++ Array.replicate (2 * n + 2 - c.size) 0 else c
  (c.setIfInBounds (2 * n) (i + 1)).setIfInBounds (2 * n + 1) (j + 1)

/-- The text of a group occurs again at `i`. -/
def again (s : Src) (fold : Bool) (a i : Nat) : Nat → Bool
  | 0 => true
  | n + 1 => i < s.size && (s.at_ a == s.at_ i || (fold && Chars.downcase (s.at_ a) == Chars.downcase (s.at_ i))) &&
      again s fold (a + 1) (i + 1) n

inductive Match (s : Src) : Re → Nat → Caps → Nat → Caps → Prop
  | eps {i c} : Match s .eps i c i c
  | chr {x i c} : i < s.size → s.at_ i = x → Match s (.chr x) i c (i + 1) c
  | set {p i c} : i < s.size → p.has (s.cls i) (s.at_ i) = true → Match s (.set p) i c (i + 1) c
  | assert {a i c} : test s i a = true → Match s (.assert a) i c i c
  | seq {a b i c j c' k c''} : Match s a i c j c' → Match s b j c' k c'' → Match s (.seq a b) i c k c''
  | altL {a b i c j c'} : Match s a i c j c' → Match s (.alt a b) i c j c'
  | altR {a b i c j c'} : Match s b i c j c' → Match s (.alt a b) i c j c'
  | star0 {g a i c} : Match s (.star g a) i c i c
  | starS {g a i c j c' k c''} : Match s (.star g a) i c j c' → Match s a j c' k c'' → Match s (.star g a) i c k c''
  | group {n a i c j c'} : Match s a i c j c' → Match s (.group n a) i c j (c'.put n i j)
  | back {n f i c} {a b : Nat} : c[2 * n]? = some (a + 1) → c[2 * n + 1]? = some (b + 1) →
      again s f a i (b - a) = true → Match s (.back n f) i c (i + (b - a)) c

/-- A single character test, for the loops that need no stack. -/
def Re.single (t : Nat → Nat → Nat) : Re → Option (Nat → Nat → Bool)
  | .chr x => some fun _ c => c == x
  | .set p => some fun i c => p.has (t i) c
  | _ => none

theorem single_match {s : Src} {r : Re} {p : Nat → Nat → Bool} (e : r.single s.cls = some p) {i c}
    (h : i < s.size) (hp : p i (s.at_ i) = true) : Match s r i c (i + 1) c := by
  cases r <;> simp only [Re.single] at e <;> cases e
  · exact .chr h (by simpa using hp)
  · exact .set h hp

section
variable {α : Type} (s : Src)

/-- Give back characters one at a time until the rest matches. -/
def giveBack {r : Re} {g : Bool} {i : Nat} {c : Caps} (k : ∀ j c', Match s (.star g r) i c j c' → Option α) :
    (n : Nat) → (∀ m, m ≤ n → Match s (.star g r) i c (i + m) c) → Option α
  | 0, h => k _ _ (h 0 (Nat.le_refl _))
  | n + 1, h => match k _ _ (h (n + 1) (Nat.le_refl _)) with
    | some r => some r
    | none => giveBack k n fun m hm => h m (by omega)

/-- Take as many characters as `p` allows. -/
def takeAll {r : Re} {g : Bool} {i : Nat} {c : Caps} {p : Nat → Nat → Bool} (e : r.single s.cls = some p) :
    (fuel n : Nat) → (∀ m, m ≤ n → Match s (.star g r) i c (i + m) c) →
    { n : Nat // ∀ m, m ≤ n → Match s (.star g r) i c (i + m) c }
  | 0, n, h => ⟨n, h⟩
  | fuel + 1, n, h =>
    if hp : i + n < s.size ∧ p (i + n) (s.at_ (i + n)) = true then
      takeAll e fuel (n + 1) fun m hm => by
        by_cases q : m = n + 1
        · subst q; exact .starS (h n (Nat.le_refl _)) (single_match e hp.1 hp.2)
        · exact h m (by omega)
    else ⟨n, h⟩

/-- Match `r` at `i`, and continue with every way it can, best first, until `k` succeeds. -/
def run : (r : Re) → (i : Nat) → (c : Caps) → (∀ j c', Match s r i c j c' → Option α) → Option α
  | .eps, i, c, k => k i c .eps
  | .chr x, i, c, k => if h : i < s.size ∧ s.at_ i = x then k _ _ (.chr h.1 h.2) else none
  | .set p, i, c, k => if h : i < s.size ∧ p.has (s.cls i) (s.at_ i) = true then k _ _ (.set h.1 h.2) else none
  | .assert a, i, c, k => if h : test s i a = true then k _ _ (.assert h) else none
  | .seq a b, i, c, k => run a i c fun j c' h => run b j c' fun l c'' h' => k l c'' (.seq h h')
  | .alt a b, i, c, k => match run a i c fun j c' h => k j c' (.altL h) with
    | some r => some r
    | none => run b i c fun j c' h => k j c' (.altR h)
  | .star g a, i, c, k =>
    let slow (_ : Unit) :=
      let rec go : (fuel j : Nat) → (c' : Caps) → Match s (.star g a) i c j c' → Option α
        | 0, j, c', h => k j c' h
        | fuel + 1, j, c', h =>
          let more (_ : Unit) := run a j c' fun l c'' h' => if j < l then go fuel l c'' (.starS h h') else none
          if g then match more () with | some r => some r | none => k j c' h
          else match k j c' h with | some r => some r | none => more ()
      go (s.size + 1 - i) i c .star0
    if g then
      match e : a.single s.cls with
      | some _ =>
        let ⟨n, h⟩ := takeAll s (r := a) (g := g) (i := i) (c := c) e (s.size - i) 0
          (fun m hm => by have : m = 0 := by omega
                          subst this; exact .star0)
        giveBack s k n h
      | none => slow ()
    else slow ()
  | .group n a, i, c, k => run a i c fun j c' h => k j _ (.group h)
  | .back n f, i, c, k =>
    match ha : c[2 * n]?, hb : c[2 * n + 1]? with
    | some (a + 1), some (b + 1) => if h : again s f a i (b - a) = true then k _ _ (.back ha hb h) else none
    | _, _ => none

/-- Whether the syntax table matters for `r`. -/
def Re.asks : Re → Bool
  | .set s => s.classes.any fun (k, _) => match k with | .stx _ | .punct => true | _ => false
  | .assert a => !(a matches .bol | .eol | .bos | .eos | .point)
  | .seq a b | .alt a b => a.asks || b.asks
  | .star _ a | .group _ a => a.asks
  | _ => false

abbrev Found (r : Re) := { m : Nat × Nat × Caps // Match s r m.1 #[] m.2.1 m.2.2 }

def matchAt (r : Re) (i : Nat) : Option (Found s r) := run s r i #[] fun j c h => some ⟨(i, j, c), h⟩

/-- The character every match has to begin with. -/
def Re.lead : Re → Option Nat
  | .chr x => some x
  | .seq a _ => a.lead
  | .group _ a => a.lead
  | _ => none

/-- Skipping a start with another character loses no match. -/
theorem lead_sound {r : Re} {x i j c c'} (e : r.lead = some x) (m : Match s r i c j c') : s.at_ i = x := by
  induction m with
  | chr _ h => cases e; exact h
  | seq _ _ ih _ => exact ih e
  | group _ ih => exact ih e
  | _ => cases e

/-- First match starting in `i`, `i + 1`, ... with at most `n` steps. -/
def forward (r : Re) (lead : Option Nat) : (n i : Nat) → Option (Found s r)
  | 0, _ => none
  | n + 1, i =>
    if (match lead with | some x => s.at_ i != x || i ≥ s.size | none => false) then forward r lead n (i + 1) else
    match matchAt s r i with
    | some m => some m
    | none => forward r lead n (i + 1)

/-- Whether every match of `r` has to start at the beginning of a line. -/
def Re.bolFirst : Re → Bool
  | .assert .bol => true
  | .seq a _ => match a with
    | .assert .bol => true
    | .group _ x => x.bolFirst
    | _ => false
  | .group _ a => a.bolFirst
  | .alt a b => a.bolFirst && b.bolFirst
  | _ => false

/-- Search backward when only line starts can match; most characters are skipped
without trying the whole pattern at each one. -/
def backwardBol (r : Re) (limit : Nat) : (fuel i : Nat) → Option (Found s r)
  | 0, _ => none
  | fuel + 1, i =>
    if i < limit then none else
    if i == s.start || s.at_ (i - 1) == 10 then
      match matchAt s r i with
      | some m => some m
      | none => if i = 0 then none else backwardBol r limit fuel (i - 1)
    else
      if i = 0 then none else backwardBol r limit fuel (i - 1)

/-- Search backward when every match starts with the character `x`. -/
def backwardLead (r : Re) (x limit : Nat) : (fuel i : Nat) → Option (Found s r)
  | 0, _ => none
  | fuel + 1, i =>
    if i < limit then none else
    if i < s.size && s.at_ i == x then
      match matchAt s r i with
      | some m => some m
      | none => if i = 0 then none else backwardLead r x limit fuel (i - 1)
    else
      if i = 0 then none else backwardLead r x limit fuel (i - 1)

def backward (r : Re) (limit : Nat) : (i : Nat) → Option (Found s r)
  | 0 => if limit = 0 then matchAt s r 0 else none
  | i + 1 =>
    if i + 1 < limit then none
    else match r.bolFirst with
      | true => backwardBol s r limit (i + 2) (i + 1)
      | false => match r.lead with
        | some x => backwardLead s r x limit (i + 2) (i + 1)
        | none => match matchAt s r (i + 1) with
          | some m => some m
          | none => backward r limit i
end

/-! ## Parsing -/

structure P where
  re : Re
  pos : Nat
  /-- Next group number. -/
  grp : Nat

def seqs (l : List Re) : Re := match l with
  | [] => .eps
  | [r] => r
  | r :: l => .seq r (seqs l)

def rep (a : Re) (lo : Nat) (hi : Option Nat) (greedy : Bool) : Re :=
  let opt (r : Re) : Re := if greedy then .alt r .eps else .alt .eps r
  let tail : Re := match hi with
    | none => .star greedy a
    | some hi => (List.range (hi - lo)).foldl (fun r _ => opt (.seq a r)) .eps
  (List.range lo).foldl (fun r _ => .seq a r) tail

variable (t : Array Nat) (fold : Bool)

def lit (c : Nat) : Re :=
  if fold && (Chars.downcase c != c || Chars.upcase c != c) then
    .set { ranges := [(Chars.downcase c, Chars.downcase c), (Chars.upcase c, Chars.upcase c)] }
  else .chr c

def className (s : String) : Option Class := match s with
  | "alpha" => some .alpha | "alnum" => some .alnum | "digit" => some .digit | "xdigit" => some .xdigit
  | "upper" => some .upper | "lower" => some .lower | "space" => some (.stx 0) | "blank" => some .blank
  | "word" => some (.stx 2) | "punct" => some .punct | "cntrl" => some .cntrl | "graph" => some .graph
  | "print" => some .graph | "nonascii" => some .nonascii | "multibyte" => some .nonascii
  | "ascii" => some .nonascii | "unibyte" => some .nonascii | _ => none

/-- The rest of `[...]`, from `i`. -/
def bracket : (fuel i : Nat) → (first : Bool) → CharSet → Except String (CharSet × Nat)
  | 0, _, _, _ => .error "Unmatched [ or [^"
  | fuel + 1, i, first, acc =>
    if i ≥ t.size then .error "Unmatched [ or [^" else
    let c := t.getD i 0
    if c = 93 ∧ !first then .ok (acc, i + 1) else
    -- Without an end it is no name of a class.
    let j := if c = 91 ∧ t.getD (i + 1) 0 = 58 then (List.range 12).find? fun k => t.getD (i + 2 + k) 0 = 58 ∧ t.getD (i + 3 + k) 0 = 93 else none
    if j.isSome then
      let name := String.ofList (((t.extract (i + 2) (i + 2 + j.getD 0)).toList).map Char.ofNat)
      let named := j.bind fun k => (className name).map (·, k)
      match named with
      | some (cl, k) => bracket fuel (i + 4 + k) false { acc with
          classes := (cl, name != "ascii" && name != "unibyte") :: acc.classes
          ranges := if name == "print" then (32, 32) :: acc.ranges else acc.ranges }
      | none => .error "Invalid character class name"
    else if t.getD (i + 1) 0 = 45 ∧ i + 2 < t.size ∧ t.getD (i + 2) 0 ≠ 93 then
      bracket fuel (i + 3) false { acc with ranges := (c, t.getD (i + 2) 0) :: acc.ranges }
    else bracket fuel (i + 1) false { acc with ranges := (c, c) :: acc.ranges }

def syntaxClass (c : Nat) : Class := .stx (match Char.ofNat c with
  | '-' | ' ' => 0 | '.' => 1 | 'w' => 2 | '_' => 3 | '(' => 4 | ')' => 5 | '\'' => 6 | '"' => 7 | '$' => 8 | '\\' => 9
  | '/' => 10 | '<' => 11 | '>' => 12 | '@' => 13 | '!' => 14 | '|' => 15 | _ => 99)

def nat (i : Nat) : (fuel : Nat) → Nat → Nat × Nat
  | 0, acc => (acc, i)
  | f + 1, acc => let c := t.getD i 0
    if 48 ≤ c ∧ c ≤ 57 then nat (i + 1) f (acc * 10 + (c - 48)) else (acc, i)

/-- Alternatives until `\)` or the end.  `alts` and `cur` are collected last first. -/
def alts : (fuel i grp : Nat) → (done : List Re) → (cur : List Re) → Except String P
  | 0, _, _, _, _ => .error "Regular expression too big"
  | fuel + 1, i, grp, done, cur =>
    let finish (_ : Unit) : Re := (done.foldl (fun r a => .alt a r) (seqs cur.reverse))
    if i ≥ t.size then .ok ⟨finish (), i, grp⟩ else
    let c := t.getD i 0
    let d := t.getD (i + 1) 0
    let next (r : Re) (j : Nat) := alts fuel j grp done (r :: cur)
    let atStart := cur.isEmpty
    if c = 92 then
      if i + 1 ≥ t.size then .error "Trailing backslash" else
      match Char.ofNat d with
      | '|' => alts fuel (i + 2) grp (seqs cur.reverse :: done) []
      | ')' => .ok ⟨finish (), i, grp⟩
      | '(' =>
        let q := t.getD (i + 2) 0 == 63
        let (num, j) := if q then nat t (i + 3) 9 0 else (0, i + 2)
        let shy := q && num == 0
        let j := if q then j + 1 else j
        let n := if shy then 0 else if num ≠ 0 then num else grp
        do
          let p ← alts fuel j (if shy || num ≠ 0 then grp else grp + 1) [] []
          if t.getD p.pos 0 = 92 ∧ t.getD (p.pos + 1) 0 = 41 then
            alts fuel (p.pos + 2) p.grp done ((if shy then p.re else .group n p.re) :: cur)
          else .error "Unmatched ( or \\("
      | '{' => match cur with
        | [] => next (lit fold 123) (i + 2)
        | r :: cur =>
          let (lo, j) := nat t (i + 2) 9 0
          let (hi, j) := if t.getD j 0 = 44 then
              let (h, k) := nat t (j + 1) 9 0; (if k = j + 1 then none else some h, k)
            else (some lo, j)
          if t.getD j 0 = 92 ∧ t.getD (j + 1) 0 = 125 then alts fuel (j + 2) grp done (rep r lo hi true :: cur)
          else .error "Invalid content of \\{\\}"
      | '`' => next (.assert .bos) (i + 2)
      | '\'' => next (.assert .eos) (i + 2)
      | '=' => next (.assert .point) (i + 2)
      | 'b' => next (.assert .wordB) (i + 2)
      | 'B' => next (.assert .notWordB) (i + 2)
      | '<' => next (.assert .wordStart) (i + 2)
      | '>' => next (.assert .wordEnd) (i + 2)
      | '_' => if t.getD (i + 2) 0 = 60 then next (.assert .symStart) (i + 3) else next (.assert .symEnd) (i + 3)
      | 'w' => next (.set { classes := [(.stx 2, true)] }) (i + 2)
      | 'W' => next (.set { classes := [(.stx 2, true)], neg := true }) (i + 2)
      | 's' => next (.set { classes := [(syntaxClass (t.getD (i + 2) 0), true)] }) (i + 3)
      | 'S' => next (.set { classes := [(syntaxClass (t.getD (i + 2) 0), true)], neg := true }) (i + 3)
      | _ => if 49 ≤ d ∧ d ≤ 57 then next (.back (d - 48) fold) (i + 2) else next (lit fold d) (i + 2)
    else if (c = 42 ∨ c = 43 ∨ c = 63) ∧ !atStart then
      match cur with
      | .assert .bol :: _ => next (lit fold c) (i + 1)
      | r :: cur =>
        let lazy := d == 63
        let j := if lazy then i + 2 else i + 1
        let r' := if c = 42 then .star (!lazy) r else if c = 43 then .seq r (.star (!lazy) r) else rep r 0 (some 1) (!lazy)
        alts fuel j grp done (r' :: cur)
      | [] => next (lit fold c) (i + 1)
    else if c = 94 ∧ atStart then next (.assert .bol) (i + 1)
    else if c = 36 ∧ (i + 1 = t.size ∨ (d = 92 ∧ (t.getD (i + 2) 0 = 41 ∨ t.getD (i + 2) 0 = 124))) then next (.assert .eol) (i + 1)
    else if c = 46 then next (.set { ranges := [(10, 10)], neg := true }) (i + 1)
    else if c = 91 then do
      let neg := d == 94
      let (s, j) ← bracket t (t.size + 1) (if neg then i + 2 else i + 1) true { neg, fold }
      next (.set s) j
    else next (lit fold c) (i + 1)

def parse : Except String Re := do
  let p ← alts t fold (2 * t.size + 2) 0 1 [] []
  if p.pos < t.size then .error "Unmatched ) or \\)" else .ok p.re

end Regex
