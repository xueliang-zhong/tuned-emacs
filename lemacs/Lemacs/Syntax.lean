import Lemacs.Chars
/-!
# Syntax: strings, comments and lists

A character has a descriptor: its class (0 to 15, as in Emacs), flags from bit 16, and one more
than the matching character from bit 24.  The scanner goes from token to token; the type of `adv`
says that every step moves ahead and stays within the bound, which is why `run` ends.
-/

namespace Syn

/-- Descriptors by position, and the characters there. -/
structure Env where
  syn : Nat → Nat
  ch : Nat → Nat

@[inline] def cls (d : Nat) : Nat := d % 65536
@[inline] def flag (k d : Nat) : Bool := (d >>> (16 + k)) % 2 == 1
@[inline] def start1 (d : Nat) : Bool := flag 0 d
@[inline] def start2 (d : Nat) : Bool := flag 1 d
@[inline] def end1 (d : Nat) : Bool := flag 2 d
@[inline] def end2 (d : Nat) : Bool := flag 3 d
@[inline] def isPrefix (d : Nat) : Bool := flag 4 d
@[inline] def nests (a b : Nat) : Bool := flag 6 a || flag 6 b
/-- The comment style: `b` counts in the first of the two only, `c` in both. -/
def style (a b : Nat) : Nat := (if flag 5 a then 1 else 0) + (if flag 7 a || flag 7 b then 2 else 0)
/-- The style of comments between fences. -/
def fence : Nat := 4
/-- In place of the last descriptor, when it is used up. -/
def used : Nat := 16
@[inline] def quoting (c : Nat) : Bool := c == 9 || c == 10
@[inline] def inWord (c : Nat) : Bool := c == 2 || c == 3

inductive Mode | code | sym | quote | str (quoted : Bool) | com
deriving DecidableEq, Repr

structure St where
  depth : Int := 0
  low : Int := 0
  /-- Starts of the open lists, innermost first. -/
  opens : List Nat := []
  /-- Start of the expression that is being read, and of the last complete one. -/
  last : Option Nat := none
  whole : Option Nat := none
  mode : Mode := .code
  /-- What ends the string; nothing for a string between fences. -/
  term : Option Nat := none
  /-- How deep comments are nested; -1 if they are not. -/
  nest : Int := -1
  style : Nat := 0
  /-- Start of the string or comment. -/
  start : Nat := 0
  prev : Nat := used

/-- Why to stop after a step. -/
inductive Ev | none | depth | comment | commentEnd | string
deriving DecidableEq

def St.enter (st : St) (start style : Nat) (nested : Bool) : St :=
  { st with mode := .com, start, style, nest := if nested then 1 else -1, prev := used }

/-- What comes after `p`: one character was passed, or two if there is one to look at. -/
abbrev Next (two : Bool) (p : Nat) := { r : St × Nat × Ev // r.2.1 = p + 1 ∨ (two = true ∧ r.2.1 = p + 2) }

theorem Next.ahead {stop p : Nat} (hp : p < stop) (r : Next (decide (p + 1 < stop)) p) :
    p < r.1.2.1 ∧ r.1.2.1 ≤ stop := by
  have := r.2; simp only [decide_eq_true_eq] at this; omega

variable (e : Env)

/-- One step outside of strings, comments and symbols.  `two`: the character after `p` counts. -/
def advCode (two : Bool) (st : St) (p : Nat) : Next two p :=
  let s := e.syn p
  let one (st : St) (v : Ev) : Next two p := ⟨(st, p + 1, v), .inl rfl⟩
  if start1 st.prev && start2 s then one (st.enter (p - 1) (style s st.prev) (nests s st.prev)) .comment else
  if h2 : two = true ∧ start1 s = true ∧ start2 (e.syn (p + 1)) = true then
    let s2 := e.syn (p + 1)
    ⟨(st.enter p (style s2 s) (nests s2 s), p + 2, .comment), .inr ⟨h2.1, rfl⟩⟩
  else
    let c := cls s
    if c == 14 then one (st.enter p fence false) .comment else
    if c == 11 then one (st.enter p (style s 0) (nests s 0)) .comment else
    let st := { st with prev := s }
    if isPrefix s then one st .none else
    if inWord c then one { st with last := some p, mode := .sym } .none else
    if quoting c then one { st with last := some p, mode := .quote } .none else
    if c == 4 then
      one { st with depth := st.depth + 1, opens := p :: st.opens, last := none, whole := none } .depth else
    if c == 5 then
      let depth := st.depth - 1
      let low := min st.low depth
      match st.opens with
      | o :: opens => one { st with depth, low, opens, last := some o, whole := some o } .depth
      | [] => one { st with depth, low, whole := st.last } .depth
    else if c == 7 || c == 15 then
      one { st with last := some p, start := p, mode := .str false, term := if c == 7 then some (e.ch p) else none } .string
    else one st .none

def ends (nested : Bool) (nest : Int) : Bool := if nested then nest > 0 else nest < 0

def adv (two : Bool) (st : St) (p : Nat) : Next two p :=
  let one (st : St) (v : Ev) : Next two p := ⟨(st, p + 1, v), .inl rfl⟩
  match st.mode with
  | .code => advCode e two st p
  | .quote => one { st with mode := .sym, prev := e.syn p } .none
  | .sym =>
    let s := e.syn p
    let c := cls s
    if start1 st.prev && start2 s then
      one (st.enter (p - 1) (style s st.prev) (nests s st.prev)) .comment
    else if quoting c then one { st with mode := .quote, prev := s } .none
    else if inWord c || c == 6 then one { st with prev := s } .none
    else advCode e two { st with mode := .code, whole := st.last, prev := used } p
  | .str q =>
    let s := e.syn p
    let st := { st with prev := s }
    if q then one { st with mode := .str false } .none else
    let c := cls s
    if (match st.term with | some t => c == 7 && e.ch p == t | none => c == 15) then
      one { st with mode := .code, whole := st.last } .string
    else if quoting c then one { st with mode := .str true } .none
    else one st .none
  | .com =>
    let s := e.syn p
    let c := cls s
    let q := st.prev
    let out (_ : Unit) := one { st with mode := .code, nest := -1, style := 0, prev := used } .commentEnd
    if end1 q && end2 s && style q s == st.style && ends (nests q s) st.nest then
      if st.nest ≤ 1 then out () else one { st with nest := st.nest - 1, prev := used } .none
    else if st.nest > 0 && start1 q && start2 s && style s q == st.style && nests q s then
      one { st with nest := st.nest + 1, prev := used } .none
    else if c == 12 && style s 0 == st.style && ends (flag 6 s) st.nest then
      if st.nest ≤ 1 then out () else one { st with nest := st.nest - 1, prev := s } .none
    else if c == 14 && st.style == fence then out ()
    else if st.nest > 0 && c == 11 && flag 6 s && style s 0 == st.style then
      one { st with nest := st.nest + 1, prev := s } .none
    else one { st with prev := s } .none

/-- One step of a scan that ends at `stop`. -/
@[inline] def step (stop : Nat) (st : St) (p : Nat) : Next (decide (p + 1 < stop)) p := adv e (decide (p + 1 < stop)) st p

/-- Away from the bound, a step does not depend on it: the scan of a longer part of the text goes
through the same states, so it can continue from one of them. -/
theorem step_bound (st : St) (p a b : Nat) (ha : p + 1 < a) (hb : p + 1 < b) :
    (step e a st p).1 = (step e b st p).1 := by
  simp only [step]; rw [decide_eq_true ha, decide_eq_true hb]

structure Stops where
  depth : Option Int := none
  before : Bool := false
  comment : Bool := false
  bounds : Bool := false

/-- Whether an expression begins at `p`. -/
def begins (stop : Nat) (st : St) (p : Nat) : Bool :=
  let s := e.syn p
  let c := cls s
  let code := !(start1 st.prev && start2 s) && !(p + 1 < stop && start1 s && start2 (e.syn (p + 1))) && !isPrefix s &&
    (inWord c || quoting c || c == 4 || c == 7 || c == 15)
  match st.mode with
  | .code => code
  | .sym => !(inWord c || quoting c || c == 6) && code
  | _ => false

def run (w : Stops) (stop : Nat) (st : St) (p : Nat) : St × Nat :=
  if hp : p < stop then
    if w.before && begins e stop st p then (st, p) else
    match step e stop st p, Next.ahead hp (step e stop st p) with
    | ⟨(st', q, v), _⟩, hq =>
      if (match v with
        | .none => false
        | .depth => w.depth == some st'.depth
        | .comment => w.comment || w.bounds
        | .commentEnd | .string => w.bounds) then (st', q)
      else
        have : stop - q < stop - p := by have := hq.1; simp only at this; omega
        run w stop st' q
  else (st, p)
termination_by stop - p

/-- Pass the rest of a comment. -/
def comEnd (stop : Nat) (st : St) (p : Nat) : Except Nat Nat :=
  if hp : p < stop then
    match step e stop st p, Next.ahead hp (step e stop st p) with
    | ⟨(st', q, _), _⟩, hq =>
      if st'.mode = .com then
        have : stop - q < stop - p := by have := hq.1; simp only at this; omega
        comEnd stop st' q
      else .ok q
  else .error p
termination_by stop - p

/-- Whether the character at `p` is quoted by the ones before it. -/
def quoted (beg : Nat) : Nat → Bool
  | 0 => false
  | p + 1 => if p < beg then false else if quoting (cls (e.syn p)) then !quoted beg p else false

/-- The start of the comment that ends at `p`, before its ender, seen from `from_`. -/
def comStartFrom (p : Nat) (nested : Bool) (sty : Nat) : (fuel from_ : Nat) → Option Nat
  | 0, _ => none
  | f + 1, from_ =>
    let (st, _) := run e {} p {} from_
    if st.mode = .com then
      if st.style = sty ∧ st.nest = (if nested then 1 else -1) then some st.start
      -- `p` is inside another comment; ours may have begun in there.
      else if st.start + 2 < p then comStartFrom p nested sty f (st.start + 2) else none
    else none

inductive Quote | none | char (c : Nat) | strings | comments
deriving DecidableEq

/-- What was seen on the way back: the string one seems to be in, the best start so far, how deep. -/
structure Back where
  str : Quote := .none
  lost : Bool := false
  found : Option Nat := none
  nest : Nat := 1
  prev : Nat := 0

/-- The start of the comment that ends at `p`: go back over strings in pairs to the first starter that
no other ender comes after, and read from the beginning if that leaves a doubt. -/
def comStart (beg p : Nat) (nested : Bool) (sty : Nat) : Option Nat := go (p - beg) {} p
where
  doubt (_ : Unit) : Option Nat := comStartFrom e p nested sty (p - beg + 1) beg
  go : Nat → Back → Nat → Option Nat
    | 0, b, _ => b.found
    | f + 1, b, i =>
      let i := i - 1
      let q := b.prev
      let s := e.syn i
      let b := { b with prev := s }
      let c := cls s
      let two := start1 s && start2 q && style q s == sty && nests q s == nested
      let twoEnd := end1 s && end2 q
      let starts := two || c == 11
      if (i > beg && (twoEnd || starts)) && (let s0 := e.syn (i - 1)
          ((starts || nested) && end2 s && end1 s0) ||
          ((twoEnd || nested) && start2 s && style s q == sty && start1 s0)) then doubt () else
      -- What starts a comment and ends one starts it the first time.
      let twoEnd := twoEnd && !(two && b.found.isNone)
      if !twoEnd && !two && c == 11 && (style s 0 != sty || flag 6 s != nested) then go f b i else
      let c := if twoEnd then 12 else if two then 11 else c
      if c != 12 && quoted e beg i then go f b i else
      if c == 7 || c == 14 || c == 15 then
        let k : Quote := if c == 7 then .char (e.ch i) else if c == 15 then .strings else .comments
        go f (if b.str = .none then { b with str := k } else if b.str = k then { b with str := .none } else { b with lost := true }) i
      else if c == 11 then
        if b.str ≠ .none || b.lost then doubt () else
        if !nested then go f { b with found := some i } i
        else if b.nest ≤ 1 then some i else go f { b with nest := b.nest - 1 } i
      else if c == 12 then
        if style s 0 == sty && ((twoEnd && flag 6 q) || flag 6 s) == nested then
          if nested then go f { b with nest := b.nest + 1 } i else b.found
        else go f (if b.found.isSome || e.ch i != 10 then { b with lost := true } else b) i
      else go f b i

inductive Scan | at_ (p : Nat) | none | bad (early : Bool) (a b : Nat)

structure Opts where
  beg : Nat
  stop : Nat
  sexp : Bool
  comments : Bool

def symEnd (stop : Nat) : Nat → Nat → Option Nat
  | 0, p => some p
  | f + 1, p => if p ≥ stop then some p else
    let c := cls (e.syn p)
    if quoting c then (if p + 1 ≥ stop then none else symEnd stop f (p + 2))
    else if inWord c || c == 6 then symEnd stop f (p + 1) else some p

def strEnd (stop : Nat) (term : Option Nat) : Nat → Nat → Except Nat Nat
  | 0, p => .error p
  | f + 1, p => if p ≥ stop then .error p else
    let c := cls (e.syn p)
    if (match term with | some t => c == 7 && e.ch p == t | none => c == 15) then .ok (p + 1)
    else strEnd stop term f (if quoting c then p + 2 else p + 1)

/-- To the end of the next expression, or of the list `depth` levels up. -/
def ahead (o : Opts) (low : Int) : (fuel p : Nat) → (depth : Int) → (math : Bool) → (good : Nat) → Scan
  | 0, _, _, _, _ => .none
  | f + 1, p, depth, math, good =>
    if p ≥ o.stop then (if depth ≠ 0 then .bad false good p else .none) else
    let good := if depth = low then p else good
    let s := e.syn p
    let s2 := e.syn (p + 1)
    let two := p + 1 < o.stop && start1 s && start2 s2 && o.comments
    let go (q : Nat) := ahead o low f q depth math good
    let close (q : Nat) (math : Bool) :=
      if depth = 1 then .at_ q else if depth - 1 < low then .bad true good q else ahead o low f q (depth - 1) math good
    let c := if two then 11 else cls s
    let q := if two then p + 2 else p + 1
    if isPrefix s then go q else
    let word (q : Nat) := if depth ≠ 0 || !o.sexp then go q else
      match symEnd e o.stop f q with | some q => .at_ q | none => .bad false good o.stop
    if quoting c then (if q ≥ o.stop then .bad false good q else word (q + 1)) else
    if inWord c then word q else
    if c == 11 || c == 14 then
      if !o.comments then go q else
      let st : St := if c == 14 then ({} : St).enter p fence false
        else if two then ({} : St).enter p (style s2 s) (nests s2 s) else ({} : St).enter p (style s 0) (nests s 0)
      match comEnd e o.stop st q with
      | .ok q => go q
      | .error q => if depth = 0 then .at_ q else .bad false good q
    else if c == 8 && o.sexp then
      let q := if q < o.stop && e.ch q == e.ch p then q + 1 else q
      if math then close q false else if depth = -1 then .at_ q else ahead o low f q (depth + 1) true good
    else if c == 4 then (if depth = -1 then .at_ q else ahead o low f q (depth + 1) math good)
    else if c == 5 then close q math
    else if c == 7 || c == 15 then
      match strEnd e o.stop (if c == 7 then some (e.ch p) else none) f q with
      | .ok q => if depth = 0 && o.sexp then .at_ q else go q
      | .error q => .bad false good q
    else go q

def symStart (beg : Nat) : Nat → Nat → Nat
  | 0, p => p
  | f + 1, p => if p ≤ beg then p else
    let c := cls (e.syn (p - 1))
    if c == 12 then p else
    if quoted e beg (p - 1) then symStart beg f (p - 2) else
    if inWord c || c == 6 then symStart beg f (p - 1) else p

def strStart (beg : Nat) (is : Nat → Bool) : Nat → Nat → Option Nat
  | 0, _ => none
  | f + 1, p => if p ≤ beg then none else
    if !quoted e beg (p - 1) && is (p - 1) then some (p - 1) else strStart beg is f (p - 1)

/-- A comment ender whose last character is at `p`: where it begins, its style, whether it nests. -/
def ender (beg p : Nat) : Option (Nat × Nat × Bool) :=
  let s := e.syn p
  let s1 := e.syn (p - 1)
  if beg < p && end2 s && end1 s1 then some (p - 1, style s1 s, nests s s1)
  else if cls s == 12 then some (p, style s 0, nests s 0) else none

/-- To the start of the expression before, or of the list `depth` levels up. -/
def behind (o : Opts) (low : Int) : (fuel p : Nat) → (depth : Int) → (math : Bool) → (good : Nat) → Scan
  | 0, _, _, _, _ => .none
  | f + 1, p, depth, math, good =>
    if p ≤ o.beg then (if depth ≠ 0 then .bad false good p else .none) else
    let p := p - 1
    let good := if depth = low then p else good
    let s := e.syn p
    let c := cls s
    let go (q : Nat) := behind o low f q depth math good
    let opn (q : Nat) (math : Bool) :=
      if depth = 1 then .at_ q else if depth - 1 < low then .bad true good q else behind o low f q (depth - 1) math good
    let word (q : Nat) := if depth ≠ 0 || !o.sexp then go q else .at_ (symStart e o.beg f q)
    match (if o.comments || c == 12 then ender e o.beg p else none) with
    | some (q, sty, nested) =>
      if !o.comments then go p else
      match comStart e o.beg q nested sty with | some q => go q | none => go q
    | none =>
      if quoted e o.beg p then word (p - 1) else
      if isPrefix s then go p else
      if inWord c || quoting c then word p else
      if c == 8 && o.sexp then
        let q := if p > o.beg && e.ch (p - 1) == e.ch p then p - 1 else p
        if math then opn q false else if depth = -1 then .at_ q else behind o low f q (depth + 1) true good
      else if c == 5 then (if depth = -1 then .at_ p else behind o low f p (depth + 1) math good)
      else if c == 4 then opn p math
      else if c == 7 || c == 14 || c == 15 then
        let is (q : Nat) := cls (e.syn q) == c && (c != 7 || e.ch q == e.ch p)
        match strStart e o.beg is f p with
        | some q => if c != 14 && depth = 0 && o.sexp then .at_ q else go q
        | none => .bad false good o.beg
      else go p

def scan (o : Opts) (from_ : Nat) (count depth : Int) : Scan :=
  let fuel := o.stop - o.beg + 2
  let low := min depth 0
  let rec go : Nat → Nat → Int → Scan
    | 0, p, _ => .at_ p
    | n + 1, p, depth =>
      match (if count > 0 then ahead e o low fuel p depth false from_ else behind e o low fuel p depth false from_) with
      | .at_ q => go n q 0
      | r => r
  go count.natAbs (max o.beg (min from_ o.stop)) depth

/-- Pass a comment and the space before it.  The second part tells whether there was one. -/
def comAhead (stop : Nat) : Nat → Nat → Nat × Bool
  | 0, p => (p, false)
  | f + 1, p =>
    if p ≥ stop then (p, false) else
    let s := e.syn p
    let s2 := e.syn (p + 1)
    let c := cls s
    let done (st : St) (q : Nat) := match comEnd e stop st q with | .ok q => (q, true) | .error q => (q, false)
    if p + 1 < stop && start1 s && start2 s2 then done (({} : St).enter p (style s2 s) (nests s2 s)) (p + 2)
    else if c == 0 || (c == 12 && e.ch p == 10) then comAhead stop f (p + 1)
    else if c == 14 then done (({} : St).enter p fence false) (p + 1)
    else if c == 11 then done (({} : St).enter p (style s 0) (nests s 0)) (p + 1)
    else (p, false)

def comBehind (beg : Nat) : Nat → Nat → Nat × Bool
  | 0, p => (p, false)
  | f + 1, p =>
    if p ≤ beg then (beg, false) else
    let p := p - 1
    let s := e.syn p
    let c := cls s
    let end_ := match ender e beg p with
      | some (q, sty, n) => if q < p && quoted e beg q then (if c == 12 then some (p, style s 0, nests s 0) else none) else some (q, sty, n)
      | none => none
    match end_ with
    | some (q, sty, nested) =>
      match comStart e beg q nested sty with
      | some q => (q, true)
      | none => if e.ch p == 10 then comBehind beg f q else (p + 1, false)
    | none =>
      if c == 14 then match strStart e beg (fun q => cls (e.syn q) == 14) f p with | some q => (q, true) | none => (p + 1, false)
      else if c == 0 && !quoted e beg p then comBehind beg f p else (p + 1, false)

def comments (beg stop p : Nat) (count : Int) : Nat × Bool :=
  let rec go : Nat → Nat → Nat × Bool
    | 0, p => (p, true)
    | n + 1, p => match (if count > 0 then comAhead e stop (stop - beg + 1) p else comBehind e beg (stop - beg + 1) p) with
      | (q, true) => go n q
      | r => r
  go count.natAbs p

end Syn
