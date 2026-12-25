import Lemacs.Api
import Lemacs.Symbols
/-!
# Byte code of Emacs, translated

A compiled function of Emacs works on a stack of values; what has to be undone at the end of a `let`
or a handler is on another one.  Here both are on the stack of the machine.  So the translation knows
for every instruction what is on the stack below it (`Lay`), and with that each place `n` below the
top is a slot of the frame.  `flow` finds the layouts by following the code; `sound` then checks that
wherever two ways meet the layouts are the same, and nothing is translated that did not pass.
-/

namespace BC

inductive Item
  | op
  /-- A value nobody needs, but which stands below an entry. -/
  | dead
  /-- What has to be undone.  `first`: the first entry of its group; one `unbind` counts groups. -/
  | bind (first : Bool) | unwind | handler
deriving DecidableEq, Repr, Inhabited

def Item.size : Item → Nat | .op | .dead => 1 | _ => 5
def Item.isEntry : Item → Bool | .op | .dead => false | _ => true

/-- What is on the stack, the bottom first: the arguments, then what the function puts there. -/
abbrev Lay := Array Item

variable (np : Nat)

/-- The slot of item `i`: after the arguments come two that the machine uses. -/
def slot (l : Lay) (i : Nat) : Nat :=
  let s := (l.extract 0 i).foldl (fun n x => n + x.size) 0
  if i < np then s else s + 2

/-- The indices of the values, the last on top. -/
def ops (l : Lay) : Array Nat := (Array.range l.size).filter fun i => l.getD i .dead == .op

inductive Act
  | const (k : Nat) | ref (n : Nat) | set (n : Nat) | drop (n : Nat) (keep : Bool) | dup
  | varref (k : Nat) | varset (k : Nat) | varbind (k : Nat) | unbind (n : Nat)
  | op1 (o : Op1) | op2 (o : Op2) | fn (f : String) (n : Nat) | call (n : Nat)
  | goto (t : Nat) | ifNil (t : Nat) | ifNot (t : Nat) | ifNilKeep (t : Nat) | ifNotKeep (t : Nat)
  | ret | catch_ (t : Nat) | cond (t : Nat) | popHandler | unwind | save (f : String) | switch
  | bad (c : Nat)
deriving Repr, Inhabited

variable (code : Array Nat)

def byte (i : Nat) : Nat := code.getD i 0 % 256
def two (i : Nat) : Nat := byte code i + 256 * byte code (i + 1)

/-- The instruction at `i`, and where the next one is. -/
def decode (i : Nat) : Act × Nat :=
  let c := byte code i
  let fam (b : Nat) : Nat × Nat :=
    let r := c - b
    if r < 6 then (r, i + 1) else if r = 6 then (byte code (i + 1), i + 2) else (two code (i + 1), i + 3)
  let one (a : Act) := (a, i + 1)
  let jump (f : Nat → Act) := (f (two code (i + 1)), i + 3)
  if c < 8 then let (n, j) := fam 0; (.ref n, j)
  else if c < 16 then let (n, j) := fam 8; (.varref n, j)
  else if c < 24 then let (n, j) := fam 16; (.varset n, j)
  else if c < 32 then let (n, j) := fam 24; (.varbind n, j)
  else if c < 40 then let (n, j) := fam 32; (.call n, j)
  else if c < 48 then let (n, j) := fam 40; (.unbind n, j)
  else if c ≥ 192 then one (.const (c - 192))
  else match c with
  | 48 => one .popHandler | 49 => jump .cond | 50 => jump .catch_
  | 56 => one (.op2 .nth) | 57 => one (.op1 .symbolp) | 58 => one (.op1 .consp) | 59 => one (.op1 .stringp)
  | 60 => one (.op1 .listp) | 61 => one (.op2 .eq) | 62 => one (.op2 .memq) | 63 => one (.op1 .not)
  | 64 => one (.op1 .car) | 65 => one (.op1 .cdr) | 66 => one (.op2 .cons)
  | 67 => one (.fn "list" 1) | 68 => one (.fn "list" 2) | 69 => one (.fn "list" 3) | 70 => one (.fn "list" 4)
  | 71 => one (.fn "length" 1) | 72 => one (.op2 .aref) | 73 => one (.fn "aset" 3)
  | 74 => one (.fn "symbol-value" 1) | 75 => one (.fn "symbol-function" 1) | 76 => one (.fn "set" 2)
  | 77 => one (.fn "fset" 2) | 78 => one (.fn "get" 2) | 79 => one (.fn "substring" 3)
  | 80 => one (.fn "concat" 2) | 81 => one (.fn "concat" 3) | 82 => one (.fn "concat" 4)
  | 83 => one (.op1 .sub1) | 84 => one (.op1 .add1) | 85 => one (.op2 .numEq) | 86 => one (.op2 .gt)
  | 87 => one (.op2 .lt) | 88 => one (.op2 .le) | 89 => one (.op2 .ge) | 90 => one (.op2 .sub)
  | 91 => one (.fn "-" 1) | 92 => one (.op2 .add) | 93 => one (.fn "max" 2) | 94 => one (.fn "min" 2)
  | 95 => one (.op2 .mul)
  | 96 => one (.fn "point" 0) | 98 => one (.fn "goto-char" 1) | 99 => one (.fn "insert" 1)
  | 100 => one (.fn "point-max" 0) | 101 => one (.fn "point-min" 0) | 102 => one (.fn "char-after" 1)
  | 103 => one (.fn "following-char" 0) | 104 => one (.fn "preceding-char" 0) | 105 => one (.fn "current-column" 0)
  | 106 => one (.fn "indent-to" 1) | 108 => one (.fn "eolp" 0) | 109 => one (.fn "eobp" 0) | 110 => one (.fn "bolp" 0)
  | 111 => one (.fn "bobp" 0) | 112 => one (.fn "current-buffer" 0) | 113 => one (.fn "set-buffer" 1)
  | 97 | 114 => one (.save "%save-buffer") | 116 => one (.fn "interactive-p" 0)
  | 117 => one (.fn "forward-char" 1) | 118 => one (.fn "forward-word" 1)
  | 119 => one (.fn "skip-chars-forward" 2) | 120 => one (.fn "skip-chars-backward" 2)
  | 121 => one (.fn "forward-line" 1) | 122 => one (.fn "char-syntax" 1) | 123 => one (.fn "buffer-substring" 2)
  | 124 => one (.fn "delete-region" 2) | 125 => one (.fn "narrow-to-region" 2) | 126 => one (.fn "widen" 0)
  | 127 => one (.fn "end-of-line" 1)
  | 129 => (.const (two code (i + 1)), i + 3)
  | 130 => jump .goto | 131 => jump .ifNil | 132 => jump .ifNot | 133 => jump .ifNilKeep | 134 => jump .ifNotKeep
  | 135 => one .ret | 136 => one (.drop 1 false) | 137 => one .dup
  | 138 => one (.save "%save-excursion") | 140 => one (.save "%save-restriction") | 142 => one .unwind
  | 147 => one (.fn "set-marker" 3) | 148 => one (.fn "match-beginning" 1) | 149 => one (.fn "match-end" 1)
  | 150 => one (.fn "upcase" 1) | 151 => one (.fn "downcase" 1) | 152 => one (.fn "string=" 2)
  | 153 => one (.fn "string<" 2) | 154 => one (.fn "equal" 2) | 155 => one (.op2 .nthcdr) | 156 => one (.op2 .elt)
  | 157 => one (.fn "member" 2) | 158 => one (.op2 .assq) | 159 => one (.fn "nreverse" 1) | 160 => one (.op2 .setcar)
  | 161 => one (.op2 .setcdr) | 162 => one (.op1 .carSafe) | 163 => one (.op1 .cdrSafe) | 164 => one (.fn "nconc" 2)
  | 165 => one (.fn "/" 2) | 166 => one (.fn "%" 2) | 167 => one (.fn "numberp" 1) | 168 => one (.op1 .integerp)
  | 175 => (.fn "list" (byte code (i + 1)), i + 2) | 176 => (.fn "concat" (byte code (i + 1)), i + 2)
  | 177 => (.fn "insert" (byte code (i + 1)), i + 2)
  | 178 => (.set (byte code (i + 1)), i + 2) | 179 => (.set (two code (i + 1)), i + 3)
  | 182 => let n := byte code (i + 1); (.drop (n % 128) (n ≥ 128), i + 2)
  | 183 => one .switch
  | c => one (.bad c)

/-- What the translation needs to know of the constants. -/
structure Info where
  /-- For a constant that is a table of a `switch`: its keys and the places in the code. -/
  table : Nat → List (Val × Nat)
  /-- The function that compares its keys. -/
  test : Nat → String
  /-- Variables that `setq` makes local to the buffer: a binding of one is noted. -/
  auto_ : Nat → Bool

variable (info : Info)

/-- Without the `n` values on top.  One that stands below an entry, or is an argument, stays there, dead. -/
def takeOps (l : Lay) : Nat → Option Lay
  | 0 => some l
  | n + 1 => match (ops l).back? with
    | none => none
    | some j => takeOps (if j + 1 = l.size ∧ np ≤ j then l.pop else l.setIfInBounds j .dead) n

/-- How many of the `n` values on top stand above the last entry and the arguments, if not all do. -/
def apart (l : Lay) (n : Nat) : Option Nat :=
  let k := (go l.size).1
  if n ≤ k then none else some k
where
  go : Nat → Nat × Unit
    | 0 => (0, ())
    | i + 1 => if np ≤ i && l.getD i .dead == .op then ((go i).1 + 1, ()) else (0, ())

/-- `takeOps` at once when the values are all on top, as they nearly always are. -/
def takeTop (l : Lay) (n : Nat) : Option Lay :=
  if n ≤ l.size ∧ np ≤ l.size - n ∧ plain n then some (l.extract 0 (l.size - n)) else takeOps np l n
where
  plain : Nat → Bool
    | 0 => true
    | k + 1 => l.getD (l.size - (k + 1)) .dead == .op && plain k

/-- The entries of the last group: the index of its first one. -/
def group (l : Lay) : Option Nat := go l.size
where
  go : Nat → Option Nat
    | 0 => none
    | i + 1 => match l.getD i .op with
      | .bind true | .unwind => some i
      | .handler => none
      | _ => go i

/-- `l` without the last group, whose first entry is item `i`; and the item from which the stack has to
be made anew, because dead values go too when no other entry stands above them. -/
def leave (l : Lay) (i : Nat) : Lay × Nat :=
  let low := firstDead i i
  (l.extract 0 low ++ (l.extract low l.size).filter (· == .op), low)
where
  firstDead : Nat → Nat → Nat
    | 0, low => low
    | j + 1, low => if j < np then low else match l.getD j .op with | .dead => firstDead j j | .op => firstDead j low | _ => low

def leaves (l : Lay) : Nat → Option Lay
  | 0 => some l
  | n + 1 => do leaves (leave np l (← group l)).1 n

def topHandler (l : Lay) : Option Nat := go l.size
where
  go : Nat → Option Nat
    | 0 => none
    | i + 1 => match l.getD i .op with | .op => go i | .handler => some i | _ => none

/-- After the instruction at `i` with the layout `l`: the places that can be next, each with its layout. -/
def next (l : Lay) (i : Nat) : Option (List (Nat × Lay)) := do
  let (a, j) := decode code i
  let after (l : Lay) := some [(j, l)]
  let uses (n : Nat) := takeTop np l n
  match a with
  | .const _ | .dup | .varref _ => after (l.push .op)
  | .ref n => if n < (ops l).size then after (l.push .op) else none
  | .set n => if 0 < n ∧ n < (ops l).size then after (← uses 1) else none
  | .drop n keep => if keep then after ((← uses (n + 1)).push .op) else after (← uses n)
  | .varset _ => after (← uses 1)
  | .varbind k => let l := (← uses 1).push .dead
                  after (if info.auto_ k then ((l.push .dead).push (.bind true)).push (.bind false) else l.push (.bind true))
  | .unbind n => after (← leaves np l n)
  | .op1 _ => after ((← uses 1).push .op)
  | .op2 _ => after ((← uses 2).push .op)
  | .fn _ n => after ((← uses n).push .op)
  | .call n => after ((← uses (n + 1)).push .op)
  | .goto t => return [(t, l)]
  | .ifNil t | .ifNot t => let l ← uses 1; return [(j, l), (t, l)]
  | .ifNilKeep t | .ifNotKeep t =>
    -- A value below an entry is copied to the top first, and it is the copy that stays.
    let l' ← uses 1; return [(j, l'), (t, if (apart np l 1).isSome then l'.push .op else l)]
  | .ret => let _ ← uses 1; return []
  | .catch_ t | .cond t => let l ← uses 1; return [(j, l.push .handler), (t, l.push .op)]
  | .popHandler => after (leave np l (← topHandler l)).1
  | .unwind => after ((← uses 1).push .unwind)
  | .save _ => after (l.push .unwind)
  | .switch =>
    -- The table is the constant just before.
    let l ← uses 2
    let k := if byte code (i - 1) ≥ 192 then byte code (i - 1) - 192 else two code (i - 2)
    return (j, l) :: (info.table k).map fun (_, t) => (t, l)
  | .bad _ => none

/-- Where the values above all entries and arguments begin. -/
def base (l : Lay) : Nat := go l.size
where
  go : Nat → Nat
    | 0 => np
    | i + 1 => if (l.getD i .op).isEntry then max np (i + 1) else go i

/-- `l` when only the first `k` of the values below the last entry are still there, and the others
have been copied to the top. -/
def raised (l : Lay) (k : Nat) : Lay :=
  let b := base np l
  let low := l.extract 0 b
  let n := (ops l).size
  let (low, _) := low.foldl (init := ((#[] : Lay), 0)) fun (r, c) x => if x == .op then (r.push (if c < k then .op else .dead), c + 1) else (r.push x, c)
  low ++ Array.replicate (n - min k (low.filter (· == .op)).size) .op

def lowOps (l : Lay) : Array Nat := (ops l).filter (· < base np l)

/-- The layout for a place that is reached with `a` and with `b`: values that do not stand in the same
slot on both ways go to the top. -/
def join (a b : Lay) : Option Lay :=
  let x := lowOps np a; let y := lowOps np b
  let k := ((List.range (min x.size y.size)).takeWhile fun i => x.getD i 0 == y.getD i 0).length
  let c := raised np a k
  if raised np b k == c then some c else none

/-- Whether `l` can be made into `c`. -/
def fits (l c : Lay) : Bool := l == c || raised np l (lowOps np c).size == c

abbrev Map := Array (Option Lay)

/-- Follow the code from the places in the list.  `meet` has layouts that places got because two ways
met there.  When a new one is found, all that was found behind it may be wrong; the last part of the
result tells. -/
def flow : (fuel : Nat) → List Nat → (m meet : Map) → Bool → Map × Map × Bool
  | 0, _, m, meet, b => (m, meet, b)
  | _, [], m, meet, b => (m, meet, b)
  | f + 1, i :: todo, m, meet, b =>
    match m.getD i none with
    | none => flow f todo m meet b
    | some l => match next np code info l i with
      | none => flow f todo m meet b
      | some ns =>
        let (todo, m, meet, b) := ns.foldl (init := (todo, m, meet, b)) fun (todo, m, meet, b) (t, l) =>
          match (m.getD t none).or (meet.getD t none) with
          | none => (t :: todo, m.setIfInBounds t (some l), meet, b)
          | some l0 =>
            let new := (m.getD t none).isNone
            if fits np l l0 then (if new then t :: todo else todo, m.setIfInBounds t (some l0), meet, b)
            else match join np l0 l with
              | some c => (if new then t :: todo else todo, m.setIfInBounds t (some c), meet.setIfInBounds t (some c), true)
              | none => (todo, if new then m.setIfInBounds t (some l) else m, if new then meet.setIfInBounds t none else meet, true)
        flow f todo m meet b

/-- Follow the code until no two ways meet with layouts that are not known yet. -/
def layouts (l0 : Lay) : (fuel : Nat) → (meet : Map) → Map
  | 0, _ => #[]
  | f + 1, meet =>
    let start : Map := (Array.replicate code.size none).setIfInBounds 0 (some ((meet.getD 0 none).getD l0))
    let (m, meet, again) := flow np code info (2 * code.size + 8) [0] start meet false
    if again then layouts l0 f meet else m

/-- Each instruction that can be reached can run with its layout, and what it leads to can be made into
the layout of the next place. -/
def sound (m : Map) : Bool := (Array.range m.size).all fun i =>
  match m.getD i none with
  | none => true
  | some l => match next np code info l i with
    | none => false
    | some ns => ns.all fun (t, l') => match m.getD t none with | some c => fits np l' c | none => false

/-- What `sound` says: from a place with its layout the code goes on, and only to places whose layout
is known and can be reached.  So by induction no way through the code meets a stack it was not
translated for. -/
theorem sound_step {m : Map} (s : sound np code info m = true) {i l} (h : m.getD i none = some l) :
    ∃ ns, next np code info l i = some ns ∧ ∀ x ∈ ns, ∃ c, m.getD x.1 none = some c ∧ fits np x.2 c = true := by
  have lt : i < m.size := by
    rcases Nat.lt_or_ge i m.size with q | q
    · exact q
    · simp [Array.getD, Nat.not_lt.2 q] at h
  have a := Array.all_eq_true'.1 s i (by simp [lt])
  simp only [h] at a
  split at a
  · cases a
  · rename_i ns e
    refine ⟨ns, e, fun x hx => ?_⟩
    have b := List.all_eq_true.1 a x hx
    split at b
    · rename_i c hc; exact ⟨c, hc, b⟩
    · cases b

/-! ## Emitting -/

structure Gen where
  is : Array Instr := #[]
  /-- Instructions that jump to a place in the byte code. -/
  jumps : Array (Nat × Nat) := #[]
  /-- Jumps that have to move values first: which jump, how, and to where. -/
  stubs : Array (Nat × List Instr × Nat) := #[]
  /-- Names and values that come after the constants. -/
  extra : Array (String ⊕ Val) := #[]
  /-- Nothing jumps to an instruction after this one: they can be joined. -/
  block : Nat := 0

abbrev W := StateM Gen

variable (nk : Nat)

def emit (i : Instr) : W Unit := modify fun g => { g with is := g.is.push i }
def jump (t : Nat) (i : Instr) : W Unit := modify fun g =>
  { g with jumps := g.jumps.push (g.is.size, t), is := g.is.push i }
def extra (x : String ⊕ Val) : W Nat := modifyGet fun g => match g.extra.idxOf? x with
  | some i => (1 + nk + i, g)
  | none => (1 + nk + g.extra.size, { g with extra := g.extra.push x })
def named (n : String) : W Nat := extra nk (.inl n)

def fused (o : Op2) : Bool := match o with
  | .add | .sub | .mul | .lt | .le | .gt | .ge | .numEq | .eq => true | _ => false

/-- The instruction `k` before the end, if it can be joined with what follows. -/
def back (g : Gen) (k : Nat) : Instr := if g.block + k ≤ g.is.size then g.is.getD (g.is.size - k) .halt else .halt

def emitOp1 (o : Op1) : W Unit := do
  let g ← get
  match back g 1 with | .loc i => set { g with is := g.is.pop.push (.locOp1 i o) } | _ => emit (.op1 o)
def emitOp2 (o : Op2) : W Unit := do
  let g ← get
  if !fused o then emit (.op2 o) else
  match back g 2, back g 1 with
  | .loc i, .const k => set { g with is := g.is.pop.pop.push (.locConst2 i k o) }
  | .loc i, .loc j => set { g with is := g.is.pop.pop.push (.locLoc2 i j o) }
  | _, _ => emit (.op2 o)

/-- Undo `n` entries, the first of them item `i`, and keep the values above; push the slots `more` too. -/
def emitLeave (l : Lay) (i n : Nat) (more : List Nat := []) : W Unit :=
  let low := (leave np l i).2
  let keep := (Array.range l.size).filter fun j => low ≤ j && l.getD j .dead == .op
  emit (.leave n (slot np l low) ((keep.map (slot np l ·)) ++ more.toArray))

def emitUnbind : Nat → Lay → W Unit
  | 0, _ => pure ()
  | n + 1, l => do
    match group l with
    | none => pure ()
    | some i =>
      if l.getD i .op == .unwind then
        -- The cleanup is called when its entry is gone.
        emitLeave np l i 1 [slot np l i]
        emit (.call 0); emit .pop
      else emitLeave np l i ((l.extract i l.size).filter Item.isEntry).size
      emitUnbind n (leave np l i).1

/-- How many values an instruction takes from the stack. -/
def Act.takes : Act → Nat
  | .drop n keep => if keep then n + 1 else n
  | .varset _ | .varbind _ | .op1 _ | .ifNil _ | .ifNot _ | .ifNilKeep _ | .ifNotKeep _ | .ret | .catch_ _ | .cond _ | .unwind | .set _ => 1
  | .op2 _ => 2
  | .fn _ n => n
  | .call n => n + 1
  | _ => 0

def one (l : Lay) (i : Nat) : W Unit := do
  let (a, _) := decode code i
  match apart np l a.takes with
  | none => act l a
  | some k => do
    -- Some of its values stand below an entry: it works on copies.
    let o := ops l; let n := a.takes
    match a with
    | .drop _ false => (List.range k).forM fun _ => emit .pop
    | _ =>
      (o.extract (o.size - n) o.size).forM fun j => emit (.loc (slot np l j))
      act (l ++ Array.replicate n .op) a
      if k > 0 then emit (.slide k)
where
  act (l : Lay) (a : Act) : W Unit := do
    let at_ (n : Nat) : Nat := let o := ops l; slot np l (o.getD (o.size - 1 - n) 0)
    match a with
    | .const k => emit (.const (1 + k))
    | .ref n => emit (.loc (at_ n))
    | .set n => emit (.storeLoc (at_ n))
    | .drop n keep => if keep then (if n > 0 then emit (.slide n) else pure ()) else (List.range n).forM fun _ => emit .pop
    | .dup => if (apart np l 1).isSome then emit (.loc (at_ 0)) else emit .dup
    | .varref k => emit (.gref (1 + k))
    | .varset k => do emit (.gset (1 + k)); emit .pop
    | .varbind k =>
      let v := at_ 0
      if info.auto_ k then do
        emit (.const (1 + k)); emit (.callK (← named nk "%note-auto") 1); emit (.dbind (v + 1) (← named nk "%let-autos"))
      emit (.dbind v (1 + k))
    | .unbind n => emitUnbind np n l
    | .op1 o => emitOp1 o
    | .op2 o => emitOp2 o
    | .fn f n => emit (.callK (← named nk f) n)
    | .call n => emit (.call n)
    | .goto t => jump t (.jmp 0)
    | .ifNil t => do
      let g ← get
      match back g 1 with
      | .loc i => set { g with is := g.is.pop }; jump t (.jlocNil i 0)
      | _ => jump t (.jnil 0)
    | .ifNot t => jump t (.jnn 0)
    | .ifNilKeep t => jump t (.jnilKeep 0)
    | .ifNotKeep t => jump t (.jnnKeep 0)
    | .ret => do emitUnbind np (l.filter Item.isEntry).size l; emit .ret
    | .catch_ t => jump t (.pushCatch 0)
    | .cond t => jump t (.pushCond 0)
    | .popHandler =>
      match topHandler l with
      | some h => if h + 2 = l.size && (h = 0 || l.getD (h - 1) .op != .dead) then emit .popHandler else emitLeave np l h 1
      | none => pure ()
    | .unwind => emit .pushUnwind
    | .save f => do emit (.callK (← named nk f) 0); emit .pushUnwind
    | .switch => do
      let k := if byte code (i - 1) ≥ 192 then byte code (i - 1) - 192 else two code (i - 2)
      -- The table goes first; the value has to be on top, also when it stands below an entry.
      emit .pop
      let l := (takeTop np l 1).getD l
      if (apart np l 1).isSome then emit (.loc (let o := ops l; slot np l (o.getD (o.size - 1) 0)))
      for (key, t) in info.table k do
        emit .dup; emit (.const (← extra nk (.inr key)))
        if info.test k == "eq" then emit (.op2 .eq) else emit (.callK (← named nk (info.test k)) 2)
        emit (.jnil ((← get).is.size + 3)); emit .pop; jump t (.jmp 0)
      emit .pop
    | .bad _ => emit .halt

def setTarget (t : Nat) : Instr → Instr
  | .jmp _ => .jmp t | .jnil _ => .jnil t | .jnn _ => .jnn t | .jnilKeep _ => .jnilKeep t | .jnnKeep _ => .jnnKeep t
  | .jlocNil i _ => .jlocNil i t | .pushCatch _ => .pushCatch t | .pushCond _ => .pushCond t | i => i

/-- Make the layout `l` into `c`. -/
def adapt (l c : Lay) : List Instr :=
  if l == c then [] else
    let k := (lowOps np c).size; let b := base np l
    let low := lowOps np l
    [.leave 0 (slot np l b) ((ops l).filter (fun j => b ≤ j || !(low.extract 0 k).contains j) |>.map (slot np l ·))]

/-- All instructions, in the order of the byte code; `binds` are arguments with dynamic binding. -/
def all (l0 : Lay) (m : Map) (binds : Array Val) : Gen :=
  let targets := (Array.range m.size).foldl (init := Array.replicate m.size false) fun r i =>
    match m.getD i none with
    | none => r
    | some l =>
      let (_, j) := decode code i
      -- Every place reached in another way than from the instruction before it.
      ((next np code info l i).getD []).foldl (fun r (t, _) => if t ≠ j then r.setIfInBounds t true else r) r
  let ((), g) := (do
    let mut n := 0
    for s in binds do
      emit (.dbind n (← extra nk (.inr s))); n := n + 1).run {}
  -- The first place can have another layout than the function starts with, when a loop goes back to it.
  let g := { g with is := g.is ++ (adapt np l0 ((m.getD 0 none).getD l0)).toArray }
  let (starts, g) := (Array.range m.size).foldl (init := (Array.replicate m.size 0, g)) fun (starts, g) i =>
    match m.getD i none with
    | none => (starts, g)
    | some l =>
      let g := if targets.getD i true then { g with block := g.is.size } else g
      let starts := starts.setIfInBounds i g.is.size
      let from_ := g.jumps.size
      let g := ((one np code info nk l i).run g).2
      let (_, j) := decode code i
      let ns := (next np code info l i).getD []
      -- Going on to the next instruction.
      let g := match ns.find? (·.1 == j) with
        | some (_, l') => match m.getD j none with
          | some c => let a := adapt np l' c
                      if a.isEmpty then g else { g with is := g.is ++ a.toArray, block := g.is.size + 1 }
          | none => g
        | none => g
      -- Jumps to a place with another layout go through a piece of code of their own.
      let g := (List.range (g.jumps.size - from_)).foldl (init := g) fun g n =>
        let (_, t) := g.jumps.getD (from_ + n) (0, 0)
        match ns.find? (·.1 == t), m.getD t none with
        | some (_, l'), some c =>
          let a := adapt np l' c
          if a.isEmpty then g else { g with stubs := g.stubs.push (from_ + n, a, t) }
        | _, _ => g
      (starts, g)
  let (g, own) := g.stubs.foldl (init := (g, (#[] : Array (Nat × Nat)))) fun (g, own) (n, a, t) =>
    let here := g.is.size
    ({ g with is := (g.is ++ a.toArray).push (.jmp (starts.getD t 0)) }, own.push (n, here))
  { g with is := (Array.range g.jumps.size).foldl (init := g.is) fun is n =>
      let (k, t) := g.jumps.getD n (0, 0)
      let t := match own.find? (·.1 == n) with | some (_, a) => a | none => starts.getD t 0
      is.setIfInBounds k (setTarget t (is.getD k .halt)) }

end BC

namespace BC
open Heap

def plist (h : Heap) (key : Val) : (fuel : Nat) → Val → Val
  | 0, _ => .nil
  | n + 1, v => match h.get v with
    | .cons k r => match h.get r with
      | .cons x r => if k == key then x else plist h key n r
      | _ => .nil
    | _ => .nil

def info (h : Heap) (consts : Array Val) : Info :=
  let auto_ := (h.lookup "%auto").getD .nil
  -- Code that makes variables local may bind them too.
  let makes := consts.any fun v => match h.get v with | .sym n .. => n == "make-variable-buffer-local" | _ => false
  let tbl (k : Nat) := match h.get (consts.getD k .nil) with | .hash t => t | _ => { test := 0 }
  { table := fun k => ((tbl k).keys.zip (tbl k).vals).toList.filterMap fun (a, b) => if a == .unbound then none else some (a, b.toNat)
    test := fun k => match (tbl k).test with | 0 => "eq" | 1 => "eql" | _ => "equal"
    auto_ := fun k => makes || match h.get (h.real (consts.getD k .nil)) with
      | .sym _ _ _ p _ => !(plist h auto_ 1000 p).isNil | _ => false }

/-- Arguments of a function: how many it needs, how many more it takes, whether a list for the rest;
and the variables that hold them, for a function with dynamic binding. -/
def params (h : Heap) (desc : Val) : Nat × Nat × Bool × Array Val :=
  if desc.isInt then
    let n := desc.toNat
    (n % 128, n / 256 - n % 128, n / 128 % 2 = 1, #[])
  else (h.walk desc).elems.foldl (init := ((0, 0, false, #[]), 0)) (fun ((req, opt, rest, vs), mode) a =>
    if a == S.optional then ((req, opt, rest, vs), 1) else if a == S.rest then ((req, opt, rest, vs), 2) else
    ((if mode = 0 then req + 1 else req, if mode = 1 then opt + 1 else opt, mode = 2 || rest, vs.push a), mode)) |>.1

/-- What `function` puts into the heap: the constants, the instructions, and the parameters. -/
structure Plan where
  ks : Tree
  is : Array Instr
  req : Nat
  opt : Nat
  rest : Bool

/-- Translate `#[DESC CODE CONSTS DEPTH DOC INTERACTIVE]`; `parts` has all of them.  This is a function
of its own, so that nothing refers to the heap any more when it is changed. -/
@[noinline] def plan (h : Heap) (parts : Array Val) : Except Err Plan :=
  let desc := parts.getD 0 .nil
  match h.get (parts.getD 1 .nil), (match h.get (parts.getD 2 .nil) with | .vec a => some a | _ => if (parts.getD 2 .nil).isNil then some #[] else none) with
  | .str s _, some consts =>
    let code := s.map (· % 256)
    let inf := info h consts
    let (req, opt, rest, binds) := params h desc
    let np := req + opt + (if rest then 1 else 0)
    let l0 : Lay := if binds.isEmpty then Array.replicate np .op else Array.replicate np .dead ++ Array.replicate np (.bind true)
    let m := layouts np code inf l0 60 (Array.replicate code.size none)
    if m.isEmpty || !sound np code inf m || !(match m.getD 0 none with | some c => fits np l0 c | none => false) then
      let i := ((List.range m.size).find? fun i => match m.getD i none with
        | none => false
        | some l => match next np code inf l i with | none => true | some ns => ns.any fun (t, l') => match m.getD t none with | some c => !fits np l' c | none => true).getD 0
      let what := s!"{repr (decode code i).1} with {(ops ((m.getD i none).getD #[])).size} values, layout {repr ((m.getD i none).getD #[])}"
      .error (.msg s!"Byte code that cannot be translated, at {i}: {what}") else
    let g := all np code inf consts.size l0 m binds
    let marks := Tree.vec (.sym "%bc" :: parts.toList.map .v)
    .ok { ks := .vec (marks :: consts.toList.map .v ++ g.extra.toList.map fun | .inl n => .sym n | .inr v => .v v), is := g.is, req, opt, rest }
  | _, _ => .error ⟨"invalid-function", [.v desc]⟩

/-- The function that Emacs compiled to `parts`. -/
def function (h : Heap) (parts : Array Val) : Out h :=
  match plan h parts with
  | .error e => e.raise
  | .ok p =>
    let ⟨(h1, v), l, s⟩ := h.build p.ks
    match e : h1.get v with
    | .vec ks => (Out.ofNew (h1.mk (.clos { is := p.is, ks, req := p.req, opt := p.opt, rest := p.rest } #[]) (by
        rintro c (hc | hc)
        · exact child_safe s e hc
        · simp at hc) rfl)).after l
    -- Not with `h`: were it still needed, `build` would copy it.
    | _ => ((Err.msg "Byte code").raise (h := h1)).after l

/-- A function whose first constants are the values it captured. -/
def closure (h : Heap) (f : Val) (vals : Array Val) : Out h :=
  match h.get f with
  | .clos c caps =>
    let ks := (Array.range vals.size).foldl (fun ks i => ks.setIfInBounds (i + 1) (vals.getD i .nil)) c.ks
    if s : h.AllSafe ks ∧ h.AllSafe caps then
      .ofNew (h.mk (.clos { c with ks } caps) (by rintro x (hx | hx); exacts [s.1 x hx, s.2 x hx]) rfl)
    else (Err.msg "make-closure").raise
  | _ => (Err.wrongType "byte-code-function-p" f).raise

end BC
