/-
# The window that shows what Lean sees

The Lisp is `tuned-lean-lens--pick`, `tuned-lean-lens--after`,
`tuned-lean-lens--chain`, `tuned-lean-lens--shown`,
`tuned-lean-lens--pick-macro`, `tuned-lean-lens--fresh`,
`tuned-lean-lens--steps` and `tuned-lean-lens--step` in
`../../lisp/tuned-lean-lens.el`, behind `F8`.

Lean reads a snapshot of the buffer and writes a table: the goals before
and after every tactic, and every macro expansion.  The window looks the
cursor up in that table.  Lean itself is trusted; what is modelled is the
choice of what to show, and when the table still speaks about the text.

## Goals

* P1 What is shown is a tactic of the table.
* P2 A tactic that starts on the cursor's line wins over any other.
* P3 On a blank line inside a proof, the tactic shown ended before the
  cursor and after the line where the declaration starts.
* P4 Otherwise the tactic shown contains the cursor.
* P5 After an edit, only a tactic starting before the first change is shown,
  one taken from above a blank line is wholly unchanged, and none is taken
  from around a cursor in text Lean has not read.
* S1 The goals after a tactic are shown only if the first change is strictly
  after its end and Lean reported no error in it.
* S2 Whatever was edited, the buffer and the snapshot of the table agree up
  to the recorded first change.
* M1 An expansion chain is connected: each step expands the one before.
* M2 The window never starts with a step into Lean's internal notation, and
  shows at most one, at the end.
* M3 A plain operator, which expands only to internal notation, shows
  nothing.
* B1 The goals after are left out only for a block that leaves none.
* B2 A tactic said to have changed the goals did.
* C1 A background tint stays between the theme's background and the hue, so
  it follows a light theme as well as a dark one.
* D1 A declaration is said to be proved only if its text is unchanged, Lean
  reported no error in it, and it rests on no axiom but the standard ones,
  `sorryAx` among those it does not.
* E1 The end of a proof is announced only for a proved declaration, after a
  single step (not a `by`, which holds the steps) that leaves no goal and
  that no other tactic of it outlasts; so all such places end together.
* H1 The part marked in the source line shown on top lies within the line,
  and for a tactic written on that line it is exactly the tactic.
* A1 Lean reads a buffer on its own only on a visit with the option on and
  never twice; after a save it reads again only a buffer it was asked to
  read, while the window is open or the option is on.
* R1 The animation in the window is drawn exactly while a read goes on:
  after a start, and until the one run that is going ends; an edit changes
  nothing of it.
* T1 The statement of the declaration around the cursor is shown exactly when
  there is a declaration and neither a tactic nor an expansion is, and only
  from text Lean has read.
* S3 A suggestion of Lean, `simp only [...]` and its like, goes with the
  tactic it begins at and with no other.
* S4 The rewrite steps shown are exactly the rules of the table that lie
  inside the tactic, in their order.
* F1 TAB on a section folds it or unfolds it, and no other section changes;
  pressed twice it changes nothing.
* F2 S-TAB unfolds all if any is folded, else folds all; sections it does not
  list are left as they are.
* C2 The section drawn brighter is the one the cursor is in, and there is none
  where the cursor is in no section.
* N1 A name in a proof is looked up among the hypotheses of the goals at the
  cursor, and only if it is not there, among those of the statement: what
  the proof introduced hides what the statement said.
* F3 What is folded outlives the drawing again: a section of a kind is
  hidden or shown by its kind alone, whatever the text of this drawing.
* F4 Sections that mean different things are of different kinds, so that
  folding one never hides another.
* G1 A goal line is marked new exactly when the goals before lack it.
-/

namespace Tuned.LeanLens

/-! ## Places -/

structure Pos where
  line : Nat
  col : Nat
  deriving DecidableEq, Repr

def Pos.le (a b : Pos) : Bool :=
  a.line < b.line || (a.line == b.line && a.col ≤ b.col)

def Pos.lt (a b : Pos) : Bool := a.le b && a != b

structure Span where
  start : Pos
  stop : Pos
  deriving DecidableEq, Repr

def Span.has (s : Span) (c : Pos) : Bool := s.start.le c && c.lt s.stop

/-- Two spans touch: neither ends before the other begins. -/
def Span.meets (a b : Span) : Bool := a.start.le b.stop && b.start.le a.stop

/-! ## The first best element of a list -/

/-- The first element that no later one beats. -/
def best (beats : α → α → Bool) : List α → Option α
  | [] => none
  | x :: xs =>
    match best beats xs with
    | none => some x
    | some y => if beats y x then some y else some x

theorem best_mem (beats : α → α → Bool) :
    ∀ (xs : List α) (y : α), best beats xs = some y → y ∈ xs := by
  intro xs
  induction xs with
  | nil => intro y h; simp [best] at h
  | cons x xs ih =>
    intro y h
    simp only [best] at h
    split at h
    · simp_all
    · rename_i z hz
      split at h
      · injection h with h; subst h; exact List.mem_cons_of_mem _ (ih _ hz)
      · injection h with h; subst h; exact List.mem_cons_self

theorem best_none (beats : α → α → Bool) (xs : List α) :
    best beats xs = none ↔ xs = [] := by
  cases xs with
  | nil => simp [best]
  | cons x xs =>
    simp only [best]
    split
    · simp
    · split <;> simp

/-! ## What the snapshot still says -/

/-- Text up to `p` is unchanged since the snapshot; `dirty` is the first
change. -/
def clean (dirty : Option Pos) (p : Pos) : Bool :=
  match dirty with
  | none => true
  | some d => p.le d

/-- The first change is strictly after `p`.  Ending exactly at `p` is not
enough: text typed there extends the tactic.  (The Lisp counts a change that
begins with a new line as one column further on.) -/
def past (dirty : Option Pos) (p : Pos) : Bool :=
  match dirty with
  | none => true
  | some d => p.lt d

/-! ## Which tactic -/

/-- Where the chosen tactic stands: on the cursor's line, above a blank
line, or around the cursor. -/
inductive Where | here | above | around
  deriving DecidableEq, Repr

structure Cursor where
  pos : Pos
  /-- The line holds nothing but blanks. -/
  blank : Bool
  /-- The line where the enclosing declaration starts. -/
  floor : Nat

def onLine (c : Cursor) (ts : List Span) : List Span :=
  ts.filter (fun t => t.start.line == c.pos.line)

/-- On the line: the last tactic starting before the cursor, else the first
tactic of the line. -/
def pickHere (c : Cursor) (ts : List Span) : Option Span :=
  match best (fun y x => x.start.lt y.start)
      ((onLine c ts).filter (fun t => t.start.le c.pos)) with
  | some t => some t
  | none => best (fun y x => y.start.lt x.start) (onLine c ts)

def ended (c : Cursor) (ts : List Span) : List Span :=
  ts.filter (fun t => t.stop.le c.pos && c.floor ≤ t.stop.line)

/-- The tactic that ended last; of those ending together, the innermost. -/
def pickAbove (c : Cursor) (ts : List Span) : Option Span :=
  best (fun y x => x.stop.lt y.stop || (x.stop == y.stop && x.start.lt y.start))
    (ended c ts)

/-- The innermost tactic containing the cursor. -/
def pickAround (c : Cursor) (ts : List Span) : Option Span :=
  best (fun y x => x.start.lt y.start) (ts.filter (fun t => t.has c.pos))

def pick (c : Cursor) (ts : List Span) : Option (Where × Span) :=
  match pickHere c ts with
  | some t => some (.here, t)
  | none =>
    match (if c.blank then pickAbove c ts else none) with
    | some t => some (.above, t)
    | none => (pickAround c ts).map (fun t => (.around, t))

/-- The tactics whose place still means something: those that start before
the first change.  Line numbers after it have moved. -/
def known (dirty : Option Pos) (ts : List Span) : List Span :=
  ts.filter (fun t => clean dirty t.start)

/-- As `pick`, among `known` tactics; above a blank line only one that lies
wholly in unchanged text, and around the cursor only where Lean has read.  A
line Lean has not read counts as blank. -/
def pickNow (c : Cursor) (dirty : Option Pos) (ts : List Span) :
    Option (Where × Span) :=
  match pickHere c (known dirty ts) with
  | some t => some (.here, t)
  | none =>
    match (if c.blank then
        pickAbove c ((known dirty ts).filter (fun t => past dirty t.stop))
      else none) with
    | some t => some (.above, t)
    | none =>
      if clean dirty c.pos then
        (pickAround c (known dirty ts)).map (fun t => (.around, t))
      else none

theorem pickHere_mem (c : Cursor) (ts : List Span) (t : Span)
    (h : pickHere c ts = some t) : t ∈ ts ∧ t.start.line = c.pos.line := by
  have mem : t ∈ onLine c ts → t ∈ ts ∧ t.start.line = c.pos.line := by
    intro m
    simpa [onLine, List.mem_filter] using m
  unfold pickHere at h
  split at h
  · rename_i u hu
    injection h with h; subst h
    exact mem (List.mem_filter.mp (best_mem _ _ _ hu)).1
  · exact mem (best_mem _ _ _ h)

theorem pickHere_none (c : Cursor) (ts : List Span)
    (h : pickHere c ts = none) : onLine c ts = [] := by
  unfold pickHere at h
  split at h
  · cases h
  · exact (best_none _ _).mp h

theorem pickAbove_spec (c : Cursor) (ts : List Span) (t : Span)
    (h : pickAbove c ts = some t) :
    t ∈ ts ∧ t.stop.le c.pos = true ∧ c.floor ≤ t.stop.line := by
  have := best_mem _ _ _ h
  simpa [ended, List.mem_filter] using this

theorem pickAround_spec (c : Cursor) (ts : List Span) (t : Span)
    (h : pickAround c ts = some t) : t ∈ ts ∧ t.has c.pos = true :=
  List.mem_filter.mp (best_mem _ _ _ h)

/-- P1–P4 in one statement: what `pick` returns, by where it says it is. -/
theorem pick_sound (c : Cursor) (ts : List Span) (w : Where) (t : Span)
    (h : pick c ts = some (w, t)) :
    t ∈ ts ∧
      (w = .here → t.start.line = c.pos.line) ∧
      (w = .above → c.blank = true ∧ t.stop.le c.pos = true ∧
        c.floor ≤ t.stop.line) ∧
      (w = .around → t.has c.pos = true) := by
  unfold pick at h
  split at h
  · rename_i u hu
    injection h with h; injection h with h₁ h₂; subst h₁ h₂
    exact ⟨(pickHere_mem _ _ _ hu).1, fun _ => (pickHere_mem _ _ _ hu).2,
      by simp, by simp⟩
  · split at h
    · rename_i u hu
      injection h with h; injection h with h₁ h₂; subst h₁ h₂
      split at hu
      · rename_i hb
        have := pickAbove_spec _ _ _ hu
        exact ⟨this.1, by simp, fun _ => ⟨hb, this.2⟩, by simp⟩
      · cases hu
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨u, hu, e⟩ := h
      injection e with h₁ h₂; subst h₁ h₂
      have := pickAround_spec _ _ _ hu
      exact ⟨this.1, by simp, by simp, fun _ => this.2⟩

/-- P2: a tactic starting on the cursor's line is never passed over. -/
theorem line_wins (c : Cursor) (ts : List Span) (u : Span) (hu : u ∈ ts)
    (hl : u.start.line = c.pos.line) :
    ∃ t, pick c ts = some (.here, t) ∧ t.start.line = c.pos.line := by
  cases h : pickHere c ts with
  | none =>
    have e := pickHere_none c ts h
    have : u ∈ onLine c ts := by
      simp [onLine, List.mem_filter, hu, hl]
    rw [e] at this
    cases this
  | some t => exact ⟨t, by simp [pick, h], (pickHere_mem _ _ _ h).2⟩

/-- P5: whatever is picked starts before the first change, and one picked
from above a blank line is wholly unchanged, so its goals after are current. -/
theorem pickNow_current (c : Cursor) (dirty : Option Pos) (ts : List Span)
    (w : Where) (t : Span) (h : pickNow c dirty ts = some (w, t)) :
    t ∈ ts ∧ clean dirty t.start = true ∧
      (w = .above → past dirty t.stop = true) ∧
      (w = .around → clean dirty c.pos = true) := by
  have mem : t ∈ known dirty ts → t ∈ ts ∧ clean dirty t.start = true := by
    intro m; simpa [known, List.mem_filter] using m
  unfold pickNow at h
  split at h
  · rename_i u hu
    injection h with h; injection h with h₁ h₂; subst h₁ h₂
    have := mem (pickHere_mem _ _ _ hu).1
    exact ⟨this.1, this.2, by simp, by simp⟩
  · split at h
    · rename_i u hu
      injection h with h; injection h with h₁ h₂; subst h₁ h₂
      split at hu
      · have m := List.mem_filter.mp (pickAbove_spec _ _ _ hu).1
        exact ⟨(mem m.1).1, (mem m.1).2, fun _ => m.2, by simp⟩
      · cases hu
    · split at h
      · rename_i hc
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨u, hu, e⟩ := h
        injection e with h₁ h₂; subst h₁ h₂
        have := mem (pickAround_spec _ _ _ hu).1
        exact ⟨this.1, this.2, by simp, fun _ => hc⟩
      · cases h

/-! ## What of it may be shown -/

/-- `unread`: the tactic was changed or written after the snapshot, so
nothing about it is shown; `stale`: only the goals before it are. -/
inductive After | goals | stale | failed | unread
  deriving DecidableEq, Repr

def after (dirty : Option Pos) (errors : List Span) (t : Span) : After :=
  if !clean dirty t.start then .unread
  else if !past dirty t.stop then .stale
  else if errors.any (fun e => e.meets t) then .failed
  else .goals

/-- S1. -/
theorem goals_are_current (dirty : Option Pos) (errors : List Span) (t : Span)
    (h : after dirty errors t = .goals) :
    past dirty t.stop = true ∧ ∀ e ∈ errors, e.meets t = false := by
  unfold after at h
  split at h
  · cases h
  split at h
  · cases h
  · rename_i hc
    split at h
    · cases h
    · rename_i he
      refine ⟨by simpa using hc, fun e m => ?_⟩
      cases hm : e.meets t with
      | false => rfl
      | true => exact absurd (List.any_eq_true.mpr ⟨e, m, hm⟩) he

/-- Goals before a tactic are shown only if it is not `unread`. -/
theorem before_is_current (dirty : Option Pos) (errors : List Span) (t : Span)
    (h : after dirty errors t ≠ .unread) : clean dirty t.start = true := by
  unfold after at h
  split at h
  · exact absurd rfl h
  · rename_i hc; simpa using hc

/-! ## The snapshot and the buffer

Text is a list of characters.  An edit replaces `del` characters at `at_`
by `ins`.  Lean reads a snapshot; while it runs, the buffer goes on
changing, and the table that arrives speaks about that snapshot. -/

structure Edit where
  at_ : Nat
  del : Nat
  ins : List Char

def apply (e : Edit) (s : List Char) : List Char :=
  s.take e.at_ ++ e.ins ++ s.drop (e.at_ + e.del)

/-- The first change so far; `none` is no change. -/
def lower (d : Option Nat) (n : Nat) : Nat :=
  match d with
  | none => n
  | some m => min m n

/-- A text `s` and a snapshot `b` agree up to the first change `d`. -/
def Agree (b s : List Char) : Option Nat → Prop
  | none => s = b
  | some n => s.take n = b.take n ∧ n ≤ s.length ∧ n ≤ b.length

theorem take_apply (e : Edit) (s : List Char) (n : Nat)
    (hn : n ≤ e.at_) (hs : e.at_ ≤ s.length) :
    (apply e s).take n = s.take n := by
  unfold apply
  have h₁ : n ≤ (s.take e.at_).length := by
    simp [List.length_take]; omega
  rw [List.append_assoc, List.take_append_of_le_length h₁, List.take_take]
  congr 1
  omega

theorem le_length_apply (e : Edit) (s : List Char)
    (hs : e.at_ ≤ s.length) : e.at_ ≤ (apply e s).length := by
  unfold apply
  simp [List.length_take]; omega

theorem agree_edit (b s : List Char) (d : Option Nat) (e : Edit)
    (h : Agree b s d) (hs : e.at_ ≤ s.length) :
    Agree b (apply e s) (some (lower d e.at_)) := by
  have low : lower d e.at_ ≤ e.at_ := by
    cases d <;> simp [lower] <;> omega
  refine ⟨?_, Nat.le_trans low (le_length_apply e s hs), ?_⟩
  · rw [take_apply e s _ low hs]
    cases d with
    | none => simp only [Agree] at h; subst h; rfl
    | some n =>
      obtain ⟨ht, _, _⟩ := h
      have : lower (some n) e.at_ ≤ n := by simp [lower]; omega
      have := congrArg (List.take (lower (some n) e.at_)) ht
      simpa [List.take_take, Nat.min_eq_left ‹lower (some n) e.at_ ≤ n›]
        using this
  · cases d with
    | none => simp only [Agree] at h; subst h; simpa [lower] using hs
    | some n =>
      obtain ⟨_, _, hb⟩ := h
      simp [lower]; omega

/-- The text, the table shown and the run going on, each with the first
change made since its snapshot. -/
structure State where
  text : List Char
  /-- Snapshot and first change of the table shown. -/
  table : Option (List Char × Option Nat)
  /-- Number, snapshot and first change of the run going on. -/
  run : Option (Nat × List Char × Option Nat)
  next : Nat

inductive Event
  | edit (e : Edit)
  | start
  | done (gen : Nat) (ok : Bool)

def step (s : State) : Event → State
  | .edit e =>
    if e.at_ ≤ s.text.length then
      { s with
        text := apply e s.text
        table := s.table.map (fun (b, d) => (b, some (lower d e.at_)))
        run := s.run.map (fun (g, b, d) => (g, b, some (lower d e.at_))) }
    else s
  | .start => { s with run := some (s.next, s.text, none), next := s.next + 1 }
  | .done gen ok =>
    match s.run with
    | some (g, b, d) =>
      if g = gen then
        if ok then { s with table := some (b, d), run := none }
        else { s with run := none }
      else s
    | none => s

def init (text : List Char) : State := ⟨text, none, none, 0⟩

def Inv (s : State) : Prop :=
  (∀ b d, s.table = some (b, d) → Agree b s.text d) ∧
  (∀ g b d, s.run = some (g, b, d) → Agree b s.text d ∧ g < s.next)

theorem inv_init (text : List Char) : Inv (init text) := by
  simp [Inv, init]

theorem inv_step (s : State) (ev : Event) (h : Inv s) : Inv (step s ev) := by
  obtain ⟨ht, hr⟩ := h
  cases ev with
  | edit e =>
    simp only [step]
    split
    · rename_i hs
      refine ⟨fun b d m => ?_, fun g b d m => ?_⟩
      · simp only [Option.map_eq_some_iff] at m
        obtain ⟨⟨b', d'⟩, m, eq⟩ := m
        injection eq with h₁ h₂; subst h₁ h₂
        exact agree_edit _ _ _ _ (ht _ _ m) hs
      · simp only [Option.map_eq_some_iff] at m
        obtain ⟨⟨g', b', d'⟩, m, eq⟩ := m
        injection eq with h₁ h₂; injection h₂ with h₂ h₃; subst h₁ h₂ h₃
        have := hr _ _ _ m
        exact ⟨agree_edit _ _ _ _ this.1 hs, this.2⟩
    · exact ⟨ht, hr⟩
  | start =>
    refine ⟨ht, fun g b d m => ?_⟩
    simp only [step] at m
    injection m with m; injection m with h₁ m; injection m with h₂ h₃
    subst h₁ h₂ h₃
    exact ⟨rfl, Nat.lt_succ_self _⟩
  | done gen ok =>
    simp only [step]
    split
    · rename_i g b d hrun
      split
      · split
        · refine ⟨fun b' d' m => ?_, by simp⟩
          injection m with m; injection m with h₁ h₂; subst h₁ h₂
          exact (hr _ _ _ hrun).1
        · exact ⟨ht, by simp⟩
      · exact ⟨ht, hr⟩
    · exact ⟨ht, hr⟩

def run (s : State) (es : List Event) : State := es.foldl step s

theorem inv_run (es : List Event) : ∀ s, Inv s → Inv (run s es) := by
  induction es with
  | nil => intro s h; exact h
  | cons e es ih => intro s h; exact ih _ (inv_step s e h)

/-- S2: after any history, the buffer and the snapshot of the table shown
agree up to the first change recorded for it. -/
theorem table_agrees (text : List Char) (es : List Event) (b : List Char)
    (d : Option Nat) (h : (run (init text) es).table = some (b, d)) :
    Agree b (run (init text) es).text d :=
  (inv_run es _ (inv_init text)).1 b d h

/-! ## Macro expansion chains -/

/-- A letter or `_` followed by `%`: `binop%`, `binrel%`, `clear%`. -/
def internal : List Char → Bool
  | [] => false
  | [_] => false
  | c :: d :: r => ((c.isAlpha || c = '_') && d = '%') || internal (d :: r)

/-- The outputs reached from `cur` by the steps of `rows`, which are
`(input, output)` in the order Lean made them. -/
def chain (cur : List Char) : List (List Char × List Char) → List (List Char)
  | [] => []
  | (i, o) :: rows =>
    if i = cur then o :: chain o rows else chain cur rows

/-- Each element expands the one before. -/
def Connected (rows : List (List Char × List Char)) :
    List Char → List (List Char) → Prop
  | _, [] => True
  | cur, o :: os => (cur, o) ∈ rows ∧ Connected rows o os

theorem connected_mono (r : List Char × List Char)
    (rows : List (List Char × List Char)) :
    ∀ (os : List (List Char)) (cur : List Char),
      Connected rows cur os → Connected (r :: rows) cur os := by
  intro os
  induction os with
  | nil => simp [Connected]
  | cons o os ih =>
    intro cur h
    exact ⟨List.mem_cons_of_mem _ h.1, ih _ h.2⟩

/-- M1. -/
theorem chain_connected (rows : List (List Char × List Char)) :
    ∀ cur, Connected rows cur (chain cur rows) := by
  induction rows with
  | nil => simp [chain, Connected]
  | cons r rows ih =>
    obtain ⟨i, o⟩ := r
    intro cur
    simp only [chain]
    split
    · rename_i h; subst h
      exact ⟨List.mem_cons_self, connected_mono _ _ _ _ (ih o)⟩
    · exact connected_mono _ _ _ _ (ih cur)

/-- The steps up to the first internal one, and that one; nothing if the
first is already internal. -/
def upTo : List (List Char) → List (List Char)
  | [] => []
  | o :: os => if internal o then [o] else o :: upTo os

def shown : List (List Char) → List (List Char)
  | [] => []
  | o :: os => if internal o then [] else upTo (o :: os)

theorem upTo_prefix (os : List (List Char)) : upTo os <+: os := by
  induction os with
  | nil => simp [upTo]
  | cons o os ih =>
    simp only [upTo]
    split
    · simp
    · exact List.cons_prefix_cons.mpr ⟨rfl, ih⟩

theorem shown_prefix (os : List (List Char)) : shown os <+: os := by
  cases os with
  | nil => simp [shown]
  | cons o os =>
    simp only [shown]
    split
    · exact List.nil_prefix
    · exact upTo_prefix _

theorem upTo_internal_last (os : List (List Char)) :
    ∀ o ∈ (upTo os).dropLast, internal o = false := by
  induction os with
  | nil => simp [upTo]
  | cons p os ih =>
    intro o m
    simp only [upTo] at m
    split at m
    · simp at m
    · rename_i hp
      cases e : upTo os with
      | nil => rw [e] at m; simp at m
      | cons q qs =>
        rw [e, List.dropLast_cons_cons] at m
        rcases List.mem_cons.mp m with rfl | m
        · simpa using hp
        · exact ih o (e ▸ m)

/-- M2: only the last step shown may be internal, and never the first. -/
theorem shown_internal (os : List (List Char)) :
    (∀ o ∈ (shown os).dropLast, internal o = false) ∧
    (∀ o, (shown os).head? = some o → internal o = false) := by
  cases os with
  | nil => simp [shown]
  | cons p os =>
    simp only [shown]
    split
    · simp
    · rename_i hp
      refine ⟨upTo_internal_last _, fun o m => ?_⟩
      simp [upTo, hp] at m
      subst m; simpa using hp

/-- M3. -/
theorem operator_alone_hidden (o : List Char) (os : List (List Char))
    (h : internal o = true) : shown (o :: os) = [] := by
  simp [shown, h]

/-- The expansion under the cursor: the innermost that contains it.  One
elsewhere on the line says nothing about where the cursor is. -/
def pickMacro (c : Pos) (ms : List Span) : Option Span :=
  best (fun y x => x.start.lt y.start ||
      (x.start == y.start && y.stop.lt x.stop))
    (ms.filter (fun m => m.has c))

theorem pickMacro_sound (c : Pos) (ms : List Span) (m : Span)
    (h : pickMacro c ms = some m) : m ∈ ms ∧ m.has c = true :=
  List.mem_filter.mp (best_mem _ _ _ h)

/-! ## What a tactic did

A `by`, or an `induction`, holds other tactics.  That it leaves no goal says
only that the proof is finished; what each step did is at that step. -/

def block (t : Span) (ts : List Span) : Bool :=
  ts.any (fun s => t.start.lt s.start && s.stop.le t.stop)

inductive Result | hidden | same | changed
  deriving DecidableEq, Repr

def result (isBlock : Bool) (before after : List String) : Result :=
  if isBlock && after == ["no goals"] then .hidden
  else if after == before then .same
  else .changed

/-- B1: nothing is left out but the empty end of a block. -/
theorem hidden_iff (isBlock : Bool) (before after : List String) :
    result isBlock before after = .hidden ↔
      isBlock = true ∧ after = ["no goals"] := by
  unfold result
  split
  · rename_i h; simpa using h
  · rename_i h
    split <;> simpa using h

/-- B2: what is said to have changed did. -/
theorem changed_differs (isBlock : Bool) (before after : List String)
    (h : result isBlock before after = .changed) : after ≠ before := by
  unfold result at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i hne; simpa using hne

/-! ## Which goal lines are new -/

def fresh (before after : List String) : List Bool :=
  after.map (fun l => !before.contains l)

theorem fresh_length (before after : List String) :
    (fresh before after).length = after.length := by
  simp [fresh]

/-- G1. -/
theorem fresh_iff (before after : List String) (i : Nat)
    (h : i < after.length) :
    (fresh before after)[i]'(by simpa [fresh_length] using h) = true ↔
      after[i] ∉ before := by
  simp [fresh]

/-! ## The backgrounds of the two sections -/

/-- One channel of `tint` laid over `bg` at `p` percent. -/
def mix (bg tint p : Nat) : Nat := (bg * (100 - p) + tint * p) / 100

/-- C1. -/
theorem mix_between (bg tint p : Nat) (h : p ≤ 100) :
    min bg tint ≤ mix bg tint p ∧ mix bg tint p ≤ max bg tint := by
  have split (k : Nat) : k * (100 - p) + k * p = k * 100 := by
    rw [← Nat.mul_add, Nat.sub_add_cancel h]
  unfold mix
  constructor
  · rw [Nat.le_div_iff_mul_le (by decide), ← split (min bg tint)]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.min_le_left _ _))
      (Nat.mul_le_mul_right _ (Nat.min_le_right _ _))
  · apply Nat.div_le_of_le_mul
    rw [Nat.mul_comm 100, ← split (max bg tint)]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.le_max_left _ _))
      (Nat.mul_le_mul_right _ (Nat.le_max_right _ _))

/-! ## Whether a declaration is proved

`no goals` after a tactic speaks of that tactic.  Of the whole declaration
Lean says more: its errors, and the axioms it rests on, through every lemma
it uses. -/

def standardAxioms : List String := ["propext", "Classical.choice", "Quot.sound"]

inductive Verdict
  | unknown
  | failed
  | holed
  | assumes (others : List String)
  | proved
  deriving DecidableEq, Repr

def extra (axioms : List String) : List String :=
  axioms.filter (fun a => !standardAxioms.contains a)

def verdict (dirty : Option Pos) (errors : List Span) (decl : Span)
    (axioms : List String) : Verdict :=
  if !past dirty decl.stop then .unknown
  else if errors.any (fun e => e.meets decl) then .failed
  else if axioms.contains "sorryAx" then .holed
  else if extra axioms = [] then .proved
  else .assumes (extra axioms)

/-- D1. -/
theorem proved_sound (dirty : Option Pos) (errors : List Span) (decl : Span)
    (axioms : List String) (h : verdict dirty errors decl axioms = .proved) :
    past dirty decl.stop = true ∧ (∀ e ∈ errors, e.meets decl = false) ∧
      "sorryAx" ∉ axioms ∧ ∀ a ∈ axioms, a ∈ standardAxioms := by
  unfold verdict at h
  split at h
  · cases h
  rename_i hp
  split at h
  · cases h
  rename_i he
  split at h
  · cases h
  rename_i hs
  split at h
  rotate_left
  · cases h
  rename_i hx
  refine ⟨by simpa using hp, fun e m => ?_, by simpa using hs, fun a m => ?_⟩
  · cases hm : e.meets decl with
    | false => rfl
    | true => exact absurd (List.any_eq_true.mpr ⟨e, m, hm⟩) he
  · have := List.filter_eq_nil_iff.mp hx a m
    simpa using this

/-- A hole anywhere below is never passed over. -/
theorem sorry_never_proved (dirty : Option Pos) (errors : List Span)
    (decl : Span) (axioms : List String) (h : "sorryAx" ∈ axioms) :
    verdict dirty errors decl axioms ≠ .proved :=
  fun p => (proved_sound _ _ _ _ p).2.2.1 h

/-! ## Where the proof ends

`omega` closing a branch and `omega` closing the theorem both leave
`no goals`.  Only the second ends the proof. -/

def closes (v : Verdict) (decl t : Span) (ts : List Span)
    (after : List String) : Bool :=
  v == .proved && after == ["no goals"] && decl.has t.start && !block t ts &&
    ts.all (fun s => !(decl.has s.start && t.stop.lt s.stop))

/-- E1. -/
theorem closes_sound (v : Verdict) (decl t : Span) (ts : List Span)
    (after : List String) (h : closes v decl t ts after = true) :
    v = .proved ∧ after = ["no goals"] ∧ decl.has t.start = true ∧
      block t ts = false ∧ ∀ s ∈ ts, decl.has s.start = true → t.stop.lt s.stop = false := by
  simp only [closes, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨hv, ha⟩, ht⟩, hb⟩, hs⟩ := h
  refine ⟨hv, ha, ht, hb, fun s m hd => ?_⟩
  simpa [hd] using hs s m

theorem Pos.eq_of_not_lt (a b : Pos) (h₁ : a.lt b = false)
    (h₂ : b.lt a = false) : a = b := by
  obtain ⟨al, ac⟩ := a
  obtain ⟨bl, bc⟩ := b
  simp [Pos.lt, Pos.le] at h₁ h₂ ⊢
  omega

/-- There is one end: two tactics announced in a declaration stop at the
same place. -/
theorem one_end (v : Verdict) (decl t u : Span) (ts : List Span)
    (a b : List String) (ht : closes v decl t ts a = true)
    (hu : closes v decl u ts b = true) (mt : t ∈ ts) (mu : u ∈ ts) :
    t.stop = u.stop := by
  have x := closes_sound _ _ _ _ _ ht
  have y := closes_sound _ _ _ _ _ hu
  exact Pos.eq_of_not_lt _ _ (x.2.2.2.2 u mu y.2.2.1)
    (y.2.2.2.2 t mt x.2.2.1)

/-! ## The source line on top

The window repeats the line it speaks about, without its indentation, and
marks the tactic in it. -/

/-- From and to which column of a line of `len` characters, `indent` of them
cut off, the tactic `t` is marked.  One that goes on below is marked to the
end. -/
def mark (indent len : Nat) (t : Span) : Nat × Nat :=
  let stop := if t.stop.line = t.start.line then t.stop.col else len
  let lo := min (t.start.col - indent) (len - indent)
  (lo, max lo (min (stop - indent) (len - indent)))

/-- H1: the mark stays in the line shown. -/
theorem mark_within (indent len : Nat) (t : Span) :
    (mark indent len t).1 ≤ (mark indent len t).2 ∧
      (mark indent len t).2 ≤ len - indent := by
  simp only [mark]
  omega

/-- H1: on one line it covers the tactic and nothing else. -/
theorem mark_exact (indent len : Nat) (t : Span)
    (one : t.stop.line = t.start.line) (hi : indent ≤ t.start.col)
    (hs : t.start.col ≤ t.stop.col) (hl : t.stop.col ≤ len) :
    mark indent len t = (t.start.col - indent, t.stop.col - indent) := by
  simp only [mark, ite_eq_left one, Prod.mk.injEq]
  omega

/-! ## Reading on its own

Reading runs the file.  `auto` is the option, `state` says that the buffer
was read once already, whether by F8 or by a visit. -/

def startsOnVisit (auto state : Bool) : Bool := auto && !state

def rerunsOnSave (auto windowOpen state : Bool) : Bool :=
  state && (auto || windowOpen)

/-- A1: a visit reads only with the option on, and only once. -/
theorem visit_reads_once (auto state : Bool)
    (h : startsOnVisit auto state = true) :
    auto = true ∧ state = false := by
  simp only [startsOnVisit, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact h

theorem visit_then_no_more (auto : Bool) :
    startsOnVisit auto true = false := by
  simp [startsOnVisit]

/-- A1: a save reads again only a buffer that was read, and only while
someone looks or the option asks for it. -/
theorem save_rereads_only_what_was_read (auto windowOpen state : Bool)
    (h : rerunsOnSave auto windowOpen state = true) :
    state = true ∧ (auto = true ∨ windowOpen = true) := by
  simp only [rerunsOnSave, Bool.and_eq_true, Bool.or_eq_true] at h
  exact h

/-- With the option off and no window, a save runs nothing. -/
theorem save_quiet_when_off_and_closed (state : Bool) :
    rerunsOnSave false false state = false := by
  simp [rerunsOnSave]

/-! ## The animation of the window

While Lean reads, the window shows the loader in place of the plain words. -/

def reading (s : State) : Bool := s.run.isSome

/-- R1. -/
theorem start_reads (s : State) : reading (step s .start) = true := by
  simp [reading, step]

/-- R1: the run that ends stops it, and no other run does. -/
theorem done_stops (s : State) (g : Nat) (ok : Bool)
    (h : ∃ b d, s.run = some (g, b, d)) :
    reading (step s (.done g ok)) = false := by
  obtain ⟨b, d, hr⟩ := h
  cases ok <;> simp [reading, step, hr]

theorem stale_done_keeps_it (s : State) (g : Nat) (ok : Bool)
    (h : ∀ b d, s.run ≠ some (g, b, d)) :
    reading (step s (.done g ok)) = reading s := by
  simp only [step]
  split
  · rename_i g' b d hr
    have : g' ≠ g := fun e => h b d (by rw [hr, e])
    simp [this, reading, hr]
  · rfl

/-- R1: editing the text does not start or stop it. -/
theorem edit_keeps_reading (s : State) (e : Edit) :
    reading (step s (.edit e)) = reading s := by
  simp only [step]
  split <;> simp [reading, Option.isSome_map]

/-! ## The statement of a declaration

On a line with no tactic and no macro, in the hypotheses of a theorem, say,
the window shows what Lean takes the declaration to say: what it assumes and
what it claims. -/

def statementShown (hasTactic hasMacro hasDecl readable : Bool) : Bool :=
  !hasTactic && !hasMacro && hasDecl && readable

/-- T1. -/
theorem statement_only_when_nothing_else (hasTactic hasMacro hasDecl readable : Bool)
    (h : statementShown hasTactic hasMacro hasDecl readable = true) :
    hasTactic = false ∧ hasMacro = false ∧ hasDecl = true ∧ readable = true := by
  simp only [statementShown, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨ht, hm⟩, hd⟩, hr⟩ := h
  exact ⟨ht, hm, hd, hr⟩

theorem statement_when_nothing_else (hasDecl readable : Bool) :
    statementShown false false hasDecl readable = (hasDecl && readable) := by
  simp [statementShown]

/-! ## What Lean suggests for a tactic

With `tactic.simp.trace` every `simp` says which lemmas it used, as `simp?`
does, and `exact?` and its like say what they found.  The message stands on
the word of the tactic, not on all of it. -/

/-- The suggestion that begins where `t` does. -/
def suggestionFor (t : Span) (ss : List (Pos × List Char)) : Option (List Char) :=
  (ss.find? (fun s => s.1 == t.start)).map (·.2)

/-- S3: what is found was made for this place. -/
theorem suggestion_at_start (t : Span) (ss : List (Pos × List Char))
    (x : List Char) (h : suggestionFor t ss = some x) :
    (t.start, x) ∈ ss := by
  simp only [suggestionFor, Option.map_eq_some_iff] at h
  obtain ⟨⟨p, y⟩, hf, e⟩ := h
  have hp := List.find?_some hf
  have hmem := List.mem_of_find?_eq_some hf
  simp only [beq_iff_eq] at hp
  simp only at e hp
  subst e hp
  exact hmem

/-- S3: and nothing is found where no suggestion begins. -/
theorem no_suggestion_elsewhere (t : Span) (ss : List (Pos × List Char))
    (h : ∀ s ∈ ss, s.1 ≠ t.start) : suggestionFor t ss = none := by
  simp only [suggestionFor, Option.map_eq_none_iff]
  apply List.find?_eq_none.mpr
  intro s hs
  simpa using h s hs

/-! ## What a rewrite did

Lean's information tree has one step for every rule of a `rw` or `rewrite`,
with the goals after that rule.  The window shows those steps that lie
inside the tactic picked. -/

/-- The steps of `ss` that lie inside `t`, in their order. -/
def stepsFor (t : Span) (ss : List (Span × List Char)) : List (Span × List Char) :=
  ss.filter (fun s => t.start.le s.1.start && s.1.stop.le t.stop)

/-- S4: every step shown lies inside the tactic and is one of the table's. -/
theorem steps_for_sound (t : Span) (ss : List (Span × List Char))
    (s : Span × List Char) (h : s ∈ stepsFor t ss) :
    s ∈ ss ∧ t.start.le s.1.start = true ∧ s.1.stop.le t.stop = true := by
  simp only [stepsFor, List.mem_filter] at h
  have hc : (t.start.le s.1.start && s.1.stop.le t.stop) = true := by
    simpa using h.2
  have hb := Bool.and_eq_true_iff.mp hc
  exact ⟨h.1, hb.1, hb.2⟩

/-- S4: every step that lies inside the tactic is shown. -/
theorem steps_for_complete (t : Span) (ss : List (Span × List Char))
    (s : Span × List Char) (hmem : s ∈ ss)
    (hstart : t.start.le s.1.start = true) (hstop : s.1.stop.le t.stop = true) :
    s ∈ stepsFor t ss := by
  simp only [stepsFor, List.mem_filter]
  exact ⟨hmem, by simp [hstart, hstop]⟩

/-- S4: a tactic that contains no rewrite step shows none. -/
theorem steps_for_none (t : Span) (ss : List (Span × List Char))
    (h : ∀ s ∈ ss, t.start.le s.1.start = false ∨ s.1.stop.le t.stop = false) :
    stepsFor t ss = [] := by
  simp only [stepsFor, List.filter_eq_nil_iff]
  intro s hs
  cases h s hs with
  | inl h => simp [h]
  | inr h => simp [h]

/-! ## Folding the sections

The window is drawn again at every move of the cursor, so what is folded is
kept apart from the text, by the kind of the section, and put on again. -/

abbrev Kind := Nat

/-- The kinds folded. -/
abbrev Folds := List Kind

def folded (c : Folds) (k : Kind) : Bool := c.contains k

def toggleFold (c : Folds) (k : Kind) : Folds :=
  if c.contains k then c.filter (· != k) else k :: c

/-- F1. -/
theorem toggle_flips (c : Folds) (k : Kind) :
    folded (toggleFold c k) k = !folded c k := by
  by_cases h : k ∈ c <;> simp [folded, toggleFold, h]

/-- F1. -/
theorem toggle_other (c : Folds) (k j : Kind) (h : j ≠ k) :
    folded (toggleFold c k) j = folded c j := by
  by_cases hc : k ∈ c <;> simp [folded, toggleFold, hc, h]

/-- F1. -/
theorem toggle_twice (c : Folds) (k j : Kind) :
    folded (toggleFold (toggleFold c k) k) j = folded c j := by
  by_cases h : j = k
  · subst h; simp [toggle_flips]
  · rw [toggle_other _ _ _ h, toggle_other _ _ _ h]

/-- Any of the `present` kinds is folded: unfold them all, else fold them all. -/
def toggleAllFolds (c : Folds) (present : List Kind) : Folds :=
  if present.any c.contains then c.filter (fun k => !present.contains k)
  else present ++ c

/-- F2: with one folded, all come open. -/
theorem all_open (c : Folds) (present : List Kind) (h : present.any c.contains = true)
    (k : Kind) (hk : k ∈ present) : folded (toggleAllFolds c present) k = false := by
  simp [toggleAllFolds, h, folded, hk]

/-- F2: with none folded, all fold. -/
theorem all_shut (c : Folds) (present : List Kind) (h : present.any c.contains = false)
    (k : Kind) (hk : k ∈ present) : folded (toggleAllFolds c present) k = true := by
  simp [toggleAllFolds, h, folded, hk]

/-- F2: the sections it does not list stay as they are. -/
theorem all_other (c : Folds) (present : List Kind) (k : Kind) (hk : k ∉ present) :
    folded (toggleAllFolds c present) k = folded c k := by
  by_cases h : present.any c.contains = true <;> simp [toggleAllFolds, h, folded, hk]

/-! ## The section at the cursor

Sections are the runs of the window's text that belong to one kind, each from
`start` up to `stop`, as the folding finds them. -/

structure Sec where
  start : Nat
  stop : Nat
  kind : Kind

def sectionAt (ss : List Sec) (p : Nat) : Option Sec :=
  ss.find? (fun s => decide (s.start ≤ p ∧ p < s.stop))

/-- C2. -/
theorem sectionAt_contains (ss : List Sec) (p : Nat) (s : Sec)
    (h : sectionAt ss p = some s) : s ∈ ss ∧ s.start ≤ p ∧ p < s.stop := by
  have := List.find?_some h
  have hm := List.mem_of_find?_eq_some h
  simp only [decide_eq_true_eq] at this
  exact ⟨hm, this.1, this.2⟩

/-- C2: and none where the cursor is in no section. -/
theorem sectionAt_none (ss : List Sec) (p : Nat)
    (h : ∀ s ∈ ss, ¬(s.start ≤ p ∧ p < s.stop)) : sectionAt ss p = none := by
  unfold sectionAt
  apply List.find?_eq_none.mpr
  intro s hs
  simpa using h s hs

/-! ## What a name under the cursor is

A hypothesis is a list of names and a type: `w w' : Win` is one.  The note
of a name that is no syntax and no definition of the project says its type. -/

abbrev Hyp := List String × String

def hypFor (name : String) (hs : List Hyp) : Option String :=
  (hs.find? (fun h => h.1.contains name)).map (·.2)

/-- N1: what is found is the type of a hypothesis that has the name. -/
theorem hypFor_sound (name : String) (hs : List Hyp) (t : String)
    (h : hypFor name hs = some t) : ∃ e ∈ hs, name ∈ e.1 ∧ e.2 = t := by
  simp only [hypFor, Option.map_eq_some_iff] at h
  obtain ⟨e, hf, rfl⟩ := h
  have hp := List.find?_some hf
  exact ⟨e, List.mem_of_find?_eq_some hf, by simpa using hp, rfl⟩

/-- N1: and nothing, where no hypothesis has it. -/
theorem hypFor_none (name : String) (hs : List Hyp)
    (h : ∀ e ∈ hs, name ∉ e.1) : hypFor name hs = none := by
  simp only [hypFor, Option.map_eq_none_iff]
  apply List.find?_eq_none.mpr
  intro e he
  simpa using h e he

/-- The goals first, then the statement. -/
def localType (name : String) (goals statement : List Hyp) : Option String :=
  (hypFor name goals).or (hypFor name statement)

/-- N1: a name the goals have is the goals' own, whatever the statement says. -/
theorem goals_hide_the_statement (name : String) (goals statement : List Hyp)
    (t : String) (h : hypFor name goals = some t) :
    localType name goals statement = some t := by
  simp [localType, h]

/-- N1: the statement is asked only where the goals have no such name. -/
theorem statement_when_goals_lack (name : String) (goals statement : List Hyp)
    (h : hypFor name goals = none) :
    localType name goals statement = hypFor name statement := by
  simp [localType, h]

/-! ## What a fold means after the window is drawn again

The window is drawn again as the cursor goes to another tactic.  The folds
are kept by the kind of the section, so that whoever folded the goals before
has them folded at the next tactic too.  Which kind a section has is by what
it says. -/

/-- What a section says. -/
inductive Role
  /-- What is to be proved: the statement, and the `by` that begins its proof. -/
  | prove
  /-- The goals before a tactic. -/
  | before
  /-- The goals after a tactic. -/
  | after
  /-- Where to go on, above a blank line: the goals after the tactic above. -/
  | next
  /-- What `simp` used, or Lean suggests. -/
  | suggestion
  /-- What each rule of a `rw` did, and the goals after it. -/
  | rewrite
  /-- How a macro expands. -/
  | expansion
  deriving DecidableEq, Repr

def roleKind : Role → Kind
  | .prove => 0
  | .before => 1
  | .after => 2
  | .next => 3
  | .suggestion => 4
  | .rewrite => 5
  | .expansion => 6

/-- F4. -/
theorem roleKind_injective : Function.Injective roleKind := by
  intro a b h
  cases a <;> cases b <;> simp_all [roleKind]

/-- Whether a section that says `r` is hidden, given what is folded. -/
def hidden (c : Folds) (r : Role) : Bool := folded c (roleKind r)

/-- F3: the text of a drawing is not an argument: the same folds hide the same
roles, drawing after drawing. -/
theorem hidden_by_kind (c : Folds) (r : Role) :
    hidden c r = folded c (roleKind r) := rfl

/-- F4: folding what one says leaves what another says as it was. -/
theorem fold_isolated (c : Folds) (r r' : Role) (h : r' ≠ r) :
    hidden (toggleFold c (roleKind r)) r' = hidden c r' := by
  apply toggle_other
  exact fun e => h (roleKind_injective e)

/-- F3: and folding what one says hides exactly that, again and again. -/
theorem fold_hides_its_role (c : Folds) (r : Role) (h : hidden c r = false) :
    hidden (toggleFold c (roleKind r)) r = true := by
  have := toggle_flips c (roleKind r)
  simp only [hidden] at h ⊢
  rw [this, h]; rfl

end Tuned.LeanLens
