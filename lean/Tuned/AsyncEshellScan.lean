/-
# Async eshell: the scanner, from characters

This joins the two layers of `AsyncEshellGrammar`: how quotes, backslashes and
comments hide a character, and how brackets and keywords nest.  It is
`tuned-async-eshell--scan`, step for step.

It reports every place a command ends, with what ended it and how deep it is,
and every character of a comment.

* S1 hidden stays hidden: nothing is reported inside quotes, after a
  backslash, or in a comment, however long.
* S2 the reports are in order and inside the line, so cutting there loses
  nothing.
* S3 removing comments keeps every other character.
-/

namespace Tuned.AsyncEshellScan

inductive Q | top | single | double | back | escTop | escDouble | comment
  deriving DecidableEq, Repr

inductive Kind | seq | and | or | pipe | amp
  deriving DecidableEq, Repr

structure St where
  q : Q
  depth : Nat
  word : List Char     -- the word being read, newest first
  inWord : Bool
  cmd : Bool           -- the next word is a command's name
  skip : Bool          -- this character was eaten by the one before
  prev : Char
  deriving DecidableEq, Repr

def start : St :=
  { q := .top, depth := 0, word := [], inWord := false, cmd := true,
    skip := false, prev := ' ' }

structure Mark where
  pos : Nat
  kind : Kind
  depth : Nat
  deriving DecidableEq, Repr

def openers : List (List Char) :=
  ["if".toList, "for".toList, "while".toList, "until".toList, "case".toList]

def closers : List (List Char) := ["fi".toList, "done".toList, "esac".toList]

/-- After these the next word is a command again. -/
def leads : List (List Char) :=
  ["if".toList, "while".toList, "until".toList, "then".toList, "do".toList,
   "else".toList, "elif".toList]

/-- The word ends: a keyword where a command stands changes the depth. -/
def finish (s : St) : St :=
  if s.inWord then
    let w := s.word.reverse
    { s with
      depth := if s.cmd && openers.contains w then s.depth + 1
               else if s.cmd && closers.contains w then s.depth - 1
               else s.depth
      cmd := s.cmd && leads.contains w
      word := []
      inWord := false }
  else s

/-- A character that is part of a word but can be no keyword. -/
def opaque' (s : St) (q : Q) : St :=
  { s with q := q, word := ['?', '?'] , inWord := true }

/-- One character, `next` being the one after it: the new state, what ends
here, and whether this character belongs to a comment. -/
def step (s : St) (c : Char) (next : Option Char) :
    St × Option (Kind × Nat) × Bool :=
  if s.skip then ({ s with skip := false, prev := c }, none, false) else
  let done := fun (t : St) (m : Option (Kind × Nat)) (com : Bool) =>
    ({ t with prev := c }, m, com)
  match s.q with
  | .single => done (if c = '\'' then { s with q := .top } else s) none false
  | .double =>
      done (if c = '"' then { s with q := .top }
            else if c = '\\' then { s with q := .escDouble } else s) none false
  | .back => done (if c = '`' then { s with q := .top } else s) none false
  | .escTop => done { s with q := .top } none false
  | .escDouble => done { s with q := .double } none false
  | .comment =>
      if c = '\n' then
        done { s with q := .top, cmd := true }
          (some (.seq, s.depth)) false
      else done s none true
  | .top =>
      if c = '\'' then done (opaque' s .single) none false
      else if c = '"' then done (opaque' s .double) none false
      else if c = '`' then done (opaque' s .back) none false
      else if c = '\\' then done (opaque' s .escTop) none false
      else if c = '#' && !s.inWord then done { s with q := .comment } none true
      else if c = ' ' || c = '\t' then done (finish s) none false
      else
        let f := finish s
        if c = ';' || c = '\n' then
          done { f with cmd := true } (some (.seq, f.depth)) false
        else if c = '&' && next = some '&' then
          done { f with cmd := true, skip := true } (some (.and, f.depth))
            false
        else if c = '|' && next = some '|' then
          done { f with cmd := true, skip := true } (some (.or, f.depth))
            false
        else if c = '|' then
          done { f with cmd := true } (some (.pipe, f.depth)) false
        else if c = '&' && s.prev != '>' && next != some '>' then
          done { f with cmd := true } (some (.amp, f.depth)) false
        else if c = '(' || c = '{' then
          done { f with depth := f.depth + 1, cmd := true } none false
        else if c = ')' || c = '}' then
          done { f with depth := f.depth - 1 } none false
        else done { s with word := c :: s.word, inWord := true } none false

structure Out where
  marks : List Mark
  comments : List Nat
  deriving DecidableEq, Repr

def scan : St → Nat → List Char → Out
  | _, _, [] => ⟨[], []⟩
  | s, i, c :: cs =>
      let (t, m, com) := step s c cs.head?
      let rest := scan t (i + 1) cs
      { marks := (m.toList.map fun p => ⟨i, p.1, p.2⟩) ++ rest.marks
        comments := (if com then [i] else []) ++ rest.comments }

/-! ## S1: hidden stays hidden -/

theorem single_quoted_is_silent (s : St) (c : Char) (cs : List Char)
    (inside : s.q = .single) (go : s.skip = false) :
    (step s c cs.head?).2.1 = none ∧ (step s c cs.head?).2.2 = false := by
  simp [step, inside, go]

theorem escaped_is_silent (s : St) (c : Char) (next : Option Char)
    (esc : s.q = .escTop) (go : s.skip = false) :
    (step s c next).2.1 = none := by
  simp [step, esc, go]

/-- A whole comment reports nothing, whatever it says and however long. -/
theorem comment_is_silent (body : List Char) (no : '\n' ∉ body) :
    ∀ (s : St) (i : Nat), s.q = .comment → s.skip = false →
      (scan s i body).marks = [] := by
  induction body with
  | nil => intros; simp [scan]
  | cons c cs ih =>
      intro s i inside go
      have ne : c ≠ '\n' := fun h => no (by simp [h])
      have rest : '\n' ∉ cs := fun h => no (by simp [h])
      have st : step s c cs.head? = ({ s with prev := c }, none, true) := by
        simp [step, inside, go, ne]
      simp [scan, st, ih rest { s with prev := c } (i + 1) inside go]

/-- And a whole quotation. -/
theorem quotation_is_silent (body : List Char) (no : '\'' ∉ body) :
    ∀ (s : St) (i : Nat), s.q = .single → s.skip = false →
      (scan s i body).marks = [] := by
  induction body with
  | nil => intros; simp [scan]
  | cons c cs ih =>
      intro s i inside go
      have ne : c ≠ '\'' := fun h => no (by simp [h])
      have rest : '\'' ∉ cs := fun h => no (by simp [h])
      have st : step s c cs.head? = ({ s with prev := c }, none, false) := by
        simp [step, inside, go, ne]
      simp [scan, st, ih rest { s with prev := c } (i + 1) inside go]

/-! ## S2: in order, inside the line -/

theorem mark_is_here (o : Option (Kind × Nat)) (i : Nat) (m : Mark)
    (h : m ∈ o.toList.map fun p => (⟨i, p.1, p.2⟩ : Mark)) : m.pos = i := by
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp h
  rfl

theorem marks_in_range (line : List Char) :
    ∀ (s : St) (i : Nat), ∀ m ∈ (scan s i line).marks,
      i ≤ m.pos ∧ m.pos < i + line.length := by
  induction line with
  | nil => intro s i m h; simp [scan] at h
  | cons c cs ih =>
      intro s i m h
      simp only [scan] at h
      rcases List.mem_append.mp h with here | later
      · have := mark_is_here _ i m here
        simp; omega
      · have := ih _ (i + 1) m later
        simp; omega

theorem marks_increase (line : List Char) :
    ∀ (s : St) (i : Nat),
      ((scan s i line).marks.map (·.pos)).Pairwise (· < ·) := by
  induction line with
  | nil => intros; simp [scan]
  | cons c cs ih =>
      intro s i
      simp only [scan, List.map_append, List.pairwise_append]
      refine ⟨?_, ih _ _, ?_⟩
      · cases (step s c cs.head?).2.1 <;> simp
      · intro a am b bm
        obtain ⟨m, mm, rfl⟩ := List.mem_map.mp am
        obtain ⟨n, nm, rfl⟩ := List.mem_map.mp bm
        have h1 := mark_is_here _ i m mm
        have h2 := (marks_in_range cs _ (i + 1) n nm).1
        omega

/-! ## S3: comments only -/

/-- The line without the characters at `drop`, `i` being the first position. -/
def strip (drop : List Nat) : Nat → List Char → List Char
  | _, [] => []
  | i, c :: cs =>
      if drop.contains i then strip drop (i + 1) cs
      else c :: strip drop (i + 1) cs

theorem strip_keeps (drop : List Nat) (line : List Char) :
    ∀ i, (∀ j ∈ drop, i ≤ j → i + line.length ≤ j) →
      strip drop i line = line := by
  induction line with
  | nil => intros; rfl
  | cons c cs ih =>
      intro i clear
      have here : drop.contains i = false := by
        cases h : drop.contains i
        · rfl
        · have := clear i (by simpa using h) (Nat.le_refl _)
          simp at this
          omega
      rw [strip]
      simp only [here, Bool.false_eq_true, ite_false]
      rw [ih (i + 1)]
      intro j mem le
      have := clear j mem (by omega)
      simp at this; omega

/-- And of the rest, each is kept, in order: stripping is exactly dropping the
listed positions. -/
theorem strip_is_filter (drop : List Nat) (line : List Char) :
    ∀ i, strip drop i line =
      ((line.zipIdx i).filter fun p => !drop.contains p.2).map (·.1) := by
  induction line with
  | nil => intros; rfl
  | cons c cs ih =>
      intro i
      rw [strip, List.zipIdx_cons, List.filter_cons]
      cases h : drop.contains i <;> simp [ih (i + 1)]

end Tuned.AsyncEshellScan
