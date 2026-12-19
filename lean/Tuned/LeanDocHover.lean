/-
# A short note on the syntax under the cursor

The Lisp is `tuned-lean-doc--summary` and `tuned-lean-doc--hover-step` in
`../../lisp/tuned-lean-doc.el`.

When the cursor rests on a word of a Lean file that `K` has documentation
for, a small popup shows the first sentence of that documentation, and says
that `K` shows the rest.  It reads only a table already written: resting
the cursor never starts a program.

## Goals

* H1 The note is the first sentence of the first paragraph: it ends at the
  first `.` followed by a space, unless that is inside inline code.  A
  sentence is never cut inside a pair of backquotes, so the code in it can
  still be colored.
* H2 The note is short: at most `limit` characters and an ellipsis.  A
  note that is cut short says so with the ellipsis; one that is not is a
  whole sentence, or the whole paragraph, as written.
* H3 The popup shows only once the cursor has rested, in a window where it
  may (normal state, the selected window), and on the word the rest was for.
* H4 The popup is never left on screen for a word the cursor has left:
  while it is shown the cursor is inside the word it is about.  Leaving the
  word, the window or the buffer, or starting to type, takes it away.
* H5 A rest that was overtaken by a move shows nothing, even if its timer
  fires late.
* H6 Moving inside the word keeps the popup: it does not flicker.
-/

namespace Tuned.LeanDocHover

/-! ## H1, H2: the note -/

/-- The length of the first sentence of `cs`, its `.` included, or `none`
when no sentence ends in it.  `code` says that a backquote is open. -/
def firstEnd (code : Bool) : List Char → Option Nat
  | [] => none
  | c :: rest =>
      if c = '`' then (firstEnd (!code) rest).map (· + 1)
      else if !code && c = '.' && rest.head? = some ' ' then some 1
      else (firstEnd code rest).map (· + 1)

/-- The note of a paragraph `cs`. -/
def summary (limit : Nat) (cs : List Char) : List Char :=
  let n := (firstEnd false cs).getD cs.length
  if n ≤ limit then cs.take n else cs.take limit ++ ['…']

def ticks (cs : List Char) : Nat := cs.count '`'

theorem firstEnd_cons (code : Bool) (c : Char) (rest : List Char) :
    firstEnd code (c :: rest) =
      if c = '`' then (firstEnd (!code) rest).map (· + 1)
      else if (!code && c = '.' && rest.head? = some ' ') = true then some 1
      else (firstEnd code rest).map (· + 1) := rfl

theorem firstEnd_le (code : Bool) (cs : List Char) (n : Nat)
    (h : firstEnd code cs = some n) : 1 ≤ n ∧ n ≤ cs.length := by
  induction cs generalizing code n with
  | nil => simp [firstEnd] at h
  | cons c rest ih =>
      rw [firstEnd_cons] at h
      by_cases h1 : c = '`'
      · rw [if_pos h1] at h
        obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp h
        have := ih _ m hm; simp; omega
      · rw [if_neg h1] at h
        by_cases h2 : (!code && c = '.' && rest.head? = some ' ') = true
        · rw [if_pos h2] at h; cases h; simp
        · rw [if_neg h2] at h
          obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp h
          have := ih _ m hm; simp; omega

/-- The sentence found ends at a `.`. -/
theorem firstEnd_dot (code : Bool) (cs : List Char) (n : Nat)
    (h : firstEnd code cs = some n) : (cs.take n).getLast? = some '.' := by
  induction cs generalizing code n with
  | nil => simp [firstEnd] at h
  | cons c rest ih =>
      rw [firstEnd_cons] at h
      have tail : ∀ code' m, firstEnd code' rest = some m →
          (List.take (m + 1) (c :: rest)).getLast? = some '.' := by
        intro code' m hm
        have := ih _ m hm
        obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 :=
          ⟨m - 1, by have := (firstEnd_le _ _ _ hm).1; omega⟩
        rw [List.take_succ_cons, List.getLast?_cons, this]; rfl
      by_cases h1 : c = '`'
      · rw [if_pos h1] at h
        obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp h
        exact tail _ m hm
      · rw [if_neg h1] at h
        by_cases h2 : (!code && c = '.' && rest.head? = some ' ') = true
        · rw [if_pos h2] at h; cases h
          have hc : c = '.' := by
            simp only [Bool.and_eq_true, decide_eq_true_eq] at h2; exact h2.1.2
          simp [hc]
        · rw [if_neg h2] at h
          obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp h
          exact tail _ m hm

/-- The sentence found closes every backquote it opens: an even number of
them after `code`, an odd one if a backquote was open before. -/
theorem firstEnd_ticks (code : Bool) (cs : List Char) (n : Nat)
    (h : firstEnd code cs = some n) :
    (ticks (cs.take n) + (if code then 1 else 0)) % 2 = 0 := by
  induction cs generalizing code n with
  | nil => simp [firstEnd] at h
  | cons c rest ih =>
      rw [firstEnd_cons] at h
      by_cases h1 : c = '`'
      · rw [if_pos h1] at h
        obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp h
        have := ih _ m hm
        subst h1
        simp only [ticks, List.take_succ_cons, List.count_cons] at this ⊢
        cases code <;> simp at this ⊢ <;> omega
      · rw [if_neg h1] at h
        by_cases h2 : (!code && c = '.' && rest.head? = some ' ') = true
        · rw [if_pos h2] at h; cases h
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
          obtain ⟨⟨hcode, hc⟩, -⟩ := h2
          cases code
          · simp [ticks, hc]
          · simp at hcode
        · rw [if_neg h2] at h
          obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp h
          have := ih _ m hm
          simp only [ticks, List.take_succ_cons, List.count_cons] at this ⊢
          simp [h1]; omega

/-- **H1**: a sentence that fits is the note, whole, ending at its `.`,
with its backquotes in pairs. -/
theorem summary_sentence (limit : Nat) (cs : List Char) (n : Nat)
    (h : firstEnd false cs = some n) (hn : n ≤ limit) :
    summary limit cs = cs.take n ∧
      (summary limit cs).getLast? = some '.' ∧
      ticks (summary limit cs) % 2 = 0 := by
  have hs : summary limit cs = cs.take n := by simp [summary, h, hn]
  refine ⟨hs, ?_, ?_⟩
  · rw [hs]; exact firstEnd_dot _ _ _ h
  · rw [hs]; simpa using firstEnd_ticks _ _ _ h

/-- **H2**: a paragraph with no sentence end that fits is the note, whole. -/
theorem summary_whole (limit : Nat) (cs : List Char)
    (h : firstEnd false cs = none) (hn : cs.length ≤ limit) :
    summary limit cs = cs := by
  simp [summary, h, hn]

/-- **H2**: the note is short, and is the start of the paragraph, with an
ellipsis when it is cut. -/
theorem summary_short (limit : Nat) (cs : List Char) :
    (summary limit cs).length ≤ limit + 1 ∧
      ((∃ n, n ≤ limit ∧ summary limit cs = cs.take n) ∨
        summary limit cs = cs.take limit ++ ['…']) := by
  unfold summary
  dsimp only
  split
  · rename_i hn
    refine ⟨?_, .inl ⟨_, hn, rfl⟩⟩
    simp; omega
  · refine ⟨?_, .inr rfl⟩
    simp; omega

example : summary 80 "Splits `x. y` here. And more.".toList =
    "Splits `x. y` here.".toList := by decide
example : summary 5 "abcdefgh".toList = "abcde…".toList := by decide

/-! ## H3 – H6: the popup -/

/-- A span is `[a, b)`, the columns of a word in the buffer. -/
abbrev Span := Nat × Nat

def inside (p : Nat) (sp : Span) : Bool := sp.1 ≤ p && p < sp.2

structure State where
  pos : Nat
  /-- The number of the last move, which a rest's timer must match. -/
  gen : Nat
  /-- The cursor may show a popup here: normal state, the selected window. -/
  ok : Bool
  shown : Option Span
  deriving DecidableEq

def init : State := ⟨0, 0, false, none⟩

inductive Event
  /-- The cursor is at `pos` after a command; `ok` as in `State`. -/
  | move (pos : Nat) (ok : Bool)
  /-- The rest timer of move `g` fired; `span` is the documented word at
  the cursor then, if any. -/
  | rest (g : Nat) (span : Option Span)
  /-- The window or buffer changed, or the buffer was edited. -/
  | leave

def step (s : State) : Event → State
  | .move p ok =>
      match s.shown with
      | some sp =>
          if ok && inside p sp then { s with pos := p, ok := ok }
          else { pos := p, ok := ok, gen := s.gen + 1, shown := none }
      | none => { pos := p, ok := ok, gen := s.gen + 1, shown := none }
  | .rest g span =>
      if g = s.gen ∧ s.ok ∧ s.shown = none then
        match span with
        | some sp => if inside s.pos sp then { s with shown := some sp } else s
        | none => s
      else s
  | .leave => { s with gen := s.gen + 1, ok := false, shown := none }

def run (es : List Event) : State := es.foldl step init

/-- **H4**: while a popup is shown, the cursor is in its word, where a popup
may be. -/
def Ok (s : State) : Prop :=
  ∀ sp, s.shown = some sp → inside s.pos sp = true ∧ s.ok = true

theorem step_ok (s : State) (e : Event) (h : Ok s) : Ok (step s e) := by
  intro sp hsp
  cases e with
  | move p ok =>
      cases hs : s.shown with
      | none => simp [step, hs] at hsp
      | some sp' =>
          by_cases hin : (ok && inside p sp') = true
          · have e : step s (.move p ok) = { s with pos := p, ok := ok } := by
              simp only [step, hs]; rw [if_pos hin]
            rw [e] at hsp ⊢
            simp only at hsp ⊢
            rw [hs] at hsp; cases hsp
            simp only [Bool.and_eq_true] at hin
            exact ⟨hin.2, hin.1⟩
          · have e : step s (.move p ok) =
                { pos := p, ok := ok, gen := s.gen + 1, shown := none } := by
              simp only [step, hs]; rw [if_neg hin]
            rw [e] at hsp; cases hsp
  | rest g span =>
      by_cases hc : g = s.gen ∧ s.ok = true ∧ s.shown = none
      · cases span with
        | none =>
            have e : step s (.rest g none) = s := by
              simp only [step]; rw [if_pos hc]
            rw [e] at hsp ⊢; exact h sp hsp
        | some sp' =>
            by_cases hin : inside s.pos sp' = true
            · have e : step s (.rest g (some sp')) = { s with shown := some sp' } := by
                simp only [step]; rw [if_pos hc]; rw [if_pos hin]
              rw [e] at hsp ⊢
              simp only at hsp ⊢
              cases hsp
              exact ⟨hin, hc.2.1⟩
            · have e : step s (.rest g (some sp')) = s := by
                simp only [step]; rw [if_pos hc]; rw [if_neg hin]
              rw [e] at hsp ⊢; exact h sp hsp
      · have e : step s (.rest g span) = s := by
          simp only [step]; rw [if_neg hc]
        rw [e] at hsp ⊢; exact h sp hsp
  | leave => simp [step] at hsp

theorem run_ok (es : List Event) : Ok (run es) := by
  have : ∀ s, Ok s → Ok (es.foldl step s) := by
    induction es with
    | nil => exact fun _ h => h
    | cons e t ih => exact fun s h => ih _ (step_ok s e h)
  exact this init (by simp [Ok, init])

/-- **H4**: a move off the word takes the popup away. -/
theorem move_off_hides (s : State) (p : Nat) (ok : Bool) (sp : Span)
    (h : s.shown = some sp) (hp : inside p sp = false) :
    (step s (.move p ok)).shown = none := by
  simp [step, h, hp]

/-- **H4**: leaving the window or buffer, or typing, takes it away. -/
theorem leave_hides (s : State) : (step s .leave).shown = none := rfl

/-- **H5**: a rest that a move overtook shows nothing. -/
theorem stale_rest_does_nothing (s : State) (g : Nat) (span : Option Span)
    (h : g ≠ s.gen) : step s (.rest g span) = s := by
  simp [step, h]

/-- After a move the earlier rests are all stale. -/
theorem move_makes_rests_stale (s : State) (p : Nat) (ok : Bool) :
    (step s (.move p ok)).shown = s.shown ∨ (step s (.move p ok)).gen = s.gen + 1 := by
  simp only [step]
  split
  · split
    · rename_i h _; exact .inl (by simp [h])
    · exact .inr rfl
  · exact .inr rfl

/-- **H3**: a rest after the last move, on a documented word, shows it. -/
theorem rest_shows (s : State) (sp : Span) (hok : s.ok = true)
    (hn : s.shown = none) (hin : inside s.pos sp = true) :
    (step s (.rest s.gen (some sp))).shown = some sp := by
  simp [step, hok, hn, hin]

/-- **H3**: no popup where the cursor may not show one. -/
theorem rest_needs_ok (s : State) (g : Nat) (span : Option Span)
    (hok : s.ok = false) (hn : s.shown = none) :
    (step s (.rest g span)).shown = none := by
  simp [step, hok, hn]

/-- **H6**: a move inside the shown word keeps the popup. -/
theorem move_inside_keeps (s : State) (p : Nat) (sp : Span)
    (h : s.shown = some sp) (hp : inside p sp = true) :
    (step s (.move p true)).shown = some sp := by
  simp [step, h, hp]

end Tuned.LeanDocHover
