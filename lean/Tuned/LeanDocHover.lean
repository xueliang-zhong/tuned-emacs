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
* H3 A popup shows only from the rest timer of the current wait, at the place
  its word is then.
* H4 After any check, a popup still shown is where its word is.  A check
  follows every command and every redisplay, so it does not matter what
  moved the word: a scroll, a resize, a split, another buffer, a change
  of the text, a larger font, or the focus going elsewhere.
* H5 A rest that was overtaken shows nothing, even if its timer fires late.
* H6 While the word stays where it is, the popup stays: it does not flicker.
* H7 A popup taken away comes back at the word's new place after a rest.
* H8 Between two commands a popup is shown at most twice, so a popup that
  itself moves its word cannot make a loop.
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
      · rw [ite_eq_left h1] at h
        obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp h
        have := ih _ m hm; simp; omega
      · rw [ite_eq_right h1] at h
        by_cases h2 : (!code && c = '.' && rest.head? = some ' ') = true
        · rw [ite_eq_left h2] at h; cases h; simp
        · rw [ite_eq_right h2] at h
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
      · rw [ite_eq_left h1] at h
        obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp h
        exact tail _ m hm
      · rw [ite_eq_right h1] at h
        by_cases h2 : (!code && c = '.' && rest.head? = some ' ') = true
        · rw [ite_eq_left h2] at h; cases h
          have hc : c = '.' := by
            simp only [Bool.and_eq_true, decide_eq_true_eq] at h2; exact h2.1.2
          simp [hc]
        · rw [ite_eq_right h2] at h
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
      · rw [ite_eq_left h1] at h
        obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp h
        have := ih _ m hm
        subst h1
        simp only [ticks, List.take_succ_cons, List.count_cons] at this ⊢
        cases code <;> simp at this ⊢ <;> omega
      · rw [ite_eq_right h1] at h
        by_cases h2 : (!code && c = '.' && rest.head? = some ' ') = true
        · rw [ite_eq_left h2] at h; cases h
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
          obtain ⟨⟨hcode, hc⟩, -⟩ := h2
          cases code
          · simp [ticks, hc]
          · simp at hcode
        · rw [ite_eq_right h2] at h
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

/-! ## H3 – H8: the popup

A *place* is whatever says where the word of a popup is on the screen:
window, buffer, edits, window corner and the word's position in it.  The
model needs only to compare places; `none` stands for "nowhere a popup may
be": the word is off screen, the cursor left it, the window is not the
selected one, the focus is elsewhere. -/

structure State (α : Type) where
  /-- The number of the current wait, which a rest's timer must match. -/
  gen : Nat
  /-- Where the popup was shown, or `none`. -/
  shown : Option α
  /-- A rest timer is waited for. -/
  pending : Bool
  /-- A check has used up the one retry since the last command. -/
  spent : Bool
  deriving DecidableEq

def init {α : Type} : State α := ⟨0, none, false, true⟩

inductive Event (α : Type)
  /-- A command ran; `now` is where the shown word is after it. -/
  | command (now : Option α)
  /-- Something else may have moved the word: scroll, resize, edit, focus. -/
  | check (now : Option α)
  /-- The rest timer of wait `g` fired; `found` is where a documented word
  under the cursor is. -/
  | rest (g : Nat) (found : Option α)
  /-- The mode is turned off or the buffer killed. -/
  | leave

variable {α : Type} [DecidableEq α]

def step (s : State α) : Event α → State α
  | .command now =>
      if s.shown.isSome ∧ s.shown = now then s
      else ⟨s.gen + 1, none, true, false⟩
  | .check now =>
      if s.shown = none ∨ s.shown = now then s
      else ⟨s.gen + 1, none, !s.spent, true⟩
  | .rest g found =>
      if g = s.gen ∧ s.pending = true then { s with shown := found, pending := false }
      else s
  | .leave => ⟨s.gen + 1, none, false, true⟩

def run (es : List (Event α)) : State α := es.foldl step init

/-- **H4**: after a check, a popup is where its word is. -/
theorem check_coherent (s : State α) (now : Option α) (a : α)
    (h : (step s (.check now)).shown = some a) : now = some a := by
  simp only [step] at h
  split at h
  · rename_i hc
    rcases hc with hc | hc
    · rw [hc] at h; cases h
    · rw [← hc, h]
  · cases h

/-- **H4**: the same after a command. -/
theorem command_coherent (s : State α) (now : Option α) (a : α)
    (h : (step s (.command now)).shown = some a) : now = some a := by
  simp only [step] at h
  split at h
  · rename_i hc; rw [← hc.2, h]
  · cases h

/-- **H3**: only a current rest puts a popup up, and at the place found. -/
theorem shows_only_from_a_rest (s : State α) (e : Event α) (a : α)
    (hn : s.shown = none) (h : (step s e).shown = some a) :
    e = .rest s.gen (some a) ∧ s.pending = true := by
  cases e with
  | command now => simp [step, hn] at h
  | check now => simp [step, hn] at h
  | rest g found =>
    simp only [step] at h
    split at h
    · rename_i hc; simp only at h; exact ⟨by rw [hc.1, h], hc.2⟩
    · rw [hn] at h; cases h
  | leave => simp [step] at h

/-- A wait is only on while nothing is shown. -/
def Ok (s : State α) : Prop := s.pending = true → s.shown = none

theorem step_ok (s : State α) (e : Event α) (h : Ok s) : Ok (step s e) := by
  unfold Ok at h ⊢
  cases e with
  | command now =>
    simp only [step]; split
    · exact h
    · simp
  | check now =>
    simp only [step]; split
    · exact h
    · simp
  | rest g found =>
    simp only [step]; split
    · simp
    · exact h
  | leave => simp [step]

theorem run_ok (es : List (Event α)) : Ok (run es) := by
  have : ∀ s : State α, Ok s → Ok (es.foldl step s) := by
    induction es with
    | nil => exact fun _ h => h
    | cons e t ih => exact fun s h => ih _ (step_ok s e h)
  exact this init (by simp [Ok, init])

/-- **H5.** -/
theorem stale_rest_does_nothing (s : State α) (g : Nat) (found : Option α)
    (h : g ≠ s.gen) : step s (.rest g found) = s := by
  simp [step, h]

/-- **H6.** -/
theorem same_place_keeps (s : State α) (a : α) (h : s.shown = some a) :
    step s (.command (some a)) = s ∧ step s (.check (some a)) = s := by
  simp [step, h]

/-- **H7**: the first time a check takes the popup away, a rest is waited
for, and it shows at the new place. -/
theorem moved_popup_comes_back (s : State α) (a b : α) (now : Option α)
    (h : s.shown = some a) (hm : now ≠ some a) (hs : s.spent = false) :
    let t := step s (.check now)
    t.shown = none ∧ (step t (.rest t.gen (some b))).shown = some b := by
  have : ¬(s.shown = none ∨ s.shown = now) := by
    rw [h]; simp; exact fun e => hm e.symm
  simp [step, this, hs]

theorem leave_hides (s : State α) : (step s .leave).shown = none := rfl

/-- How many times the popup appears along `es`. -/
def appearances : State α → List (Event α) → Nat
  | _, [] => 0
  | s, e :: es =>
      (if s.shown = none ∧ (step s e).shown ≠ none then 1 else 0) +
        appearances (step s e) es

def budget (s : State α) : Nat :=
  (if s.pending then 1 else 0) + (if s.spent then 0 else 1)

def isCommand : Event α → Bool
  | .command _ => true
  | _ => false

theorem step_budget (s : State α) (e : Event α) (he : isCommand e = false) :
    (if s.shown = none ∧ (step s e).shown ≠ none then 1 else 0) +
      budget (step s e) ≤ budget s := by
  cases e with
  | command now => simp [isCommand] at he
  | check now =>
    simp only [step]
    split
    · simp
    · rename_i h
      have hn : s.shown ≠ none := fun e => h (.inl e)
      cases hs : s.spent <;> simp [budget, hs, hn]
  | rest g found =>
    simp only [step]
    split
    · rename_i h
      have one : (if s.shown = none ∧ found ≠ none then 1 else 0) ≤ 1 := by
        split <;> omega
      have hb : budget { s with shown := found, pending := false } + 1 = budget s := by
        simp [budget, h.2, Nat.add_comm]
      simp only at one ⊢
      omega
    · simp
  | leave => simp [step, budget]

/-- **H8**: without a command, at most as many appearances as the budget,
which is never more than two. -/
theorem appearances_bounded (es : List (Event α))
    (h : ∀ e ∈ es, isCommand e = false) :
    ∀ s : State α, appearances s es ≤ budget s ∧ budget s ≤ 2 := by
  intro s
  refine ⟨?_, by unfold budget; split <;> split <;> omega⟩
  induction es generalizing s with
  | nil => exact Nat.zero_le _
  | cons e t ih =>
    have h1 := step_budget s e (h e (by simp))
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) (step s e)
    simp only [appearances]
    omega

/-! ## A note put away with ESC

ESC takes the note away, and the cursor is still on its word.  The next rest
would bring the note back at once, so the word is remembered as put away: the
note stays away while the cursor is on that word, and the next other word
(or none) forgets it. -/

/-- Whether the note may show for the word under the cursor, and the word
put away after it. -/
def mute (muted word : Option α) : Bool × Option α :=
  match word with
  | none => (false, none)
  | some w => if muted = some w then (false, muted) else (true, none)

/-- A word put away is not shown again while the cursor stays on it. -/
theorem mute_hides (w : α) :
    (mute (some w) (some w)).1 = false := by
  simp [mute]

/-- Any other word shows, and the word put away is forgotten. -/
theorem mute_forgets (m w : α) (h : m ≠ w) :
    mute (some m) (some w) = (true, none) := by
  simp [mute, h]

/-- With nothing under the cursor nothing shows and nothing stays put away,
so coming back to the word shows its note again. -/
theorem mute_nowhere (m : Option α) :
    mute m none = (false, none) := rfl

/-- A note is shown only for a word that is there. -/
theorem mute_shows_only_a_word (m : Option α)
    (word : Option α) (h : (mute m word).1 = true) : word ≠ none := by
  cases word with
  | none => simp [mute] at h
  | some w => simp

/-! ## Where the note shows

In the echo area, or in a child frame at its word.  The echo area is the
default; the frame needs a graphic display and the package that draws it. -/

inductive Style | echo | popup
  deriving DecidableEq

def usesPopup (style : Style) (graphic posframe : Bool) : Bool :=
  style == .popup && graphic && posframe

/-- The echo area never opens a frame, whatever the display can do. -/
theorem echo_never_a_popup (graphic posframe : Bool) :
    usesPopup .echo graphic posframe = false := by
  simp [usesPopup]

/-- A frame only where it was asked for and can be drawn. -/
theorem popup_needs_all (style : Style) (graphic posframe : Bool)
    (h : usesPopup style graphic posframe = true) :
    style = .popup ∧ graphic = true ∧ posframe = true := by
  simp only [usesPopup, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

end Tuned.LeanDocHover
