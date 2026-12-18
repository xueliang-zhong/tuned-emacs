/-
# Joining the hard-wrapped lines of a documentation page

The Lisp is `tuned-lean-doc--fill` in `../../lisp/tuned-lean-doc.el`.

Lean's documentation comments are wrapped at a fixed width, and the window
wraps them again.  Lines of one paragraph, or of one list item, are joined
before the page is drawn, and the window alone wraps them.

## Goals

* J1 No line is lost, doubled or moved.
* J2 Only a plain text line is ever joined, and only onto a paragraph or a
  list item: a list item, a heading, a blank line, a fence or a deeply
  indented line always starts a new line, and so does the line after one
  that ends in a colon.
* J3 The lines of a fenced code block each stay alone.
* J4 Nothing that could still be joined is left apart, so joining twice is
  joining once.
-/

namespace Tuned.LeanDocFill

/-- What a line is, seen on its own.  `text` is indented less than four
columns, `deep` four or more; `code` is what a line inside a fence becomes. -/
inductive Mark | blank | fence | item | heading | text | deep | code
  deriving DecidableEq, Repr

structure Line where
  mark : Mark
  body : String
  deriving DecidableEq

/-- A line of the page: the source lines it is made of. -/
structure Block where
  mark : Mark
  parts : List Line
  deriving DecidableEq

def opens (m : Mark) : Bool := m = .text || m = .item

/-- A line that ends in a colon introduces the next one. -/
def colon (l : Line) : Bool := l.body.toList.getLast? = some ':'

/-- The next text line may join `b`, whose newest part is its first. -/
def joinable (b : Block) : Bool := opens b.mark && !(b.parts.head?.any colon)

/-- The blocks are kept newest first, and so are the parts of a block. -/
structure State where
  fenced : Bool
  done : List Block

def step (s : State) (l : Line) : State :=
  if l.mark = .fence then ⟨!s.fenced, ⟨.fence, [l]⟩ :: s.done⟩
  else if s.fenced then ⟨true, ⟨.code, [l]⟩ :: s.done⟩
  else match s.done with
    | b :: rest =>
        if l.mark = .text ∧ joinable b = true then
          ⟨false, { b with parts := l :: b.parts } :: rest⟩
        else ⟨false, ⟨l.mark, [l]⟩ :: b :: rest⟩
    | [] => ⟨false, [⟨l.mark, [l]⟩]⟩

def scan (ls : List Line) : State := ls.foldl step ⟨false, []⟩

def join (ls : List Line) : List Block :=
  (scan ls).done.reverse.map fun b => { b with parts := b.parts.reverse }

def linesOf (done : List Block) : List Line :=
  done.reverse.flatMap fun b => b.parts.reverse

/-- **J1.** -/
theorem step_lines (s : State) (l : Line) :
    linesOf (step s l).done = linesOf s.done ++ [l] := by
  unfold step
  split
  · simp [linesOf]
  split
  · simp [linesOf]
  split
  · rename_i b rest h
    split <;> simp [linesOf, h]
  · rename_i h
    simp [linesOf, h]

theorem no_line_is_lost (ls : List Line) :
    (join ls).flatMap (·.parts) = ls := by
  have key : ∀ s, linesOf (ls.foldl step s).done = linesOf s.done ++ ls := by
    induction ls with
    | nil => simp
    | cons l t ih =>
        intro s
        rw [List.foldl_cons, ih, step_lines, List.append_assoc]
        rfl
  have h := key ⟨false, []⟩
  have same : ∀ d : List Block,
      ((d.map fun b => { b with parts := b.parts.reverse }).reverse).flatMap (·.parts)
        = linesOf d := by
    intro d
    rw [linesOf, ← List.map_reverse, List.flatMap_map]
  simp only [join, List.map_reverse]
  rw [same]
  simpa [scan, linesOf] using h

/-- A block made of one line has that line's mark, or is code; a longer one
is a paragraph or item whose later lines are all plain text. -/
def Fine (b : Block) : Prop :=
  ∃ later first, b.parts = later ++ [first] ∧
    (later ≠ [] → opens b.mark = true ∧ first.mark = b.mark) ∧
    ∀ l ∈ later, l.mark = .text

theorem fine_one (m : Mark) (l : Line) : Fine ⟨m, [l]⟩ :=
  ⟨[], l, rfl, by simp, by simp⟩

/-- A block that opens has the mark of its first line. -/
def Honest (b : Block) : Prop :=
  Fine b ∧ (opens b.mark = true → ∀ f, b.parts.getLast? = some f → f.mark = b.mark)

theorem honest_one (l : Line) : Honest ⟨l.mark, [l]⟩ :=
  ⟨fine_one _ _, by intro _ f hf; simp at hf; rw [← hf]⟩

theorem step_honest (s : State) (l : Line) (h : ∀ b ∈ s.done, Honest b) :
    ∀ b ∈ (step s l).done, Honest b := by
  unfold step
  split
  · intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨fine_one _ _, by simp [opens]⟩
    · exact h b hb
  split
  · intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨fine_one _ _, by simp [opens]⟩
    · exact h b hb
  split
  · rename_i top rest hd
    split
    · rename_i hj
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · obtain ⟨⟨later, first, hp, _, ht⟩, hon⟩ := h top (by simp [hd])
        have ho : opens top.mark = true := by
          have := hj.2; simp [joinable] at this; exact this.1
        have hfirst : first.mark = top.mark := hon ho first (by simp [hp])
        refine ⟨⟨l :: later, first, by simp [hp], fun _ => ⟨ho, hfirst⟩, ?_⟩, ?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hj.1
          · exact ht x hx
        · intro _ f hf
          have : f = first := by
            simp [hp, List.getLast?_cons] at hf
            exact hf.symm
          rw [this]; exact hfirst
      · exact h b (by simp [hd, hb])
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact honest_one l
      · exact h b (by rw [hd]; exact hb)
  · intro b hb
    simp only [List.mem_singleton] at hb
    subst hb
    exact honest_one l

theorem scan_honest (ls : List Line) : ∀ b ∈ (scan ls).done, Honest b := by
  have : ∀ s : State, (∀ b ∈ s.done, Honest b) →
      ∀ b ∈ (ls.foldl step s).done, Honest b := by
    induction ls with
    | nil => exact fun _ h => h
    | cons l t ih => exact fun s h => ih _ (step_honest s l h)
  exact this _ (by simp)

/-- **J2**: in every line of the page, each source line after the first is
plain text, and then the first is a paragraph or an item. -/
theorem only_text_is_joined (ls : List Line) :
    ∀ b ∈ join ls, ∀ first rest, b.parts = first :: rest →
      (∀ l ∈ rest, l.mark = .text) ∧ (rest ≠ [] → opens first.mark = true) := by
  intro b hb first rest hp
  simp only [join, List.mem_map, List.mem_reverse] at hb
  obtain ⟨c, hc, rfl⟩ := hb
  obtain ⟨⟨later, f, hcp, hopen, ht⟩, _⟩ := scan_honest ls c hc
  simp only [hcp, List.reverse_append, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.singleton_append, List.cons.injEq] at hp
  obtain ⟨rfl, rfl⟩ := hp
  refine ⟨fun l hl => ht l (by simpa using hl), fun hne => ?_⟩
  have h := hopen (by simpa using hne)
  rw [h.2]; exact h.1

/-- **J3**: inside a fence every line gets a line of its own. -/
theorem code_stays_alone (s : State) (l : Line) (hf : s.fenced = true)
    (h : l.mark ≠ .fence) :
    step s l = ⟨true, ⟨.code, [l]⟩ :: s.done⟩ := by
  simp [step, h, hf]

/-- No line that could be joined is left on its own after a line that opens.
The list is newest first. -/
def Apart : List Block → Prop
  | b :: a :: rest => ¬ (joinable a = true ∧ b.mark = .text) ∧ Apart (a :: rest)
  | _ => True

theorem apart_cons (b : Block) (done : List Block) (h : Apart done)
    (hb : ∀ a rest, done = a :: rest → ¬ (joinable a = true ∧ b.mark = .text)) :
    Apart (b :: done) := by
  cases done with
  | nil => trivial
  | cons a rest => exact ⟨hb a rest rfl, h⟩

theorem step_apart (s : State) (l : Line) (h : Apart s.done) :
    Apart (step s l).done := by
  unfold step
  split
  · exact apart_cons _ _ h (by simp)
  split
  · exact apart_cons _ _ h (by simp)
  split
  · rename_i top rest hd
    rw [hd] at h
    split
    · cases rest with
      | nil => trivial
      | cons a more => exact h
    · rename_i hj
      refine apart_cons _ _ h ?_
      intro a r e hbad
      simp only [List.cons.injEq] at e
      exact hj ⟨hbad.2, e.1 ▸ hbad.1⟩
  · trivial

/-- **J2**, the colon: a line that ends in one is not joined to. -/
theorem colon_keeps_the_break (s : State) (l : Line) (b : Block)
    (rest : List Block) (hf : s.fenced = false) (hl : l.mark ≠ .fence)
    (hd : s.done = b :: rest) (hc : b.parts.head?.any colon = true) :
    step s l = ⟨false, ⟨l.mark, [l]⟩ :: b :: rest⟩ := by
  simp [step, hl, hf, hd, joinable, hc]

/-- **J4.** -/
theorem nothing_joinable_is_left (ls : List Line) : Apart (scan ls).done := by
  have : ∀ s : State, Apart s.done → Apart (ls.foldl step s).done := by
    induction ls with
    | nil => exact fun _ h => h
    | cons l t ih => exact fun s h => ih _ (step_apart s l h)
  exact this _ trivial

end Tuned.LeanDocFill
