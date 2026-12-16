/-
# `tuned-context.el`: which definitions the top of the window is inside

The header line names the definitions that enclose the first line shown.  A
block is a line followed by lines indented further; it is still open at a
line indented `bound` when no line between them is indented as little as the
block's own.  Blank lines, comments, strings and lone brackets say nothing.

`above` is the text over the top line, **nearest line first**.

Proved:

* the walk returns exactly the lines whose blocks are still open
  (`mem_open_iff`): none is missed and none has already ended;
* they nest, each indented less than the one before it (`open_nests`);
* jumping from one hit to the next, as the Lisp does with a regexp search,
  is the walk line by line (`jumps_are_the_walk`);
* a header filed under the text's version and the top line is never stale
  (`cache_is_current`); filed under the top line alone it is
  (`top_alone_goes_stale`).
-/

namespace Tuned.Context

structure Line where
  /-- which line it is -/
  id : Nat := 0
  indent : Nat
  /-- blank, comment, string or a lone bracket -/
  skip : Bool
  /-- looks like the head of a definition -/
  isDef : Bool
deriving DecidableEq, Repr

/-- The line opens a block that is still open at `bound`. -/
def opens (bound : Nat) (l : Line) : Bool := !l.skip && l.indent < bound

/-- The walk, line by line, from the nearest line up. -/
def openAt : Nat → List Line → List Line
  | _, [] => []
  | b, l :: ls => if opens b l then l :: openAt l.indent ls else openAt b ls

/-- What the header shows, outermost first. -/
def chain (bound : Nat) (above : List Line) : List Line :=
  ((openAt bound above).filter (·.isDef)).reverse

/-- Every line between it and the top that says something is indented
further. -/
def StillOpen (bound : Nat) (above : List Line) (l : Line) : Prop :=
  ∃ pre post, above = pre ++ l :: post ∧ l.skip = false ∧ l.indent < bound ∧
    ∀ m ∈ pre, m.skip = false → l.indent < m.indent

/-- **Exactly the open blocks.** -/
theorem mem_open_iff (bound : Nat) (above : List Line) (l : Line) :
    l ∈ openAt bound above ↔ StillOpen bound above l := by
  induction above generalizing bound with
  | nil =>
    constructor
    · simp [openAt]
    · rintro ⟨pre, post, h, _⟩
      simp at h
  | cons x xs ih =>
    by_cases hx : opens bound x = true
    · have hx' : x.skip = false ∧ x.indent < bound := by simpa [opens] using hx
      simp only [openAt, hx, ite_true, List.mem_cons]
      constructor
      · rintro (rfl | h)
        · exact ⟨[], xs, rfl, hx'.1, hx'.2, by simp⟩
        · obtain ⟨pre, post, e, hs, hlt, hall⟩ := (ih x.indent).mp h
          refine ⟨x :: pre, post, by simp [e], hs, by omega, ?_⟩
          intro m hm hms
          rcases List.mem_cons.mp hm with rfl | hm
          · exact hlt
          · exact hall m hm hms
      · rintro ⟨pre, post, e, hs, hlt, hall⟩
        cases pre with
        | nil =>
          simp at e
          exact .inl e.1.symm
        | cons p pre =>
          simp at e
          obtain ⟨rfl, e⟩ := e
          refine .inr ((ih x.indent).mpr ⟨pre, post, e, hs, hall x (by simp) hx'.1, ?_⟩)
          exact fun m hm => hall m (List.mem_cons_of_mem _ hm)
    · simp only [openAt, hx, Bool.false_eq_true, ite_false]
      rw [ih bound]
      constructor
      · rintro ⟨pre, post, e, hs, hlt, hall⟩
        refine ⟨x :: pre, post, by simp [e], hs, hlt, ?_⟩
        intro m hm hms
        rcases List.mem_cons.mp hm with rfl | hm
        · have : ¬ m.indent < bound := by
            intro h
            exact hx (by simp [opens, hms, h])
          omega
        · exact hall m hm hms
      · rintro ⟨pre, post, e, hs, hlt, hall⟩
        cases pre with
        | nil =>
          simp at e
          obtain ⟨rfl, _⟩ := e
          exact absurd (by simp [opens, hs, hlt]) hx
        | cons p pre =>
          simp at e
          obtain ⟨rfl, e⟩ := e
          exact ⟨pre, post, e, hs, hlt, fun m hm => hall m (List.mem_cons_of_mem _ hm)⟩

theorem open_below (bound : Nat) (above : List Line) :
    ∀ l ∈ openAt bound above, l.indent < bound := by
  intro l hl
  obtain ⟨_, _, _, _, h, _⟩ := (mem_open_iff bound above l).mp hl
  exact h

/-- **The blocks nest**: going outwards the indentation only falls. -/
theorem open_nests (bound : Nat) (above : List Line) :
    (openAt bound above).Pairwise (fun near far => far.indent < near.indent) := by
  induction above generalizing bound with
  | nil => simp [openAt]
  | cons x xs ih =>
    simp only [openAt]
    split
    · exact List.pairwise_cons.mpr ⟨open_below _ _, ih _⟩
    · exact ih _

/-! ## The jumping search -/

/-- Search for the next line that opens at `b`, take it, go on after it.
`fuel` bounds the jumps. -/
def jumps : Nat → Nat → List Line → List Line
  | 0, _, _ => []
  | fuel + 1, b, ls =>
    match ls.dropWhile (fun l => !opens b l) with
    | [] => []
    | l :: rest => l :: jumps fuel l.indent rest

theorem jumps_skips (fuel b : Nat) (x : Line) (ls : List Line) (h : opens b x = false) :
    jumps fuel b (x :: ls) = jumps fuel b ls := by
  cases fuel with
  | zero => rfl
  | succ n => simp [jumps, h]

/-- **The regexp search loses nothing**: one jump for each level of
indentation is enough. -/
theorem jumps_are_the_walk (fuel b : Nat) (ls : List Line) (h : b ≤ fuel) :
    jumps fuel b ls = openAt b ls := by
  induction ls generalizing fuel b with
  | nil => cases fuel <;> simp [jumps, openAt]
  | cons x xs ih =>
    cases hx : opens b x with
    | false =>
      rw [jumps_skips _ _ _ _ hx, ih fuel b h]
      simp [openAt, hx]
    | true =>
      have hlt : x.indent < b := by
        have : x.skip = false ∧ x.indent < b := by simpa [opens] using hx
        exact this.2
      cases fuel with
      | zero => omega
      | succ n =>
        simp [jumps, openAt, hx, ih n x.indent (by omega)]

/-! ## The cache -/

structure Window where
  version : Nat
  top : Nat
  /-- the key and the header filed under it -/
  cache : Option ((Nat × Nat) × (Nat × Nat))

inductive Event where
  | edit
  | scroll (top : Nat)
  | redisplay

/-- A header is named by the version and top it was computed from. -/
def step (key : Window → Nat × Nat) (s : Window) : Event → Window
  | .edit => { s with version := s.version + 1 }
  | .scroll t => { s with top := t }
  | .redisplay =>
    if s.cache.map (·.1) = some (key s) then s
    else { s with cache := some (key s, (s.version, s.top)) }

def both (s : Window) : Nat × Nat := (s.version, s.top)

def Honest (s : Window) : Prop := ∀ k v, s.cache = some (k, v) → k = v

theorem honest_step (s : Window) (e : Event) (h : Honest s) : Honest (step both s e) := by
  cases e with
  | edit => exact h
  | scroll t => exact h
  | redisplay =>
    simp only [step]
    split
    · exact h
    · intro k v e
      simp only [Option.some.injEq, Prod.mk.injEq] at e
      rw [← e.1, ← e.2]
      rfl

/-- **After any history, a redisplay shows the header of the present text and
top line.** -/
theorem cache_is_current (es : List Event) :
    ((es ++ [Event.redisplay]).foldl (step both) ⟨0, 0, none⟩).cache.map (·.2) =
      some (both (es.foldl (step both) ⟨0, 0, none⟩)) := by
  have all : ∀ (es : List Event) (s : Window), Honest s → Honest (es.foldl (step both) s) := by
    intro es
    induction es with
    | nil => exact fun _ h => h
    | cons e es ih => exact fun s h => ih _ (honest_step s e h)
  have h := all es ⟨0, 0, none⟩ (by intro k v e; cases e)
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
  generalize es.foldl (step both) ⟨0, 0, none⟩ = s at h ⊢
  simp only [step]
  split
  · rename_i hk
    cases hc : s.cache with
    | none => rw [hc] at hk; cases hk
    | some p =>
      obtain ⟨k, v⟩ := p
      rw [hc] at hk
      have := h k v hc
      simp at hk
      simp [← this, hk]
  · rfl

theorem top_alone_goes_stale :
    ([Event.redisplay, .edit, .redisplay].foldl (step fun s => (0, s.top))
        ⟨0, 0, none⟩).cache.map (·.2) = some (0, 0) := by
  decide

end Tuned.Context
