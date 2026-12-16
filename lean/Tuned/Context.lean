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

/-! ## A bar only when there is something to say

The bar takes a row from the window.  Showing it can push point off the
bottom, so the window scrolls, and the new top line may have nothing to show.
`has start` says whether the line `start` is inside anything; lines are
counted from 0 and the window has `height` rows. -/

structure Bar where
  start : Nat
  shown : Bool
deriving DecidableEq, Repr

/-- The rows left for text. -/
def rows (height : Nat) (shown : Bool) : Nat := if shown then height - 1 else height

/-- One redisplay pass: show or hide for the top line, then scroll forward if
that hid point. -/
def pass (has : Nat → Bool) (height point : Nat) (s : Bar) : Bar :=
  let r := rows height (has s.start)
  ⟨if point < s.start + r then s.start else point + 1 - r, has s.start⟩

/-- **It settles**: from any window with point at or below its top, the fourth
pass changes nothing.  Showing and hiding cannot chase each other. -/
theorem three_passes_settle (has : Nat → Bool) (height point : Nat) (s : Bar)
    (hh : 2 ≤ height) (hp : s.start ≤ point) :
    pass has height point (pass has height point (pass has height point
        (pass has height point s))) =
      pass has height point (pass has height point (pass has height point s)) := by
  have stay : ∀ t : Bar, point < t.start + rows height (has t.start) →
      pass has height point t = ⟨t.start, has t.start⟩ := by
    intro t h
    simp [pass, h]
  have fixed : ∀ t : Bar, point < t.start + rows height (has t.start) →
      pass has height point (pass has height point t) = pass has height point t := by
    intro t h
    rw [stay t h, stay ⟨t.start, has t.start⟩ h]
  have low : ∀ b, height - 1 ≤ rows height b ∧ rows height b ≤ height := by
    intro b
    cases b <;> simp [rows]
  -- whatever pass one did, point is at most one row below the text after two
  have near : ∀ t : Bar, point < t.start + height →
      point < (pass has height point t).start +
        rows height (has (pass has height point t).start) := by
    intro t h
    by_cases hv : point < t.start + rows height (has t.start)
    · rw [stay t hv]; exact hv
    · have h1 := low (has t.start)
      have e : (pass has height point t).start = point + 1 - rows height (has t.start) := by
        simp [pass, hv]
      rw [e]
      have h2 := low (has (point + 1 - rows height (has t.start)))
      omega
  have first : point < (pass has height point s).start + height := by
    have h1 := low (has s.start)
    by_cases hv : point < s.start + rows height (has s.start)
    · rw [stay s hv]; simp; omega
    · have e : (pass has height point s).start = point + 1 - rows height (has s.start) := by
        simp [pass, hv]
      omega
  exact fixed _ (near _ first)

/-- A settled window shows the bar exactly when its top line has something. -/
theorem settled_is_honest (has : Nat → Bool) (height point : Nat) (s : Bar)
    (h : pass has height point s = s) : s.shown = has s.start := by
  have := congrArg Bar.shown h
  simpa [pass] using this.symm

/-! ## Typing below the top line

The header of the line `top` of a text: walk up from it at its indentation.
`text` is in file order. -/

def look (text : List Line) (top : Nat) : List Line :=
  match text[top]? with
  | some l => chain l.indent (text.take top).reverse
  | none => []

/-- **Nothing below the top line matters**, so a header may be kept through
every edit there. -/
theorem below_the_top_is_irrelevant (a b : List Line) (top : Nat)
    (h : a.take (top + 1) = b.take (top + 1)) : look a top = look b top := by
  have above : a.take top = b.take top := by
    have := congrArg (List.take top) h
    simpa [List.take_take, Nat.min_eq_left (Nat.le_succ top)] using this
  have here : a[top]? = b[top]? := by
    have := congrArg (fun l : List Line => l[top]?) h
    simpa [List.getElem?_take] using this
  simp [look, above, here]

/-- A header kept with the version of the text it was computed for.  An edit
carries it forward only if it began past what the header reads, and only from
the version it was right for: a change made with the hooks held off leaves it
behind, and it is computed again. -/
structure Kept where
  /-- version of the buffer -/
  version : Nat
  /-- version of what the header reads -/
  reads : Nat
  /-- the version the kept header claims, and the read version it came from -/
  kept : Option (Nat × Nat)

inductive Change where
  /-- an edit past what is read, hooks run -/
  | below
  /-- any other edit, hooks run -/
  | within
  /-- an edit with the hooks held off: it may be anywhere -/
  | silent
  | look

def Kept.step (s : Kept) : Change → Kept
  | .below =>
    { s with version := s.version + 1,
             kept := s.kept.map fun k =>
               if k.1 = s.version then (s.version + 1, k.2) else k }
  | .within => { s with version := s.version + 1, reads := s.reads + 1 }
  | .silent => { s with version := s.version + 1, reads := s.reads + 1 }
  | .look =>
    if s.kept.map (·.1) = some s.version then s
    else { s with kept := some (s.version, s.reads) }

def Fresh (s : Kept) : Prop :=
  ∀ v r, s.kept = some (v, r) → v ≤ s.version ∧ (v = s.version → r = s.reads)

theorem fresh_step (s : Kept) (e : Change) (h : Fresh s) : Fresh (s.step e) := by
  intro v r hk
  cases e with
  | below =>
    simp only [Kept.step] at hk ⊢
    cases hs : s.kept with
    | none => simp [hs] at hk
    | some k =>
      obtain ⟨v0, r0⟩ := k
      have := h v0 r0 hs
      simp only [hs, Option.map_some, Option.some.injEq] at hk
      split at hk
      · rename_i e
        simp only [Prod.mk.injEq] at hk
        exact ⟨by omega, fun _ => hk.2 ▸ this.2 e⟩
      · rename_i e
        simp only [Prod.mk.injEq] at hk
        exact ⟨by omega, fun x => by omega⟩
  | within =>
    have := h v r hk
    simp only [Kept.step]
    exact ⟨by omega, fun x => by omega⟩
  | silent =>
    have := h v r hk
    simp only [Kept.step]
    exact ⟨by omega, fun x => by omega⟩
  | look =>
    simp only [Kept.step] at hk ⊢
    split at hk
    · rename_i c
      simpa [c] using h v r hk
    · rename_i c
      simp only [Option.some.injEq, Prod.mk.injEq] at hk
      simp only [c, ite_false]
      exact ⟨by omega, fun _ => hk.2.symm⟩

/-- **After any edits, a look gives the header of what is there now.** -/
theorem a_look_is_current (es : List Change) :
    ((es ++ [Change.look]).foldl Kept.step ⟨0, 0, none⟩).kept.map (·.2) =
      some (es.foldl Kept.step ⟨0, 0, none⟩).reads := by
  have all : ∀ (es : List Change) (s : Kept), Fresh s → Fresh (es.foldl Kept.step s) := by
    intro es
    induction es with
    | nil => exact fun _ h => h
    | cons e es ih => exact fun s h => ih _ (fresh_step s e h)
  have h := all es ⟨0, 0, none⟩ (by intro v r e; cases e)
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
  generalize es.foldl Kept.step ⟨0, 0, none⟩ = s at h ⊢
  simp only [Kept.step]
  split
  · rename_i c
    cases hk : s.kept with
    | none => simp [hk] at c
    | some k =>
      obtain ⟨v, r⟩ := k
      simp [hk] at c
      simp [(h v r hk).2 c]
  · rfl

end Tuned.Context
