/-
# The Git status buffer inserts a file diff only when it is wanted

`tuned-git-status` used to insert every file's diff and hide the folded ones
under an overlay.  It now inserts a diff when the file is unfolded, when point
has to come back into it after a refresh, or when it was in the buffer before
the refresh (`tuned-git-status--wanted-p`, `tuned-git-status--load-diff`).

The property: after any sequence of toggles and refreshes, what is visible is
what inserting everything would show.

The second half is `tuned-git-status--nearest-section`, which counted the
lines from the start of the buffer once per section and now counts each
stretch once.
-/

namespace Tuned.GitStatusLazy

structure File where
  expanded : Bool
  loaded : Bool
deriving DecidableEq, Repr

inductive Event where
  /-- TAB on file `i`. -/
  | toggle (i : Nat)
  /-- S-TAB. -/
  | toggleAll
  /-- A refresh; `needed` are the files point has to come back into. -/
  | refresh (needed : List Nat)
deriving Repr

def setExpanded (f : File) (e : Bool) : File := ⟨e, f.loaded || e⟩

def toggleAt : Nat → List File → List File
  | _, [] => []
  | 0, f :: rest => setExpanded f (!f.expanded) :: rest
  | i + 1, f :: rest => f :: toggleAt i rest

/-- S-TAB unfolds everything when anything is folded. -/
def anyFolded (files : List File) : Bool := files.any fun f => !f.expanded

def redraw (needed : List Nat) : Nat → List File → List File
  | _, [] => []
  | i, f :: rest =>
      ⟨f.expanded, f.loaded || f.expanded || needed.contains i⟩ ::
        redraw needed (i + 1) rest

def step (files : List File) : Event → List File
  | .toggle i => toggleAt i files
  | .toggleAll =>
      let e := anyFolded files
      files.map fun f => setExpanded f e
  | .refresh needed => redraw needed 0 files

/-- An unfolded file has its diff in the buffer. -/
def Ready (files : List File) : Prop :=
  ∀ f ∈ files, f.expanded = true → f.loaded = true

def shown (f : File) (diff : List String) : List String :=
  if f.expanded then (if f.loaded then diff else []) else []

def shownEager (f : File) (diff : List String) : List String :=
  if f.expanded then diff else []

theorem ready_setExpanded (f : File) (e : Bool) :
    (setExpanded f e).expanded = true → (setExpanded f e).loaded = true := by
  simp [setExpanded]
  intro h
  simp [h]

theorem ready_toggleAt (i : Nat) (files : List File) (h : Ready files) :
    Ready (toggleAt i files) := by
  induction files generalizing i with
  | nil => cases i <;> simpa [toggleAt] using h
  | cons f rest ih =>
      have hrest : Ready rest := fun g hg => h g (by simp [hg])
      cases i with
      | zero =>
          intro g hg
          simp [toggleAt] at hg
          rcases hg with rfl | hg
          · exact ready_setExpanded _ _
          · exact hrest g hg
      | succ i =>
          intro g hg
          simp [toggleAt] at hg
          rcases hg with rfl | hg
          · exact h g (by simp)
          · exact ih i hrest g hg

theorem ready_redraw (needed : List Nat) (i : Nat) (files : List File) :
    Ready (redraw needed i files) := by
  induction files generalizing i with
  | nil => intro g hg; simp [redraw] at hg
  | cons f rest ih =>
      intro g hg
      simp [redraw] at hg
      rcases hg with rfl | hg
      · intro e
        simp at e
        simp [e]
      · exact ih (i + 1) g hg

theorem ready_step (files : List File) (event : Event) (h : Ready files) :
    Ready (step files event) := by
  cases event with
  | toggle i => exact ready_toggleAt i files h
  | toggleAll =>
      intro g hg
      simp [step] at hg
      obtain ⟨f, _, rfl⟩ := hg
      exact ready_setExpanded _ _
  | refresh needed => exact ready_redraw needed 0 files

def start (n : Nat) : List File := List.replicate n ⟨false, false⟩

theorem ready_run (files : List File) (h : Ready files) (events : List Event) :
    Ready (events.foldl step files) := by
  induction events generalizing files with
  | nil => simpa using h
  | cons e rest ih => exact ih _ (ready_step files e h)

theorem ready_start (n : Nat) : Ready (start n) := by
  intro f hf he
  have := (List.mem_replicate.mp hf).2
  subst this
  simp at he

/-- **What is visible is what inserting every diff would show.** -/
theorem shows_as_eager (n : Nat) (events : List Event) (f : File)
    (hf : f ∈ events.foldl step (start n)) (diff : List String) :
    shown f diff = shownEager f diff := by
  have ready := ready_run (start n) (ready_start n) events f hf
  unfold shown shownEager
  cases he : f.expanded with
  | false => rfl
  | true => simp [ready he]

/-- A file that is folded, not needed and never inserted stays out of the
buffer: the refresh costs nothing for it. -/
theorem refresh_skips_folded (needed : List Nat) (i : Nat) (files : List File)
    (quiet : ∀ f ∈ files, f.expanded = false ∧ f.loaded = false)
    (unneeded : ∀ j, i ≤ j → needed.contains j = false) :
    redraw needed i files = files := by
  induction files generalizing i with
  | nil => rfl
  | cons f rest ih =>
      have hf := quiet f (by simp)
      have hrest : ∀ g ∈ rest, g.expanded = false ∧ g.loaded = false :=
        fun g hg => quiet g (by simp [hg])
      rw [redraw, ih (i + 1) hrest fun j hj => unneeded j (by omega)]
      cases f
      simp_all

/-! ## Line numbers in one pass -/

/-- `line-number-at-pos`, with positions counted from 0. -/
def lineOf (text : List Char) (p : Nat) : Nat := 1 + (text.take p).count '\n'

/-- The walk: each stretch between two positions is counted once. -/
def walk (text : List Char) : Nat → Nat → List Nat → List Nat
  | _, _, [] => []
  | prev, line, p :: rest =>
      let here := line + ((text.take p).drop prev).count '\n'
      here :: walk text p here rest

def Ascending : Nat → List Nat → Prop
  | _, [] => True
  | prev, p :: rest => prev ≤ p ∧ Ascending p rest

theorem lineOf_split (text : List Char) (prev p : Nat) (h : prev ≤ p) :
    lineOf text prev + ((text.take p).drop prev).count '\n' = lineOf text p := by
  have split : text.take p = text.take prev ++ (text.take p).drop prev := by
    have both := List.take_append_drop prev (text.take p)
    rw [List.take_take, Nat.min_eq_left h] at both
    exact both.symm
  have counted := congrArg (List.count '\n') split
  rw [List.count_append] at counted
  unfold lineOf
  omega

/-- **The walk gives every position its line number.** -/
theorem walk_lineOf (text : List Char) (prev : Nat) (positions : List Nat)
    (h : Ascending prev positions) :
    walk text prev (lineOf text prev) positions = positions.map (lineOf text) := by
  induction positions generalizing prev with
  | nil => rfl
  | cons p rest ih =>
      simp [walk, lineOf_split text prev p h.1, ih p h.2]

end Tuned.GitStatusLazy
