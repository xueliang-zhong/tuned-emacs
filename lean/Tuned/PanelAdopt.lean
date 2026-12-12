/-
# `tuned-panel--fix-source-windows`: a tool buffer left in an editing window

After a window shows another buffer, the panel moves every tool buffer it
finds in an editing window into its panel:

```elisp
(switch-to-prev-buffer window)          ; or *scratch*
(tuned-panel-show buffer selected)      ; the panel now SHOWS it
```

It showed every one of them (`before`).  `adopt` is what it does now, checked
against the running code: a stray takes the panel's view only if point is on
it, or the panel shows nothing.
-/

namespace Tuned.PanelAdopt

/-- What an editing window shows: a file, or a tool buffer of one side. -/
inductive Buf where
  | file
  | tool (left : Bool) (id : Nat)
  deriving DecidableEq, Repr

structure Src where
  buf : Buf
  selected : Bool
  deriving DecidableEq, Repr

/-- What the left and right panels show, if open, and the editing windows. -/
structure Frame where
  left : Option Nat
  right : Option Nat
  sources : List Src
  deriving DecidableEq, Repr

def view (f : Frame) (left : Bool) : Option Nat :=
  if left then f.left else f.right

def setView (f : Frame) (left : Bool) (id : Nat) : Frame :=
  if left then { f with left := some id } else { f with right := some id }

/-- What the panels show after the window `w` is dealt with, when `take`
says whether a stray takes the view. -/
def step (take : Bool → Option Nat → Bool) (f : Frame) (w : Src) : Frame :=
  match w.buf with
  | .file => f
  | .tool l id => if take w.selected (view f l) then setView f l id else f

def cleared (w : Src) : Src :=
  match w.buf with
  | .file => w
  | .tool _ _ => { w with buf := .file }

def run (take : Bool → Option Nat → Bool) (f : Frame) : Frame :=
  let g := f.sources.foldl (step take) f
  { g with sources := f.sources.map cleared }

def before : Frame → Frame := run fun _ _ => true

def adopt : Frame → Frame := run fun selected shown => selected || shown.isNone

/-! ## The counterexample -/

/-- F6 just put tuned-dired (1) in the left panel, where point is; the editing
window still shows the built-in Dired (2) of `emacs -nw .`. -/
def afterF6 : Frame :=
  { left := some 1, right := none,
    sources := [ { buf := .tool true 2, selected := false } ] }

/-- **The listing F6 opened is replaced by the stray one.** -/
theorem before_loses_the_listing : (before afterF6).left = some 2 := by decide

theorem adopt_keeps_the_listing : (adopt afterF6).left = some 1 := by decide

/-! ## What holds for every frame -/

theorem view_setView_of_some {f : Frame} {l l' : Bool} {id x : Nat}
    (h : view f l = some x) (ne : l ≠ l') : view (setView f l' id) l = some x := by
  cases l <;> cases l' <;> simp_all [view, setView]

theorem step_keeps_view {f : Frame} {w : Src} {l : Bool} {x : Nat}
    (unselected : w.selected = false) (h : view f l = some x) :
    view (step (fun selected shown => selected || shown.isNone) f w) l =
      some x := by
  unfold step
  cases hb : w.buf with
  | file => exact h
  | tool l' id =>
    simp only [unselected, Bool.false_or]
    split
    · rename_i empty
      have ne : l ≠ l' := by
        intro e
        rw [← e, h] at empty
        cases empty
      exact view_setView_of_some h ne
    · exact h

/-- **With point outside the editing windows, adoption changes no panel that
is showing something**: whatever the windows hold, however many there are. -/
theorem panels_keep_what_you_see (f : Frame) (l : Bool) (x : Nat)
    (h : view f l = some x) (point_elsewhere : ∀ w ∈ f.sources, w.selected = false) :
    view (adopt f) l = some x := by
  have general : ∀ (ws : List Src) (g : Frame), view g l = some x →
      (∀ w ∈ ws, w.selected = false) →
      view (ws.foldl (step fun selected shown => selected || shown.isNone) g) l =
        some x := by
    intro ws
    induction ws with
    | nil => intro g hg _; exact hg
    | cons w ws ih =>
      intro g hg hs
      exact ih _ (step_keeps_view (hs w (List.mem_cons_self ..)) hg)
        fun v hv => hs v (List.mem_cons_of_mem _ hv)
  exact general f.sources f h point_elsewhere

/-- **No editing window is left holding a tool.** -/
theorem no_tool_stays (take : Bool → Option Nat → Bool) (f : Frame) :
    ∀ w ∈ (run take f).sources, w.buf = .file := by
  intro w hw
  simp only [run, List.mem_map] at hw
  obtain ⟨v, _, rfl⟩ := hw
  unfold cleared
  split <;> simp_all

/-! ## What is left of the editing windows

A window a stray is taken out of goes back to its previous buffer.  With
none, `switch-to-prev-buffer` puts in some buffer the window never showed
(`*scratch*` in the reported case): a placeholder nobody asked for.
`history` says the window has a previous buffer of its own.  The untouched
`*scratch*` a session starts with is not one: in `emacs -nw DIRECTORY` the
window showed it before the directory. -/

structure Editing where
  tool : Bool        -- shows a tool buffer, to be moved to its panel
  history : Bool     -- has a previous buffer to go back to
  deriving DecidableEq, Repr

inductive Left where
  | file             -- a buffer the user had there
  | placeholder      -- `*scratch*`, put there to fill the hole
  deriving DecidableEq, Repr

/-- A stray with nothing to go back to. -/
def Editing.hole (w : Editing) : Bool := w.tool && !w.history

/-- As the Lisp was: every window stayed. -/
def leftBefore (ws : List Editing) : List Left :=
  ws.map fun w => if w.hole then .placeholder else .file

/-- As the Lisp is (`tuned-panel--leave`): a hole is closed, unless it is all
there is. -/
def leftAfter (ws : List Editing) : List Left :=
  let kept := ws.filter fun w => !w.hole
  if kept.isEmpty then (if ws.isEmpty then [] else [.placeholder])
  else kept.map fun _ => .file

/-- `emacs -nw .`, then `l` on a file: the file went into a new window beside
the Dired one (`Tuned.OpenWindow.choose`, `beside`), then the Dired buffer is
taken into the panel from a window that never showed anything else. -/
def afterOpen : List Editing :=
  [ { tool := true, history := false }, { tool := false, history := true } ]

/-- **Three windows**: the panel, a `*scratch*` nobody asked for, the file. -/
theorem before_leaves_three_windows :
    1 + (leftBefore afterOpen).length = 3 := by decide

theorem after_leaves_two_windows :
    1 + (leftAfter afterOpen).length = 2 ∧ leftAfter afterOpen = [.file] := by
  decide

/-- **A placeholder is only ever the one editing window there is.** -/
theorem placeholder_only_alone (ws : List Editing)
    (h : Left.placeholder ∈ leftAfter ws) : leftAfter ws = [.placeholder] := by
  unfold leftAfter at h ⊢
  simp only at h ⊢
  split at h <;> rename_i kept
  · split at h <;> rename_i empty
    · cases h
    · simp [kept, empty]
  · rw [List.mem_map] at h
    obtain ⟨_, _, e⟩ := h
    cases e

/-- **The editing area never disappears.** -/
theorem an_editing_window_stays (ws : List Editing) (h : ws ≠ []) :
    leftAfter ws ≠ [] := by
  unfold leftAfter
  simp only
  split <;> rename_i kept
  · simp [h]
  · simp only [ne_eq, List.map_eq_nil_iff]
    intro e
    exact kept (by simp [e])

/-- **Every window that had something to show is still there.** -/
theorem nothing_you_had_is_closed (ws : List Editing)
    (h : ∃ w ∈ ws, w.hole = false) :
    (leftAfter ws).length = (ws.filter fun w => !w.hole).length := by
  obtain ⟨w, mem, keep⟩ := h
  unfold leftAfter
  have ne : (ws.filter fun w => !w.hole) ≠ [] := by
    intro e
    rw [List.filter_eq_nil_iff] at e
    exact e w mem (by simp [keep])
  simp only [List.isEmpty_iff, ne, ↓reduceIte, List.length_map]

end Tuned.PanelAdopt
