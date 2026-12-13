/-
# A panel that fills the frame: `tuned-panel-maximize`

The editing area should show the file visited last, whatever happens to the
panel that filled the frame.  `old` is the rule the Lisp had.
-/

namespace Tuned.PanelFill

inductive Mode where
  /-- the side panels beside the editing window -/
  | open'
  /-- the side panels hidden by `tuned-panel-toggle` -/
  | hidden
  /-- a panel fills the frame; `shows` is a file switched to inside it, and
  `previous` the file the editing window had -/
  | filled (shows : Option Nat) (previous : Nat)
  /-- the window that filled the frame was deleted -/
  | lost (shows : Option Nat) (previous : Nat)
deriving DecidableEq, Repr

structure State where
  mode : Mode
  /-- The file of the editing window, outside `filled` and `lost`. -/
  file : Nat
deriving DecidableEq, Repr

def start : State := ⟨.open', 0⟩

inductive Event where
  | maximize
  /-- `switch-to-buffer` a file in the window that is not a side panel -/
  | visit (n : Nat)
  /-- split the filled frame and delete the window that filled it -/
  | closeFull
  | toggle
deriving DecidableEq, Repr

/-- `keep` says whether leaving keeps a file switched to inside, and finds its
way back after the window is deleted. -/
def step (keep : Bool) (s : State) : Event → State
  | .maximize =>
      match s.mode with
      | .open' => ⟨.filled none s.file, s.file⟩
      | _ => s
  | .visit n =>
      match s.mode with
      | .filled _ p => { s with mode := .filled (some n) p }
      | .lost _ p => { s with mode := .lost (some n) p }
      | _ => { s with file := n }
  | .closeFull =>
      match s.mode with
      | .filled sh p => { s with mode := .lost sh p }
      | _ => s
  | .toggle =>
      match s.mode with
      | .open' => { s with mode := .hidden }
      | .hidden => { s with mode := .open' }
      | .filled sh p => ⟨.open', if keep then sh.getD p else p⟩
      | .lost sh p =>
          if keep then ⟨.open', sh.getD p⟩
          -- As it was: only the hidden panels came back; the editing window
          -- kept the tool.
          else ⟨.open', s.file⟩

/-- The file the user asked for last. -/
def lastVisit : Nat → List Event → Nat
  | n, [] => n
  | _, .visit m :: rest => lastVisit m rest
  | n, _ :: rest => lastVisit n rest

/-- The file the editing area stands for. -/
def target (s : State) : Nat :=
  match s.mode with
  | .filled sh p => sh.getD p
  | .lost sh p => sh.getD p
  | _ => s.file

theorem target_step (s : State) (e : Event) :
    target (step true s e) =
      match e with
      | .visit n => n
      | _ => target s := by
  obtain ⟨mode, file⟩ := s
  cases e <;> cases mode <;> simp [step, target]

/-- **The editing area keeps the file visited last**, after any order of
maximizing, hiding, showing and deleting windows. -/
theorem keeps_the_last_file (events : List Event) :
    target (events.foldl (step true) start) = lastVisit 0 events := by
  have key : ∀ (es : List Event) (s : State),
      target (es.foldl (step true) s) = lastVisit (target s) es := by
    intro es
    induction es with
    | nil => intro s; rfl
    | cons e rest ih =>
        intro s
        rw [List.foldl_cons, ih, target_step]
        cases e <;> rfl
  exact key events start

/-- One toggle brings the side panels back from anywhere they are gone. -/
theorem one_toggle_brings_the_panels_back (s : State) (h : s.mode ≠ .open') :
    (step true s .toggle).mode = .open' := by
  obtain ⟨mode, file⟩ := s
  cases mode <;> simp [step] at h ⊢

/-- As it was: a file switched to inside the filled frame left the screen. -/
theorem old_drops_the_visited_file :
    ([.maximize, .visit 1, .toggle].foldl (step false) start).file = 0 := by
  decide

end Tuned.PanelFill
