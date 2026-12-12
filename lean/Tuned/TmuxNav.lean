/-
# `tuned-tmux--move` and `tuned-tmux-next`: a window first, then the tmux pane

```elisp
(if (and window (not (window-minibuffer-p window)))   ; or: more than one window
    (select-window window)
  (tuned-tmux--select-pane flag))                     ; in tmux only: save, ask
```

`window` says an Emacs window can take the move.  The result is what the
command does, in order.
-/

namespace Tuned.TmuxNav

inductive Action where
  | select
  | save
  | pane
  deriving DecidableEq

def move (window inTmux saveOn : Bool) : List Action :=
  if window then [.select]
  else if inTmux then (if saveOn then [.save, .pane] else [.pane])
  else []

/-- A window that way is always taken, and tmux is left alone. -/
theorem window_comes_first (inTmux saveOn : Bool) :
    move true inTmux saveOn = [.select] := rfl

/-- tmux is asked exactly when no window can take the move, inside tmux. -/
theorem pane_iff (window inTmux saveOn : Bool) :
    Action.pane ∈ move window inTmux saveOn ↔
      window = false ∧ inTmux = true := by
  cases window <;> cases inTmux <;> cases saveOn <;> simp [move]

/-- **The files are saved before the other pane gets the keys**: with saving
on, leaving is exactly a save and then the pane change. -/
theorem saved_before_leaving (window inTmux : Bool)
    (h : Action.pane ∈ move window inTmux true) :
    move window inTmux true = [.save, .pane] := by
  rw [pane_iff] at h
  obtain ⟨rfl, rfl⟩ := h
  rfl

end Tuned.TmuxNav
