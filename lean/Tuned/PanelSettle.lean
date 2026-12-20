/-
# `tuned-panel--fix`: no tool stays in a source window

`tuned-panel--disown` unmarks windows that are marked as a panel and are none,
then `tuned-panel--fix-source-windows` takes each tool out of the source
windows (`tuned-panel--leave`).

The theorems are over **every** list of windows: however the frame came to be,
by any keys in any order, a restored configuration, a split or a killed
buffer, it is one such list.  What Emacs chooses on its own,
`switch-to-prev-buffer`, is the parameter `pick`, which may be any buffer for
any window.

Not in the model: opening the tool in its panel afterwards, and the order in
which Emacs runs timers and redisplay.
-/

namespace Tuned.PanelSettle

inductive Buf where
  | tool
  | other
deriving DecidableEq, Repr

/-- A window: a side window or not, marked as a panel or not, the one filling
the frame or not, its buffer, and whether it has a buffer of its own to go
back to (that filter passes no tool). -/
structure Win where
  side : Bool
  marked : Bool
  filled : Bool
  buf : Buf
  back : Bool
deriving DecidableEq, Repr

def disown (w : Win) : Win :=
  if w.marked && !w.side && !w.filled then { w with marked := false } else w

def editing (w : Win) : Bool := !w.side && !w.marked

/-- A source window that shows a tool. -/
def stray (w : Win) : Bool := editing w && w.buf == .tool

/-- `tuned-panel--leave`: `none` closes the window. -/
def leave (others : Bool) (pick : Win → Buf) (w : Win) : Option Win :=
  if w.back then some { w with buf := .other }
  else if others then none
  else
    -- What `switch-to-prev-buffer` gave, and *scratch* if that is a tool too.
    some { w with buf := match pick w with | .tool => .other | b => b }

/-- As it was: whatever `switch-to-prev-buffer` gave stayed. -/
def oldLeave (others : Bool) (pick : Win → Buf) (w : Win) : Option Win :=
  if w.back then some { w with buf := .other }
  else if others then none
  else some { w with buf := pick w }

def sweep (pick : Win → Buf) (done : List Win) : List Win → List Win
  | [] => done
  | w :: rest =>
      if stray w then
        match leave (done.any editing || rest.any editing) pick w with
        | none => sweep pick done rest
        | some w' => sweep pick (done ++ [w']) rest
      else sweep pick (done ++ [w]) rest

def settle (pick : Win → Buf) (frame : List Win) : List Win :=
  sweep pick [] (frame.map disown)

theorem leave_not_stray (others : Bool) (pick : Win → Buf) (w w' : Win)
    (h : leave others pick w = some w') : stray w' = false := by
  unfold leave at h
  split at h
  · cases h; simp [stray]
  · split at h
    · cases h
    · cases h
      unfold stray
      cases pick w <;> simp

theorem leave_marks (others : Bool) (pick : Win → Buf) (w w' : Win)
    (h : leave others pick w = some w') :
    w'.side = w.side ∧ w'.marked = w.marked ∧ w'.filled = w.filled := by
  unfold leave at h
  split at h
  · cases h; simp
  · split at h
    · cases h
    · cases h; simp

theorem sweep_all (P : Win → Prop) (pick : Win → Buf)
    (keeps : ∀ others w w', P w → leave others pick w = some w' → P w')
    (done todo : List Win) (hd : ∀ w ∈ done, P w) (ht : ∀ w ∈ todo, P w) :
    ∀ w ∈ sweep pick done todo, P w := by
  induction todo generalizing done with
  | nil => simpa [sweep] using hd
  | cons a rest ih =>
      have ha : P a := ht a (by simp)
      have hr : ∀ w ∈ rest, P w := fun w h => ht w (by simp [h])
      unfold sweep
      split
      · split
        · exact ih done hd hr
        · rename_i w' left
          refine ih _ ?_ hr
          intro w h
          rcases List.mem_append.mp h with h | h
          · exact hd w h
          · simp at h; subst h; exact keeps _ a _ ha left
      · refine ih _ ?_ hr
        intro w h
        rcases List.mem_append.mp h with h | h
        · exact hd w h
        · simp at h; subst h; exact ha

theorem sweep_clean (pick : Win → Buf) (done todo : List Win)
    (hd : ∀ w ∈ done, stray w = false) :
    ∀ w ∈ sweep pick done todo, stray w = false := by
  induction todo generalizing done with
  | nil => simpa [sweep] using hd
  | cons a rest ih =>
      unfold sweep
      split
      · split
        · exact ih done hd
        · rename_i w' left
          refine ih _ ?_
          intro w h
          rcases List.mem_append.mp h with h | h
          · exact hd w h
          · simp at h; subst h; exact leave_not_stray _ _ _ _ left
      · rename_i fine
        refine ih _ ?_
        intro w h
        rcases List.mem_append.mp h with h | h
        · exact hd w h
        · simp at h; subst h; simpa using fine

/-- **After a fix no source window shows a tool**, whatever the frame was and
whatever `switch-to-prev-buffer` picks. -/
theorem no_tool_in_a_source_window (pick : Win → Buf) (frame : List Win) :
    ∀ w ∈ settle pick frame, stray w = false :=
  sweep_clean pick [] _ (by simp)

/-- **Only side windows and the one filling the frame stay marked.** -/
theorem only_panels_are_marked (pick : Win → Buf) (frame : List Win) :
    ∀ w ∈ settle pick frame, w.marked = true → w.side = true ∨ w.filled = true := by
  apply sweep_all (fun w => w.marked = true → w.side = true ∨ w.filled = true)
  · intro others w w' h left
    obtain ⟨s, m, f⟩ := leave_marks others pick w w' left
    rw [s, m, f]; exact h
  · simp
  · intro w h
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp h
    unfold disown
    split
    · simp
    · rename_i kept
      intro m
      cases hs : a.side <;> cases hf : a.filled <;> simp_all

theorem sweep_keeps_editing (pick : Win → Buf) (done todo : List Win)
    (h : done.any editing = true ∨ todo.any editing = true) :
    (sweep pick done todo).any editing = true := by
  induction todo generalizing done with
  | nil => simpa [sweep] using h
  | cons a rest ih =>
      unfold sweep
      split
      · rename_i isStray
        have ea : editing a = true := by
          unfold stray at isStray
          simp at isStray
          exact isStray.1
        split
        · rename_i closed
          apply ih
          unfold leave at closed
          split at closed
          · cases closed
          · split at closed
            · rename_i others
              simpa using others
            · cases closed
        · rename_i w' left
          apply ih
          obtain ⟨s, m, _⟩ := leave_marks _ _ _ _ left
          have : editing w' = true := by
            unfold editing at ea ⊢; rw [s, m]; exact ea
          left
          simp [this]
      · apply ih
        rcases h with h | h
        · left; simp [List.any_append, h]
        · simp only [List.any_cons, Bool.or_eq_true] at h
          rcases h with h | h
          · left; simp [h]
          · right; exact h

/-- **The last source window is never closed.** -/
theorem a_source_window_stays (pick : Win → Buf) (frame : List Win)
    (h : (frame.map disown).any editing = true) :
    (settle pick frame).any editing = true :=
  sweep_keeps_editing pick [] _ (Or.inr h)

/-- The fix before left a tool in the only source window when
`switch-to-prev-buffer` picked another one. -/
theorem old_leave_keeps_a_tool :
    (oldLeave false (fun _ => .tool) ⟨false, false, false, .tool, false⟩).map stray
      = some true := by decide

end Tuned.PanelSettle
