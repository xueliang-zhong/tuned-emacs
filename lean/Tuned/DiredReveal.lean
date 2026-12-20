/-
# `tuned-dired--reveal-plan`: where F6 puts point in Dired

```elisp
(defun tuned-dired--reveal-plan (listed found center)
  (cond
   ((not listed) (if center 'focus-center 'focus))
   (found (if center 'goto-center 'goto))
   (t nil)))
```

When the listing is not ready yet, the file is kept as the focus of the next
render, so point lands on it when the listing arrives.  When the listing is
already there, point moves to the file at once; a file that is not listed
leaves point alone.  `center` asks for the line to be scrolled to the middle
of the window, as `evil-scroll-line-to-center` does, and is carried into the
deferred render as `focus-center`.  The model proves the four actions and
that a missing file is never lifted to a goto or a focus.
-/

namespace Tuned.DiredReveal

inductive Plan where
  | focus
  | focusCenter
  | goto
  | gotoCenter
  deriving DecidableEq, Repr

def plan (listed found center : Bool) : Option Plan :=
  if !listed then
    some (if center then .focusCenter else .focus)
  else if found then
    some (if center then .gotoCenter else .goto)
  else
    none

/-- Without a listing the file is focused; the center flag is kept. -/
theorem unlisted_focuses (found center : Bool) :
    plan false found center = some (if center then .focusCenter else .focus) := by
  simp [plan]

/-- With a listing and the file in it, point goes there at once. -/
theorem listed_found_gotos (center : Bool) :
    plan true true center = some (if center then .gotoCenter else .goto) := by
  simp [plan]

/-- With a listing that lacks the file, nothing moves. -/
theorem listed_missing_leaves_point (center : Bool) :
    plan true false center = none := by
  simp [plan]

/-- Every action is one of the four, and the center suffix is exact. -/
theorem plan_sound (listed found center : Bool) (p : Plan)
    (h : plan listed found center = some p) :
    (listed = false ∧ (p = .focus ∨ p = .focusCenter) ∧
      ((p = .focusCenter) ↔ center = true)) ∨
    (listed = true ∧ found = true ∧ (p = .goto ∨ p = .gotoCenter) ∧
      ((p = .gotoCenter) ↔ center = true)) := by
  cases listed <;> cases found <;> cases center <;> simp [plan] at h ⊢
  all_goals try rw [← h] at *
  all_goals simp

/-- A listed file that is missing is never hidden behind a goto or a focus. -/
theorem missing_never_acts (center : Bool) (p : Plan) :
    plan true false center ≠ some p := by
  simp [plan]

/-- A center request never turns into a missing file's goto. -/
theorem center_only_with_an_action (listed found : Bool) :
    plan listed found true = none ↔ plan listed found false = none := by
  cases listed <;> cases found <;> simp [plan]

end Tuned.DiredReveal
