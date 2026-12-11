/-
# `tuned-jobs--age-string`: the unit switch of a task's age

```elisp
(defun tuned-jobs--age-string (task)
  (let ((seconds (max 0 (- (or ended (float-time)) started))))
    (cond ((< seconds 60) (format "%.1fs" seconds))
          ((< seconds 3600) (format "%dm" (round (/ seconds 60))))
          (t (format "%.1fh" (/ seconds 3600.0))))))
```

The unit is chosen by comparing the *exact* age with 60 and 3600, but the
number printed is *rounded*: `%.1f` to a tenth of a second, `round` to a whole
minute.  When the rounding carries into the next unit the list shows a
number that belongs to the unit above: `60.0s` for 59.95 s up to 59.999 s, and
`60m` for 3570 s up to 3599.999 s.

The model measures the age in whole milliseconds and rounds halves up (C's
`printf` rounds the exact binary value, which differs only on exact ties that
a float clock does not produce).  It states what is shown as a tagged number.
`ageShown` is the Lisp as it was; `ageShownFixed` is the Lisp now, which
switches unit at the rounding boundaries (59.95 s and 3570 s) instead.
-/

namespace Tuned.JobsAge

/-- What the age column shows: a number and its unit. -/
inductive Shown where
  | seconds (tenths : Nat)
  | minutes (count : Nat)
  | hours (tenths : Nat)
  deriving DecidableEq, Repr

/-- `(format "%.1f" seconds)` in tenths of a second. -/
def tenthsOfSecond (ms : Nat) : Nat := (ms + 50) / 100

/-- `(round (/ seconds 60))`. -/
def roundMinutes (ms : Nat) : Nat := (ms + 30000) / 60000

/-- `(format "%.1fh" (/ seconds 3600.0))` in tenths of an hour. -/
def tenthsOfHour (ms : Nat) : Nat := (ms + 180000) / 360000

/-- The age column as the Lisp was: units switch at exactly 60 s and 3600 s. -/
def ageShown (ms : Nat) : Shown :=
  if ms < 60000 then .seconds (tenthsOfSecond ms)
  else if ms < 3600000 then .minutes (roundMinutes ms)
  else .hours (tenthsOfHour ms)

/-- The age column now: units switch where the rounding carries over. -/
def ageShownFixed (ms : Nat) : Shown :=
  if ms < 59950 then .seconds (tenthsOfSecond ms)
  else if ms < 3570000 then .minutes (roundMinutes ms)
  else .hours (tenthsOfHour ms)

/-! ## The old boundaries

`.seconds 600` prints as `60.0s` and `.minutes 60` as `60m`: one unit too
early, where the next unit would print `1m` and `1.0h`. -/

/-- 59.95 s is shown as sixty seconds. -/
theorem old_shows_sixty_seconds : ageShown 59950 = .seconds 600 := by
  decide

/-- Every age in `[59.95 s, 60 s)` is shown as `60.0s`. -/
theorem old_sixty_seconds_range (ms : Nat) (lo : 59950 ≤ ms) (hi : ms < 60000) :
    ageShown ms = .seconds 600 := by
  simp only [ageShown, tenthsOfSecond, hi, ↓reduceIte, Shown.seconds.injEq]
  omega

/-- 3570 s is shown as sixty minutes. -/
theorem old_shows_sixty_minutes : ageShown 3570000 = .minutes 60 := by
  decide

/-- Every age in `[3570 s, 3600 s)` is shown as `60m`. -/
theorem old_sixty_minutes_range (ms : Nat) (lo : 3570000 ≤ ms)
    (hi : ms < 3600000) : ageShown ms = .minutes 60 := by
  have h60 : ¬ ms < 60000 := by omega
  simp only [ageShown, roundMinutes, h60, hi, ↓reduceIte, Shown.minutes.injEq]
  omega

/-! ## The new boundaries -/

/-- Seconds never reach 60.0. -/
theorem fixed_seconds_below_sixty (ms t : Nat) (h : ageShownFixed ms = .seconds t) :
    t < 600 := by
  simp only [ageShownFixed, tenthsOfSecond] at h
  split at h
  · injection h with h
    omega
  · split at h <;> simp at h

/-- Minutes are between 1 and 59: a minute count is never `0m` and never
`60m`. -/
theorem fixed_minutes_in_range (ms m : Nat) (h : ageShownFixed ms = .minutes m) :
    1 ≤ m ∧ m ≤ 59 := by
  simp only [ageShownFixed, roundMinutes] at h
  split at h
  · simp at h
  · split at h
    · injection h with h
      omega
    · simp at h

/-- Hours start at 1.0: an hour count is never `0.9h`. -/
theorem fixed_hours_at_least_one (ms t : Nat) (h : ageShownFixed ms = .hours t) :
    10 ≤ t := by
  simp only [ageShownFixed, tenthsOfHour] at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · injection h with h
      omega

/-- The new rule agrees with the old one everywhere except in the two
rounding windows, so nothing else on screen changes. -/
theorem fixed_agrees_outside_the_windows (ms : Nat)
    (h1 : ms < 59950 ∨ 60000 ≤ ms) (h2 : ms < 3570000 ∨ 3600000 ≤ ms) :
    ageShownFixed ms = ageShown ms := by
  unfold ageShownFixed ageShown
  split <;> split <;> try split
  all_goals (try split)
  all_goals first | rfl | omega

end Tuned.JobsAge
