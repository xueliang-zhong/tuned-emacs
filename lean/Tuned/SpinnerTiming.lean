/-
# The mode-line loader's show and hide clocks

`tuned-spinner-mode-line-start` delays the slot by
`tuned-spinner-show-delay`, and `tuned-spinner-mode-line-stop` keeps a slot
that appeared for at least `tuned-spinner-min-duration`:

```elisp
(if (<= tuned-spinner-show-delay 0)
    (tuned-spinner--slot-show (current-buffer))
  (run-with-timer tuned-spinner-show-delay nil
                  #'tuned-spinner--slot-show (current-buffer)))
```

```elisp
(let ((left (- (+ (plist-get tuned-spinner--slot :shown-at)
                  tuned-spinner-min-duration)
               (float-time))))
  (if (<= left 0)
      (tuned-spinner--slot-hide buffer)
    (run-with-timer left nil #'tuned-spinner--slot-hide buffer)))
```

The model uses integer milliseconds.  The important boundary is at
`left = 0`: a loader that has already been visible for its minimum time hides
at once, and one that is one millisecond short waits exactly that
millisecond.  The hide time is therefore `max now deadline`.
-/

namespace Tuned.SpinnerTiming

/-- The timer delay chosen by the stop branch.  `0` means "hide now". -/
def hideDelay (shownAt duration now : Nat) : Nat :=
  if shownAt + duration ≤ now then
    0
  else
    shownAt + duration - now

/-- The instant at which a shown loader is removed. -/
def hideAt (shownAt duration now : Nat) : Nat :=
  now + hideDelay shownAt duration now

/-- The guaranteed minimum visibility is never shortened. -/
theorem hideAt_at_least_deadline (shownAt duration now : Nat) :
    shownAt + duration ≤ hideAt shownAt duration now := by
  unfold hideAt hideDelay
  split <;> omega

/-- The hide time is exactly the deadline or now, whichever is later. -/
theorem hideAt_eq_max (shownAt duration now : Nat) :
    hideAt shownAt duration now = max now (shownAt + duration) := by
  unfold hideAt hideDelay
  split <;> omega

/-- Stopping at or after the deadline hides immediately. -/
theorem stop_after_deadline_hides_now {shownAt duration now : Nat}
    (h : shownAt + duration ≤ now) :
    hideDelay shownAt duration now = 0 := by
  simp [hideDelay, h]

/-- Stopping exactly at the deadline is the boundary: no wait, no extra
visibility. -/
theorem stop_at_deadline (shownAt duration : Nat) :
    hideDelay shownAt duration (shownAt + duration) = 0 := by
  simp [hideDelay]

/-- One millisecond before the deadline waits exactly one millisecond. -/
theorem stop_one_before_deadline (shownAt duration : Nat) (h : 0 < duration) :
    hideDelay shownAt duration (shownAt + duration - 1) = 1 := by
  unfold hideDelay
  have hnot : ¬ shownAt + duration ≤ shownAt + duration - 1 := by omega
  simp [hnot]
  omega

/-- A slot that was shown at `shownAt` and stopped at `now` is visible for at
least `duration` total milliseconds (counting from the moment it appeared). -/
theorem visible_at_least_duration (shownAt duration now : Nat) :
    duration ≤ hideAt shownAt duration now - shownAt := by
  have := hideAt_at_least_deadline shownAt duration now
  omega

/-- The show delay: a non-positive delay shows at once; a positive delay
shows after exactly that delay. -/
def showAt (start delay : Nat) : Nat :=
  start + delay

theorem show_delay_zero (start : Nat) : showAt start 0 = start := by
  simp [showAt]

theorem show_delay_exact (start delay : Nat) :
    showAt start delay = start + delay := rfl

/-- With a zero-or-negative configured delay the slot is shown immediately,
which is the `(<= tuned-spinner-show-delay 0)` branch. -/
theorem immediate_show (start : Nat) : showAt start 0 = start :=
  show_delay_zero start

end Tuned.SpinnerTiming
