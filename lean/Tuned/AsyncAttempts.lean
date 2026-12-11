/-
# `tuned-async-attempts`: the fallback chain

`tuned-async-attempts` is the job used by GBlame, the package commands and
other callers that have several equivalent commands to try:

```elisp
(lambda (done)
  (let ((settled nil))
    (cl-labels ((finish (proc)
                  (unless settled
                    (setq settled t)
                    (unwind-protect (when on-done (funcall on-done proc))
                      (funcall done))))
                (attempt (rest)
                  (if (null rest)
                      (finish nil)
                    (let* ((last (null (cdr rest)))
                           (proc (condition-case err (funcall (car rest)) ...)))
                      (if (not (processp proc))
                          (if (not last) (attempt (cdr rest)) (finish proc))
                        (tuned-async-on-exit
                         proc
                         (lambda (p)
                           (if (and (not last)
                                    (/= 0 (or (tuned-async-exit-code p) 1)))
                               (attempt (cdr rest))
                             (finish p)))) ...))))))
      (attempt thunks))))
```

The pure part is the choice: try the next thunk when one fails to start or
exits non-zero, stop at the first zero, and finish the last attempt whatever
its exit code.  `settled` makes `on-done` and `done` run at most once; this
file proves the corresponding `finishCount` is exactly one for every list,
including the empty list (where the queue still has to advance).

`Attempt.notStarted` covers a thunk that signals or returns a non-process.
`Attempt.exited code` is a process that ended with `code`.
-/

namespace Tuned.AsyncAttempts

inductive Attempt where
  /-- The thunk signalled or did not return a process. -/
  | notStarted
  /-- A process ended with this exit code. -/
  | exited (code : Int)
  deriving Repr, DecidableEq

/-- The exit code `on-done` receives: the first zero, or the last attempt's
code, or `none` when no attempt started a process. -/
def choose : List Attempt → Option Int
  | [] => none
  | [attempt] =>
      match attempt with
      | .notStarted => none
      | .exited code => some code
  | attempt :: rest =>
      match attempt with
      | .notStarted => choose rest
      | .exited 0 => some 0
      | .exited _ => choose rest

/-- No thunk at all still has to advance the queue; `on-done` gets nil. -/
@[simp] theorem choose_nil : choose [] = none := rfl

@[simp] theorem choose_single_notStarted :
    choose [Attempt.notStarted] = none := rfl

@[simp] theorem choose_single_exited (code : Int) :
    choose [Attempt.exited code] = some code := rfl

/-- A zero exit short-circuits the rest of the list. -/
@[simp] theorem choose_zero_stops (rest : List Attempt) :
    choose (Attempt.exited 0 :: rest) = some 0 := by
  cases rest <;> rfl

/-- A non-zero exit tries the next command, when there is one.  The last
attempt always finishes, so the `rest ≠ []` side condition is essential. -/
theorem choose_nonzero_continues (code : Int) (h : code ≠ 0)
    (rest : List Attempt) (hne : rest ≠ []) :
    choose (Attempt.exited code :: rest) = choose rest := by
  cases rest with
  | nil => contradiction
  | cons a rest =>
      simp [choose, h]

/-- A thunk that could not start tries the next command. -/
theorem choose_notStarted_continues (rest : List Attempt) :
    choose (Attempt.notStarted :: rest) = choose rest := by
  cases rest <;> rfl

/-- If every attempt fails to start, `on-done` gets nil. -/
theorem choose_all_notStarted (n : Nat) :
    choose (List.replicate n Attempt.notStarted) = none := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [show List.replicate (n + 1) Attempt.notStarted =
            Attempt.notStarted :: List.replicate n Attempt.notStarted by
        simp [List.replicate]]
      rw [choose_notStarted_continues]
      exact ih

/-- The last attempt is the one that finishes when every earlier one failed
before reaching a process that could succeed. -/
theorem choose_last_of_prefix_nonzero (pre : List Int) (last : Int)
    (h : ∀ code ∈ pre, code ≠ 0) :
    choose (pre.map Attempt.exited ++ [Attempt.exited last]) = some last := by
  induction pre with
  | nil => rfl
  | cons code rest ih =>
      have hcode : code ≠ 0 := h code (by simp)
      have hrest : ∀ c ∈ rest, c ≠ 0 := by
        intro c hc
        exact h c (by simp [hc])
      simp only [List.map_cons, List.cons_append]
      have hne : rest.map Attempt.exited ++ [Attempt.exited last] ≠ [] := by simp
      rw [choose_nonzero_continues code hcode _ hne]
      exact ih hrest

/-- A chosen non-zero code really appeared in the list. -/
theorem choose_some_mem {attempts : List Attempt} {code : Int}
    (h : choose attempts = some code) :
    Attempt.exited code ∈ attempts := by
  induction attempts with
  | nil => simp at h
  | cons a rest ih =>
      cases rest with
      | nil =>
          cases a with
          | notStarted => simp at h
          | exited c =>
              simp only [choose] at h
              cases h
              simp
      | cons b rest =>
          cases a with
          | notStarted =>
              simp only [choose] at h
              exact List.mem_cons_of_mem _ (ih h)
          | exited c =>
              by_cases hc : c = 0
              · subst hc
                simp only [choose] at h
                cases h
                simp
              · simp only [choose, if_neg hc] at h
                exact List.mem_cons_of_mem _ (ih h)

/-- A zero is returned only if some attempt exited zero. -/
theorem choose_zero_only_if_some_zero {attempts : List Attempt}
    (h : choose attempts = some 0) :
    Attempt.exited 0 ∈ attempts :=
  choose_some_mem h

/-- `finish` is called exactly once per job.  In the Elisp this is the
`settled` flag; here it is a count over the same control flow. -/
def finishCount : List Attempt → Nat
  | [] => 1
  | [_] => 1
  | attempt :: rest =>
      match attempt with
      | .notStarted => finishCount rest
      | .exited 0 => 1
      | .exited _ => finishCount rest

theorem finishCount_eq_one (attempts : List Attempt) :
    finishCount attempts = 1 := by
  induction attempts with
  | nil => rfl
  | cons a rest ih =>
      cases rest with
      | nil =>
          cases a <;> rfl
      | cons b rest =>
          cases a with
          | notStarted => simpa [finishCount] using ih
          | exited c =>
              by_cases hc : c = 0
              · subst hc
                rfl
              · simpa [finishCount, hc] using ih

/-- The number of thunks actually invoked.  The list is never reordered, so
this is at most the number of attempts offered. -/
def attemptsTried : List Attempt → Nat
  | [] => 0
  | [_] => 1
  | attempt :: rest =>
      match attempt with
      | .exited 0 => 1
      | _ => 1 + attemptsTried rest

theorem attemptsTried_cons_le (a : Attempt) (rest : List Attempt) :
    attemptsTried (a :: rest) ≤ 1 + attemptsTried rest := by
  cases rest with
  | nil =>
      cases a <;> simp [attemptsTried]
  | cons b rest =>
      cases a with
      | notStarted => simp [attemptsTried]
      | exited c =>
          by_cases hc : c = 0
          · subst hc
            simp [attemptsTried]
          · simp [attemptsTried, hc]

theorem attemptsTried_le_length (attempts : List Attempt) :
    attemptsTried attempts ≤ attempts.length := by
  induction attempts with
  | nil => simp [attemptsTried]
  | cons a rest ih =>
      have hstep := attemptsTried_cons_le a rest
      simp only [List.length_cons]
      omega

/-! ## Boundaries -/

/-- No attempt: the queue's `done` still runs, without `on-done`'s process. -/
theorem empty_finishes_with_nil : choose [] = none := rfl

/-- An all-failure chain finishes the last attempt, not the first. -/
theorem last_nonzero_wins :
    choose [Attempt.exited 1, Attempt.exited 2] = some 2 := by decide

/-- A zero in the middle stops the chain before the later attempts. -/
theorem zero_in_the_middle_stops :
    choose [Attempt.exited 1, Attempt.exited 0, Attempt.exited 2] = some 0 := by
  decide

/-- A failed-to-start first attempt does not hide a later success. -/
theorem notStarted_then_zero :
    choose [Attempt.notStarted, Attempt.exited 0] = some 0 := by
  decide

/-- Every path finishes once, including the empty and all-not-started paths. -/
theorem every_path_finishes_once :
    finishCount [] = 1 ∧
    finishCount [Attempt.notStarted] = 1 ∧
    finishCount [Attempt.exited 0, Attempt.exited 1] = 1 := by
  decide

end Tuned.AsyncAttempts
