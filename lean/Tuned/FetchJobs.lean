/-
# `tuned-fetch--run`: the job limit and the deadline

```elisp
(rounds (ceiling count (max 1 tuned-fetch-max-jobs)))
(deadline (+ (float-time) (* tuned-fetch-timeout rounds) tuned-fetch-timeout))
...
(while (and queue (< running tuned-fetch-max-jobs) (< (float-time) deadline)) ...)
```

The deadline is computed from `(max 1 jobs)` but a job is started only while
`running < jobs` with the raw value.  For `jobs ≥ 1` the two agree.  For
`jobs ≤ 0` the deadline is `count + 1` timeouts long while no job ever
starts: the install waits for all of it.  The option is a plain `defvar`,
so a user can set it to 0.  The Lisp now starts jobs while
`running < (max 1 jobs)`.
-/

namespace Tuned.FetchJobs

/-- `(ceiling count jobs)` for `jobs ≥ 1`. -/
def ceilDiv (count jobs : Nat) : Nat := (count + jobs - 1) / jobs

/-- `(ceiling count (max 1 jobs))`. -/
def rounds (count jobs : Nat) : Nat := ceilDiv count (max 1 jobs)

/-- The timeouts the whole batch is allowed: `rounds + 1`. -/
def budget (count jobs : Nat) : Nat := rounds count jobs + 1

/-- A new job may start. `limit` is what the guard compares `running` with. -/
def mayStart (limit running queued : Nat) : Bool :=
  decide (0 < queued) && decide (running < limit)

/-- `rounds` full rounds hold every job: nothing is left unaccounted. -/
theorem rounds_cover (count jobs : Nat) (hj : 0 < jobs) :
    count ≤ jobs * rounds count jobs := by
  have h := Nat.div_add_mod (count + jobs - 1) jobs
  have hr := Nat.mod_lt (count + jobs - 1) hj
  have hmax : max 1 jobs = jobs := by omega
  simp only [rounds, ceilDiv, hmax]
  generalize jobs * ((count + jobs - 1) / jobs) = p at h ⊢
  omega

/-- With zero jobs the old guard never starts anything, however long the
queue: the batch waits out its whole budget. -/
theorem old_guard_blocks_at_zero (running queued : Nat) :
    mayStart 0 running queued = false := by
  simp [mayStart]

/-- ...and that budget is `count + 1` timeouts. -/
theorem old_budget_at_zero (count : Nat) : budget count 0 = count + 1 := by
  simp [budget, rounds, ceilDiv]

/-- The new guard starts a job whenever one is queued and none runs, for every
setting of the option. -/
theorem new_guard_starts_first_job (jobs queued : Nat) (hq : 0 < queued) :
    mayStart (max 1 jobs) 0 queued = true := by
  simp [mayStart, hq]
  omega

/-- The new guard never lets more than `max 1 jobs` run at once. -/
theorem new_guard_bounded (jobs running queued : Nat)
    (h : mayStart (max 1 jobs) running queued = true) :
    running + 1 ≤ max 1 jobs := by
  simp [mayStart] at h
  omega

/-- For a sensible setting the old and the new guard are the same. -/
theorem guards_agree (jobs running queued : Nat) (hj : 0 < jobs) :
    mayStart (max 1 jobs) running queued = mayStart jobs running queued := by
  have : max 1 jobs = jobs := by omega
  rw [this]

end Tuned.FetchJobs
