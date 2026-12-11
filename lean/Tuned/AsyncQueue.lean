/-
# The keyed job queue of `tuned-async`

`tuned-async--queue-start` is a loop, not recursion.  Its entry is

```elisp
(list key jobs on-drain running)
```

and the loop never starts a job while `running` is non-nil:

```elisp
(cond
 ((null entry) nil)
 ((nth 3 entry) nil)                  ; a synchronous/asynchronous job is running
 (t
  (let ((cell (pop (nth 1 entry))))
    (if (null cell)
        (progn ... (tuned-async--run-drain (nth 2 entry)))
      (setf (nth 3 entry) t)
      (let ((done-called nil) ...)
        (funcall (car cell) (lambda () ... (tuned-async--queue-request-start key)))
        ...)))))
```

`pop` takes the head, so jobs of one key run in enqueue order; the
`running` slot keeps a second job from starting; `--queue-request-start`
either starts the loop or sets `resume`, so a job completing on the same
stack does not grow the stack; and the `on-drain` handler runs only when the
waiting list is empty.

The model below separates the queue's essential state from the process
bookkeeping.  A job is an opaque `α`.  The state keeps `completed` jobs (in
the order they finished), the optional `running` job, and the `waiting`
list.  The central invariant is the partition

`completed ++ running.toList ++ waiting = all`

where `all` is the enqueue order.  It gives order, no duplication, and the
fact that a job can only start at the head of the remaining suffix.
`clear` is modelled separately: it drops `waiting`, stops `running`, and
drains immediately.
-/

namespace Tuned.AsyncQueue

structure State (α : Type) where
  /-- Jobs waiting, in enqueue order; the head starts next. -/
  waiting : List α
  /-- `(nth 3 entry)`: the running job, or `none`. -/
  running : Option α
  /-- Jobs that have finished, in service order. -/
  completed : List α
  /-- Number of drains.  The Elisp removes the entry after a drain, so this
  is at most one; a `Nat` here makes that bound direct. -/
  drained : Nat
  deriving Repr

/-- The state at `(push entry ...)` with no job running yet.  `all` is the
enqueue order. -/
def initial (all : List α) : State α :=
  { waiting := all, running := none, completed := [], drained := 0 }

/-- The core loop's transitions.  `start` is the guard
`((nth 3 entry) nil)`, `complete` is the job's `done` callback, and `drain`
is the `(null cell)` branch that removes the entry and calls `on-drain`. -/
inductive Step : State α → State α → Prop where
  | start {s : State α} {job : α} {rest : List α}
      (hidle : s.running = none) (hwaiting : s.waiting = job :: rest) :
      Step s { s with waiting := rest, running := some job }
  | complete {s : State α} {job : α}
      (hrunning : s.running = some job) :
      Step s { s with running := none, completed := s.completed ++ [job] }
  | drain {s : State α}
      (hwaiting : s.waiting = []) (hrunning : s.running = none)
      (hdrained : s.drained = 0) :
      Step s { s with drained := s.drained + 1 }

/-- Reachability from the initial state for `all`. -/
inductive Reachable (all : List α) : State α → Prop where
  | init : Reachable all (initial all)
  | step {s s' : State α} : Reachable all s → Step s s' → Reachable all s'

/-! ## The partition invariant -/

/-- `completed ++ running.toList ++ waiting` is exactly the enqueue order. -/
def Partition (all : List α) (s : State α) : Prop :=
  s.completed ++ s.running.toList ++ s.waiting = all

theorem initial_partition (all : List α) : Partition all (initial all) := by
  simp [Partition, initial]

theorem step_preserves_partition {all : List α} {s s' : State α}
    (hpart : Partition all s) (hstep : Step s s') : Partition all s' := by
  unfold Partition at hpart ⊢
  cases hstep with
  | start hidle hwaiting =>
      rw [hwaiting, hidle] at hpart
      simp only [Option.toList, List.append_nil] at hpart
      simpa [List.append_assoc] using hpart
  | complete hrunning =>
      rw [hrunning] at hpart
      simp only [Option.toList, List.append_nil] at hpart
      simpa [List.append_assoc] using hpart
  | drain _ _ _ => exact hpart

theorem reachable_partition {all : List α} {s : State α}
    (h : Reachable all s) : Partition all s := by
  induction h with
  | init => exact initial_partition all
  | step _ hstep ih => exact step_preserves_partition ih hstep

/-! ## FIFO order, no duplicates, one running job -/

/-- The jobs that have been served (completed, then the running one) form a
prefix of the enqueue order.  This is the queue's FIFO guarantee: no later
job can start before an earlier one. -/
theorem served_is_prefix {all : List α} {s : State α}
    (h : Reachable all s) :
    s.completed ++ s.running.toList <+: all := by
  have hpart := reachable_partition h
  unfold Partition at hpart
  rw [← hpart]
  exact List.prefix_append _ _

/-- With distinct jobs, a waiting job cannot also have completed. -/
theorem completed_and_waiting_disjoint {all : List α} {s : State α}
    (hall : all.Nodup) (h : Reachable all s) :
    s.completed.Nodup ∧ s.waiting.Nodup ∧
      (∀ j, j ∈ s.completed → j ∉ s.waiting) := by
  have hpart := reachable_partition h
  unfold Partition at hpart
  have hnodup : (s.completed ++ s.running.toList ++ s.waiting).Nodup := by
    rw [hpart]
    exact hall
  have hserved := (List.nodup_append.mp hnodup).1
  have hwaiting := (List.nodup_append.mp hnodup).2.1
  have hdisjoint := (List.nodup_append.mp hnodup).2.2
  have hcomp := (List.nodup_append.mp hserved).1
  refine ⟨hcomp, hwaiting, ?_⟩
  intro j hj hwj
  exact hdisjoint j (List.mem_append_left _ hj) j hwj rfl

/-- A new start is refused while a job runs. -/
theorem start_requires_idle {s s' : State α} (h : Step s s') :
    s.running = none ∨ ∃ j, s.running = some j := by
  cases h with
  | start hidle _ => exact Or.inl hidle
  | complete hrunning => exact Or.inr ⟨_, hrunning⟩
  | drain _ hrunning _ => exact Or.inl hrunning

/-! ## Draining -/

/-- A drained queue is empty: this is the `(null cell)` branch, which runs
`on-drain` only after the last job. -/
theorem drained_queue_is_empty {all : List α} {s : State α}
    (h : Reachable all s) :
    s.drained > 0 → s.waiting = [] ∧ s.running = none := by
  induction h with
  | init => simp [initial]
  | step _ hstep ih =>
      cases hstep with
      | start hidle hwaiting =>
          intro hd
          have hd' : _ > 0 := hd
          simp only [State.drained] at hd'
          rcases ih hd' with ⟨hempty, _⟩
          rw [hwaiting] at hempty
          simp at hempty
      | complete hrunning =>
          intro hd
          have hd' : _ > 0 := hd
          simp only [State.drained] at hd'
          rcases ih hd' with ⟨_, hidle⟩
          rw [hrunning] at hidle
          simp at hidle
      | drain hwaiting hrunning hdrained =>
          intro _
          exact ⟨hwaiting, hrunning⟩

/-- `on-drain` runs at most once: the entry is removed afterwards, and the
same removal is modelled by `drained`. -/
theorem drain_count_at_most_once {all : List α} {s : State α}
    (h : Reachable all s) : s.drained ≤ 1 := by
  induction h with
  | init => simp [initial]
  | step _ hstep ih =>
      cases hstep with
      | start _ _ => simpa using ih
      | complete _ => simpa using ih
      | drain _ _ hdrained =>
          simp only [State.drained]
          omega

/-- A queued job is not duplicated: if all jobs are distinct, the completed
part is distinct too. -/
theorem completed_nodup {all : List α} {s : State α}
    (hall : all.Nodup) (h : Reachable all s) : s.completed.Nodup :=
  (completed_and_waiting_disjoint hall h).1

/-! ## Enqueuing while jobs run -/

/-- `tuned-async-queue-push` appends to `(nth 1 entry)`.  This is the pure
part of that operation. -/
def enqueue (s : State α) (job : α) : State α :=
  { s with waiting := s.waiting ++ [job] }

theorem enqueue_appends (s : State α) (job : α) :
    (enqueue s job).waiting = s.waiting ++ [job] := rfl

theorem enqueue_does_not_touch_running (s : State α) (job : α) :
    (enqueue s job).running = s.running := rfl

/-- The new job is at the end of the enqueue order, after every job that was
already waiting.  Because a start only takes the head, it cannot jump the
queue. -/
theorem enqueue_partition {all : List α} {s : State α} (job : α)
    (h : Partition all s) : Partition (all ++ [job]) (enqueue s job) := by
  unfold Partition at h ⊢
  simp only [enqueue]
  calc
    s.completed ++ s.running.toList ++ (s.waiting ++ [job]) =
        (s.completed ++ s.running.toList ++ s.waiting) ++ [job] := by
          simp [List.append_assoc]
    _ = all ++ [job] := by rw [h]

/-- The served prefix of an enqueue is the previous served prefix; the new
job is still in the waiting suffix. -/
theorem enqueue_served_is_prefix {all : List α} {s : State α} (job : α)
    (h : Reachable all s) :
    (enqueue s job).completed ++ (enqueue s job).running.toList <+: all ++ [job] := by
  have hpart := enqueue_partition job (reachable_partition h)
  unfold Partition at hpart
  rw [← hpart]
  exact List.prefix_append _ _

/-! ## Clearing -/

/-- `tuned-async-queue-clear`: drop the waiting jobs, stop the running one,
run `on-drain`, and remove the entry.  The aborted job is put in
`completed`; the waiting jobs are dropped, not run. -/
def clear (s : State α) : State α :=
  { waiting := []
    running := none
    completed := s.completed ++ s.running.toList
    drained := 1 }

theorem clear_waiting_empty (s : State α) : (clear s).waiting = [] := rfl

theorem clear_running_none (s : State α) : (clear s).running = none := rfl

theorem clear_drained (s : State α) : (clear s).drained = 1 := rfl

/-- Clearing keeps the already served jobs and drops exactly the waiting
ones. -/
theorem clear_partition {all : List α} {s : State α}
    (h : Partition all s) :
    (clear s).completed ++ (clear s).running.toList ++ (clear s).waiting =
      s.completed ++ s.running.toList := by
  unfold Partition at h
  simp [clear]

/-- No transition of the core loop can start a dropped waiting job after a
clear: the waiting list is empty, a completion has nothing to complete, and
the drain already ran. -/
theorem clear_is_terminal (s : State α) :
    ¬ ∃ s', Step (clear s) s' := by
  rintro ⟨s', hstep⟩
  cases hstep with
  | start _ hwaiting => simp [clear] at hwaiting
  | complete hrunning => simp [clear] at hrunning
  | drain _ _ hdrained => simp [clear] at hdrained

/-- Clearing does not remove an already completed job from the history. -/
theorem clear_preserves_completed (s : State α) (job : α)
    (h : job ∈ s.completed) : job ∈ (clear s).completed :=
  List.mem_append_left _ h

/-- A cleared queue has no waiting job left to start. -/
theorem clear_has_nothing_to_start (s : State α) :
    (clear s).waiting = [] := rfl

end Tuned.AsyncQueue
