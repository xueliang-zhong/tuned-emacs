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
 ((assoc key tuned-async--queue-stopping) nil) ; a polite stop is still live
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

## Why `stopping` is in the model

A *polite* clear asks the process group to stop and removes the queue entry
at once.  The process is still alive until it handles the signal or the
grace period kills it, and `tuned-async--queue-stopping` remembers it.
The old model had no such state, so it could not see the window between
`tuned-async-queue-clear KEY t` and the process actually exiting.  In that
window a `tuned-async-queue-push` for the same KEY used to create a new
entry and start a second process.  The model now has a `stopping` slot and
the `start` transition requires both `running = none` **and**
`stopping = none`, which is the guard the Lisp needs.

## The state

* `waiting` — jobs that have not started, in enqueue order;
* `running` — the live job, if any;
* `stopping` — the live job a polite clear asked to stop, if any;
* `completed` — jobs that have finished, in service order;
* `dropped` — jobs a clear discarded, in enqueue order;
* `enqueued` — the whole enqueue log, in enqueue order;
* `entry` — whether the `--queue-table` entry still exists.

`served = completed ++ running ++ stopping` is the service order.
`live = running ++ stopping` is the set of processes that still exist.
The enqueue log grows only at the tail, and a job starts only from the head
of `waiting`.

The central invariant is

`filter (not in dropped) enqueued = served ++ waiting`

which is the right form for a queue that can drop jobs.  It says that the
jobs that were not dropped are exactly the served prefix followed by the
waiting suffix; the dropped jobs are skipped, not reordered.  From it we get
`served <+ enqueued`: the service order is a subsequence of the enqueue
order, so a later job can never be served before an earlier one.  (It is not
a prefix once a clear has dropped jobs in the middle of the log.)
-/

namespace Tuned.AsyncQueue

-- The instance is only needed to filter the enqueue log by `dropped`; the
-- guard and order theorems below do not depend on it.
set_option linter.unusedSectionVars false

structure State (α : Type) where
  /-- Jobs waiting, in enqueue order; the head starts next. -/
  waiting : List α
  /-- `(nth 3 entry)`: the running job, or `none`. -/
  running : Option α
  /-- A politely stopped process that has not gone yet. -/
  stopping : Option α
  /-- Jobs that have finished, in service order. -/
  completed : List α
  /-- Jobs a clear discarded, in enqueue order. -/
  dropped : List α
  /-- The enqueue log, in enqueue order. -/
  enqueued : List α
  /-- Whether the `--queue-table` entry still exists.  A drain and a clear
  remove it; a push creates it again. -/
  entry : Bool
  deriving Repr

namespace State

/-- The service order: finished jobs, then the running one, then the
politely stopped one.  At most one of the last two is set. -/
def served (s : State α) : List α :=
  s.completed ++ s.running.toList ++ s.stopping.toList

/-- The processes that still exist for this key: at most one. -/
def live (s : State α) : List α :=
  s.running.toList ++ s.stopping.toList

/-- The jobs that were not dropped, in enqueue order. -/
def active [DecidableEq α] (s : State α) : List α :=
  s.enqueued.filter (fun j => j ∉ s.dropped)

end State

/-- The state at `(push entry ...)` with no job running yet. -/
def initial (all : List α) : State α :=
  { waiting := all, running := none, stopping := none, completed := [],
    dropped := [], enqueued := all, entry := true }

/-- Add a job to the tail of the waiting list and to the enqueue log.
This is the pure part of `tuned-async-queue-push`. -/
def enqueue (s : State α) (job : α) : State α :=
  { s with waiting := s.waiting ++ [job],
           enqueued := s.enqueued ++ [job], entry := true }

/-- The transitions of the queue, labelled by the operation that caused
them.  A label makes the guard theorems readable: `Step .start s s'` is a
start, `Step .clear s s'` an abortive clear, and so on. -/
inductive Label where
  | push | start | complete | drain | clear | clearPolite | stop
  deriving DecidableEq, Repr

inductive Step : Label → State α → State α → Prop where
  | push {s : State α} (job : α) (hfresh : job ∉ s.enqueued) :
      Step .push s (enqueue s job)
  | start {s : State α} {job : α} {rest : List α}
      (hwaiting : s.waiting = job :: rest)
      (hidle : s.running = none) (hstopping : s.stopping = none)
      (hentry : s.entry = true) :
      Step .start s { s with waiting := rest, running := some job }
  | complete {s : State α} {job : α} (hrunning : s.running = some job) :
      Step .complete s { s with
        running := none, completed := s.completed ++ [job] }
  | drain {s : State α}
      (hwaiting : s.waiting = []) (hidle : s.running = none)
      (hstopping : s.stopping = none) (hentry : s.entry = true) :
      Step .drain s { s with entry := false }
  | clear {s : State α} (hentry : s.entry = true) :
      Step .clear s { s with
        waiting := [], running := none,
        completed := s.completed ++ s.running.toList,
        dropped := s.dropped ++ s.waiting, entry := false }
  | clearPolite {s : State α} {job : α}
      (hentry : s.entry = true) (hrunning : s.running = some job) :
      Step .clearPolite s { s with
        waiting := [], running := none, stopping := some job,
        dropped := s.dropped ++ s.waiting, entry := false }
  | stop {s : State α} {job : α}
      (hstopping : s.stopping = some job) :
      Step .stop s { s with
        stopping := none, completed := s.completed ++ [job] }

/-- Reachability from a distinct enqueue order.  The initial state already
has every job waiting, so `push` adds only jobs that are not in the log. -/
inductive Reachable : State α → Prop where
  | init (all : List α) (h : all.Nodup) : Reachable (initial all)
  | step {s s' : State α} {l : Label} :
      Reachable s → Step l s s' → Reachable s'

section Invariants

variable [DecidableEq α]

/-- The queue's data invariant.

* the enqueue log is distinct;
* every dropped job was enqueued;
* the non-dropped jobs are exactly the served prefix plus the waiting
  suffix.  This is the order statement: dropped jobs are skipped, never
  moved.

`filter` is used instead of an equality `enqueued = served ++ dropped ++
waiting` because a start takes a waiting job from *behind* the dropped ones
and moves it into the served prefix; the concatenation would have to commute
the job past the dropped list.  Filtering the dropped jobs out first is
exactly the order a reader of the queue sees.

The last component is safety, not order: `running` and `stopping` are never
both set.  Keeping it in the same invariant lets the `stop` and
`clearPolite` transitions derive the idle slot they need instead of taking it
as a premise. -/
def Exclusive (s : State α) : Prop :=
  s.running = none ∨ s.stopping = none

def WF (s : State α) : Prop :=
  s.enqueued.Nodup ∧
  (∀ j, j ∈ s.dropped → j ∈ s.enqueued) ∧
  s.active = s.served ++ s.waiting ∧
  Exclusive s

theorem initial_wf (all : List α) (h : all.Nodup) : WF (initial all) := by
  refine ⟨h, ?_, ?_, ?_⟩
  · intro j hj
    simp [initial] at hj
  · simp [State.active, State.served, initial]
  · exact Or.inl rfl

/-- The waiting list and the served list are disjoint: they are two parts of
the distinct non-dropped list. -/
theorem served_waiting_disjoint {s : State α} (h : WF s) :
    ∀ j, j ∈ s.served → j ∉ s.waiting := by
  have hnodup : (s.served ++ s.waiting).Nodup := by
    rw [← h.2.2.1]
    exact (List.filter_sublist (p := fun j => j ∉ s.dropped)
              (l := s.enqueued)).nodup h.1
  intro j hj hw
  exact (List.nodup_append.mp hnodup).2.2 j hj j hw rfl

theorem waiting_self_filter (l : List α) :
    l.filter (fun j => j ∉ l) = [] := by
  rw [List.filter_eq_nil_iff]
  intro a ha hp
  exact (of_decide_eq_true hp) ha

theorem filter_not_mem_append (s : State α) (h : WF s) :
    s.enqueued.filter (fun j => j ∉ (s.dropped ++ s.waiting)) = s.served := by
  have hcomp :
      s.enqueued.filter (fun j => j ∉ (s.dropped ++ s.waiting)) =
        s.active.filter (fun j => j ∉ s.waiting) := by
    symm
    calc
      s.active.filter (fun j => j ∉ s.waiting)
          = s.enqueued.filter
              (fun j => (j ∉ s.waiting) && (j ∉ s.dropped)) := by
            rw [State.active, List.filter_filter]
      _ = s.enqueued.filter (fun j => j ∉ (s.dropped ++ s.waiting)) := by
            apply List.filter_congr
            intro j _
            simp [List.mem_append, not_or, and_comm]
  rw [hcomp, h.2.2.1, List.filter_append]
  have hserved : s.served.filter (fun j => j ∉ s.waiting) = s.served := by
    apply List.filter_eq_self.mpr
    intro j hj
    exact decide_eq_true_eq.mpr (served_waiting_disjoint h j hj)
  have hwaiting : s.waiting.filter (fun j => j ∉ s.waiting) = [] :=
    waiting_self_filter s.waiting
  rw [hserved, hwaiting, List.append_nil]

theorem step_preserves_wf {s s' : State α} {l : Label}
    (hwf : WF s) (hstep : Step l s s') : WF s' := by
  obtain ⟨hnodup, hsubset, hactive, hexcl⟩ := hwf
  cases hstep with
  | push job hfresh =>
      have hnotdropped : job ∉ s.dropped := fun h => hfresh (hsubset job h)
      have hfilter :
          (s.enqueued ++ [job]).filter (fun j => j ∉ s.dropped) =
            s.active ++ [job] := by
        simp [State.active, List.filter_append, hnotdropped]
      refine ⟨?_, ?_, ?_, ?_⟩
      · refine List.nodup_append.mpr ⟨hnodup, by simp, ?_⟩
        intro a ha b hb
        simp at hb
        subst hb
        exact fun heq => hfresh (heq ▸ ha)
      · intro j hj
        exact List.mem_append_left _ (hsubset j hj)
      · show (s.enqueued ++ [job]).filter (fun j => j ∉ s.dropped) =
          s.completed ++ s.running.toList ++ s.stopping.toList ++
            (s.waiting ++ [job])
        rw [hfilter, hactive]
        simp [State.served, List.append_assoc]
      · simpa [Exclusive, enqueue] using hexcl
  | start hwaiting hidle hstopping _ =>
      refine ⟨hnodup, hsubset, ?_, Or.inr hstopping⟩
      simpa [State.active, State.served, hidle, hstopping, hwaiting,
             List.append_assoc] using hactive
  | complete hrunning =>
      refine ⟨hnodup, hsubset, ?_, Or.inl rfl⟩
      simpa [State.active, State.served, hrunning, List.append_assoc]
        using hactive
  | drain _ _ _ _ =>
      exact ⟨hnodup, hsubset, hactive, hexcl⟩
  | clear _ =>
      have hserved :
          s.enqueued.filter (fun j => j ∉ (s.dropped ++ s.waiting)) =
            s.served :=
        filter_not_mem_append s ⟨hnodup, hsubset, hactive, hexcl⟩
      refine ⟨hnodup, ?_, ?_, Or.inl rfl⟩
      · intro j hj
        rw [List.mem_append] at hj
        rcases hj with hj | hj
        · exact hsubset j hj
        · have : j ∈ s.active := by
            rw [hactive]; exact List.mem_append_right _ hj
          exact (List.mem_filter.mp this).1
      · have hserved' :
            s.enqueued.filter (fun j => j ∉ (s.dropped ++ s.waiting)) =
              s.served := hserved
        simpa [State.active, State.served, List.append_assoc] using hserved'
  | clearPolite _ hrunning =>
      have hstopping : s.stopping = none := by
        rcases hexcl with h | h
        · rw [hrunning] at h; cases h
        · exact h
      have hserved :
          s.enqueued.filter (fun j => j ∉ (s.dropped ++ s.waiting)) =
            s.served :=
        filter_not_mem_append s ⟨hnodup, hsubset, hactive, hexcl⟩
      refine ⟨hnodup, ?_, ?_, Or.inl rfl⟩
      · intro j hj
        rw [List.mem_append] at hj
        rcases hj with hj | hj
        · exact hsubset j hj
        · have : j ∈ s.active := by
            rw [hactive]; exact List.mem_append_right _ hj
          exact (List.mem_filter.mp this).1
      · simpa [State.active, State.served, hrunning, hstopping,
               List.append_assoc] using hserved
  | stop hstopping =>
      have hrunning : s.running = none := by
        rcases hexcl with h | h
        · exact h
        · rw [hstopping] at h; cases h
      refine ⟨hnodup, hsubset, ?_, Or.inr rfl⟩
      simpa [State.active, State.served, hrunning, hstopping,
             List.append_assoc] using hactive

theorem reachable_wf {s : State α} (h : Reachable s) : WF s := by
  induction h with
  | init all hnodup => exact initial_wf all hnodup
  | step _ hstep ih => exact step_preserves_wf ih hstep

/-! ## Service order and no duplicates -/

/-- A served job is in the enqueue log: the service order is a subsequence
of the enqueue order.  A job therefore cannot jump over an earlier job that
is still waiting. -/
theorem served_sublist {s : State α} (h : Reachable s) :
    s.served.Sublist s.enqueued := by
  have hwf := reachable_wf h
  have hactive : s.active = s.served ++ s.waiting := hwf.2.2.1
  have hsub : s.active.Sublist s.enqueued := by
    unfold State.active
    exact List.filter_sublist
  rw [hactive] at hsub
  exact (List.sublist_append_left s.served s.waiting).trans hsub

/-- With distinct jobs, no job is served twice. -/
theorem served_nodup {s : State α} (h : Reachable s) : s.served.Nodup := by
  have hsub := served_sublist h
  have hnodup := (reachable_wf h).1
  exact hsub.nodup hnodup

/-- A waiting job is not already served. -/
theorem waiting_not_served {s : State α} (h : Reachable s) :
    ∀ j, j ∈ s.waiting → j ∉ s.served := by
  have hdisjoint := served_waiting_disjoint (reachable_wf h)
  intro j hj hserved
  exact hdisjoint j hserved hj

/-- A dropped job was never served: a clear only drops the waiting suffix. -/
theorem dropped_not_served {s : State α} (h : Reachable s) :
    ∀ j, j ∈ s.dropped → j ∉ s.served := by
  have hwf := reachable_wf h
  intro j hdropped hserved
  have hmem : j ∈ s.active := by
    rw [hwf.2.2.1]
    exact List.mem_append_left _ hserved
  exact (of_decide_eq_true (List.mem_filter.mp hmem).2) hdropped

/-- The finished part of the service order is distinct too. -/
theorem completed_nodup {s : State α} (h : Reachable s) : s.completed.Nodup := by
  have hsub : s.completed.Sublist s.served := by
    unfold State.served
    simp [List.append_assoc]
  exact hsub.nodup (served_nodup h)

/-! ## At most one live process -/

theorem reachable_exclusive {s : State α} (h : Reachable s) : Exclusive s :=
  (reachable_wf h).2.2.2

/-- **The key safety property**: one key has at most one live process.
`live` counts the running job and the politely stopped one; both are real
processes until `stop` runs. -/
theorem at_most_one_live_process {s : State α} (h : Reachable s) :
    s.live.length ≤ 1 := by
  rcases reachable_exclusive h with hrunning | hstopping
  · simp [State.live, hrunning]
  · simp [State.live, hstopping]

/-- The same property without the list: both slots cannot be occupied. -/
theorem not_two_live {s : State α} (h : Reachable s) :
    ¬ (∃ j k, s.running = some j ∧ s.stopping = some k) := by
  rcases reachable_exclusive h with hrunning | hstopping
  · rintro ⟨j, k, hj, _⟩
    rw [hrunning] at hj
    cases hj
  · rintro ⟨j, k, _, hk⟩
    rw [hstopping] at hk
    cases hk

/-! ## The start guard -/

/-- A start needs both slots empty.  This is the guard the Lisp's
`(nth 3 entry)` check and the new `--queue-stopping` check implement. -/
theorem start_requires_idle {s s' : State α} (h : Step .start s s') :
    s.running = none ∧ s.stopping = none := by
  cases h with
  | start _ hidle hstopping _ => exact ⟨hidle, hstopping⟩

/-- A start takes the head of the waiting list; no later job can start
first. -/
theorem start_takes_head {s s' : State α} (h : Step .start s s') :
    ∃ job rest, s.waiting = job :: rest ∧
      s'.running = some job ∧ s'.waiting = rest := by
  cases h with
  | start hwaiting _ _ _ => exact ⟨_, _, hwaiting, rfl, rfl⟩

/-- While a polite stop is in progress, no start transition exists. -/
theorem start_impossible_while_stopping {s s' : State α} {j : α}
    (hstopping : s.stopping = some j) (h : Step .start s s') : False := by
  have hnone := (start_requires_idle h).2
  rw [hstopping] at hnone
  cases hnone

/-- A push during a polite stop leaves the running slot alone and keeps the
stopping slot, so the start guard still holds for the new job. -/
theorem push_keeps_the_stop_guard {s s' : State α} {j : α}
    (hstopping : s.stopping = some j) (h : Step .push s s') :
    s'.stopping = some j ∧ s'.running = s.running := by
  cases h with
  | push _ _ => exact ⟨by simpa [enqueue] using hstopping, rfl⟩

/-- The precise sequence that used to start a second process: after a
polite clear, a push is queued but cannot start. -/
theorem push_after_polite_clear_waits {s : State α} {j : α}
    (hstopping : s.stopping = some j) (hrunning : s.running = none)
    (k : α) (_hfresh : k ∉ s.enqueued) :
    (enqueue s k).running = none ∧
    (enqueue s k).stopping = some j ∧
    (enqueue s k).waiting = s.waiting ++ [k] := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [enqueue] using hrunning
  · simpa [enqueue] using hstopping
  · simp [enqueue]

/-! ## Completing and stopping -/

/-- A completed job leaves the running slot and joins the service order. -/
theorem complete_serves_the_job {s s' : State α}
    (h : Step .complete s s') : s'.served = s.served := by
  cases h with
  | complete hrunning =>
      simp [State.served, hrunning, List.append_assoc]

/-- A stopped job leaves the stopping slot and joins the service order. -/
theorem stop_serves_the_job {s s' : State α}
    (h : Step .stop s s') (hrunning : s.running = none) :
    s'.served = s.served := by
  cases h with
  | stop hstopping =>
      simp [State.served, hstopping, hrunning]

/-- A stopped process is recorded exactly once: `stop` empties `stopping`,
so a second `stop` needs another polite clear. -/
theorem no_stop_twice {s s' s'' : State α}
    (h1 : Step .stop s s') (h2 : Step .stop s' s'') : False := by
  cases h1 with
  | stop _ =>
      cases h2 with
      | stop hstopping => simp at hstopping

/-! ## Draining -/

/-- A drain needs an existing, idle, empty entry.  It removes the entry. -/
theorem drain_requires_empty {s s' : State α} (h : Step .drain s s') :
    s.waiting = [] ∧ s.running = none ∧ s.stopping = none ∧
    s.entry = true ∧ s'.entry = false := by
  cases h with
  | drain hwaiting hidle hstopping hentry =>
      exact ⟨hwaiting, hidle, hstopping, hentry, rfl⟩

/-- A drain disarms the entry, so a second drain without a push is
impossible.  (The old model wrote the one-drain bound into the premise; here
it follows from the entry flag.) -/
theorem no_drain_twice {s s' s'' : State α}
    (h1 : Step .drain s s') (h2 : Step .drain s' s'') : False := by
  obtain ⟨_, _, _, _, hfalse⟩ := drain_requires_empty h1
  obtain ⟨_, _, _, htrue, _⟩ := drain_requires_empty h2
  rw [hfalse] at htrue
  cases htrue

/-! ## Clearing -/

/-- A clear drops exactly the waiting jobs and serves the running one. -/
theorem clear_drops_only_waiting {s s' : State α} (h : Step .clear s s') :
    s'.waiting = [] ∧ s'.dropped = s.dropped ++ s.waiting ∧
    s'.served = s.served := by
  cases h with
  | clear _ =>
      refine ⟨rfl, rfl, ?_⟩
      simp [State.served, List.append_assoc]

/-- A polite clear moves the running job to `stopping`, drops the waiting
jobs and removes the entry.  The served order is unchanged. -/
theorem polite_clear_moves_the_process {s s' : State α}
    (h : Step .clearPolite s s') (hstopping : s.stopping = none) :
    ∃ j, s.running = some j ∧ s'.running = none ∧ s'.stopping = some j ∧
      s'.waiting = [] ∧ s'.entry = false ∧ s'.served = s.served := by
  cases h with
  | clearPolite _ hrunning =>
      exact ⟨_, hrunning, rfl, rfl, rfl, rfl, by
        simp [State.served, hrunning, hstopping]⟩

/-- A clear removes the entry, so a later drain needs a new push. -/
theorem clear_disarms {s s' : State α} (h : Step .clear s s') :
    s'.entry = false := by
  cases h with
  | clear _ => rfl

theorem polite_clear_disarms {s s' : State α} (h : Step .clearPolite s s') :
    s'.entry = false := by
  cases h with
  | clearPolite _ _ => rfl

/-- A clear disarms the entry, so a second clear needs a push first: clearing
twice is the same as clearing once (class 4). -/
theorem no_clear_twice {s s' s'' : State α}
    (h1 : Step .clear s s') (h2 : Step .clear s' s'') : False := by
  have hfalse := clear_disarms h1
  cases h2 with
  | clear hentry =>
      rw [hfalse] at hentry
      cases hentry

/-- The same for a polite clear. -/
theorem no_polite_clear_twice {s s' s'' : State α}
    (h1 : Step .clearPolite s s') (h2 : Step .clearPolite s' s'') : False := by
  have hfalse := polite_clear_disarms h1
  cases h2 with
  | clearPolite hentry _ =>
      rw [hfalse] at hentry
      cases hentry

/-! ## The synchronous reference queue (class 5)

The plain FIFO queue the async implementation is meant to behave like: no
processes, no stopping window, no drains.  The equivalence statement is
`ref_observation`: at every reachable state, the non-dropped enqueue order is
exactly `served ++ waiting`, and each step is the reference step. -/

structure Ref (α : Type) where
  served : List α
  waiting : List α
  deriving Repr

namespace Ref

def ofState (s : State α) : Ref α :=
  { served := s.served, waiting := s.waiting }

def push (r : Ref α) (j : α) : Ref α :=
  { r with waiting := r.waiting ++ [j] }

def start : Ref α → Option (Ref α)
  | r => match r.waiting with
    | [] => none
    | j :: rest => some { served := r.served ++ [j], waiting := rest }

def clear (r : Ref α) : Ref α :=
  { r with waiting := [] }

end Ref

/-- The queue seen from the reference: the non-dropped enqueue order is the
reference's `served ++ waiting`.  The async machinery (processes, stopping,
drains) does not change what a synchronous FIFO queue would have done. -/
theorem ref_observation {s : State α} (h : Reachable s) :
    s.active = (Ref.ofState s).served ++ (Ref.ofState s).waiting :=
  (reachable_wf h).2.2.1

/-- A push is the reference `push`. -/
theorem push_matches_reference {s s' : State α} (h : Step .push s s') :
    ∃ job, Ref.push (Ref.ofState s) job = Ref.ofState s' := by
  cases h with
  | push job hfresh =>
      exact ⟨job, by simp [Ref.push, Ref.ofState, enqueue, State.served]⟩

/-- A start is exactly the reference `start`: take the head of `waiting` and
append it to `served`. -/
theorem start_matches_reference {s s' : State α} (h : Step .start s s') :
    Ref.start (Ref.ofState s) = some (Ref.ofState s') := by
  cases h with
  | start hwaiting hidle hstopping _ =>
      simp [Ref.start, Ref.ofState, State.served, hwaiting, hidle, hstopping]

/-- A clear is the reference `clear`: drop the waiting jobs and keep the
service order. -/
theorem clear_matches_reference {s s' : State α} (h : Step .clear s s') :
    Ref.clear (Ref.ofState s) = Ref.ofState s' := by
  cases h with
  | clear _ =>
      simp [Ref.clear, Ref.ofState, State.served, List.append_assoc]

/-- A polite clear is the same reference `clear`; the extra `stopping` state
does not change the observation. -/
theorem polite_clear_matches_reference {s s' : State α}
    (h : Step .clearPolite s s') (hstopping : s.stopping = none) :
    Ref.clear (Ref.ofState s) = Ref.ofState s' := by
  cases h with
  | clearPolite _ hrunning =>
      simp [Ref.clear, Ref.ofState, State.served, hrunning, hstopping]

/-- A completed job is a stutter in the reference: it was already served. -/
theorem complete_matches_reference {s s' : State α}
    (h : Step .complete s s') :
    Ref.ofState s' = Ref.ofState s := by
  cases h with
  | complete hrunning =>
      simp [Ref.ofState, State.served, hrunning, List.append_assoc]

/-- A stop is a stutter in the reference. -/
theorem stop_matches_reference {s s' : State α}
    (h : Step .stop s s') (hrunning : s.running = none) :
    Ref.ofState s' = Ref.ofState s := by
  cases h with
  | stop hstopping =>
      simp [Ref.ofState, State.served, hstopping, hrunning]

/-- A drain is a stutter in the reference. -/
theorem drain_matches_reference {s s' : State α} (h : Step .drain s s') :
    Ref.ofState s' = Ref.ofState s := by
  cases h with
  | drain _ _ _ _ => rfl

end Invariants

/-! ## Mutation check: the guard is what the theorem uses

A reader might "simplify" the model by dropping the `stopping = none` guard
from `start`.  This relation is exactly that mutation; it is not reachable in
the real queue, and the counterexample below is the two-process window the
guard closes.  If the guard is removed, `at_most_one_live_process` is false.
-/

inductive BlindStep : State α → State α → Prop where
  | push {s : State α} (job : α) (hfresh : job ∉ s.enqueued) :
      BlindStep s (enqueue s job)
  | start {s : State α} {job : α} {rest : List α}
      (hwaiting : s.waiting = job :: rest)
      (hidle : s.running = none) (hentry : s.entry = true) :
      BlindStep s { s with waiting := rest, running := some job }
  | clearPolite {s : State α} {job : α}
      (hentry : s.entry = true) (hrunning : s.running = some job)
      (hstopping : s.stopping = none) :
      BlindStep s { s with
        waiting := [], running := none, stopping := some job,
        dropped := s.dropped ++ s.waiting, entry := false }

inductive BlindReachable : State α → Prop where
  | init (all : List α) : BlindReachable (initial all)
  | step {s s' : State α} : BlindReachable s → BlindStep s s' → BlindReachable s'

/-- The state after: job 1 is still stopping while job 2 runs. -/
def twoLive : State Nat :=
  { waiting := [], running := some 2, stopping := some 1, completed := [],
    dropped := [], enqueued := [1, 2], entry := true }

theorem blind_reaches_two_live : BlindReachable twoLive := by
  let s0 : State Nat := initial [1]
  let s1 : State Nat := { s0 with waiting := [], running := some 1 }
  let s2 : State Nat :=
    { s1 with running := none, stopping := some 1, entry := false }
  let s3 : State Nat :=
    { s2 with waiting := [2], enqueued := [1, 2], entry := true }
  let s4 : State Nat := { s3 with waiting := [], running := some 2 }
  have h0 : BlindReachable s0 := BlindReachable.init [1]
  have h1 : BlindStep s0 s1 := by
    simpa [s1] using
      (BlindStep.start (s := s0) (job := 1) (rest := [])
        (by simp [s0, initial]) (by simp [s0, initial])
        (by simp [s0, initial]))
  have h2 : BlindStep s1 s2 := by
    simpa [s2, s1, s0, initial] using
      (BlindStep.clearPolite (s := s1) (job := 1)
        (by simp [s1, s0, initial]) (by simp [s1])
        (by simp [s1, s0, initial]))
  have h3 : BlindStep s2 s3 := by
    simpa [s3, s2, s1, s0, initial, enqueue] using
      (BlindStep.push (s := s2) (job := 2) (by simp [s2, s1, s0, initial]))
  have h4 : BlindStep s3 s4 := by
    simpa [s4, s3, s2, s1, s0, initial] using
      (BlindStep.start (s := s3) (job := 2) (rest := [])
        (by simp [s3]) (by simp [s3, s2]) (by simp [s3]))
  have h12 : BlindReachable s1 := BlindReachable.step h0 h1
  have h123 : BlindReachable s3 :=
    BlindReachable.step (BlindReachable.step h12 h2) h3
  have h1234 : BlindReachable s4 := BlindReachable.step h123 h4
  change BlindReachable s4
  exact h1234

/-- Removing the guard makes the bound false: this is the mutation check for
`at_most_one_live_process`. -/
theorem blind_breaks_the_bound :
    ¬ (∀ s : State Nat, BlindReachable s → s.live.length ≤ 1) := by
  intro h
  have hlive : twoLive.live.length = 2 := by
    simp [twoLive, State.live]
  have hle := h twoLive blind_reaches_two_live
  rw [hlive] at hle
  omega

end Tuned.AsyncQueue
