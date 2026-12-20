/-
# The loader of the background jobs of Lean

The Lisp is `tuned-lean--jobs-begin`, `tuned-lean--jobs-finish` and
`tuned-lean--spinning-among` in `../../lisp/tuned-lean.el`.  The window of
F8 reads a file, `K` has the documentation table written and the online
manual's index fetched: each is a job of the buffer that asked, and the
mode line of that buffer shows the loader of `tuned-spinner` for as long as
the buffer has one.

## Goals

* L1 A job that begins makes its buffer's loader run, and begins once: the
  same job begun again changes nothing.
* L2 The loader stops with the last job of its buffer, and not before: while
  another job of the buffer runs, it runs.
* L3 A job of one buffer never starts or stops the loader of another.
* L4 Only buffers that asked have a loader, so a buffer with no job has none.
-/

namespace Tuned.LeanSpin

/-- A buffer and the kind of job. -/
abbrev Job := Nat × Nat

/-- The jobs that run, newest first. -/
def begin (jobs : List Job) (j : Job) : List Job := j :: jobs.filter (· ≠ j)

def finish (jobs : List Job) (j : Job) : List Job := jobs.filter (· ≠ j)

/-- Of the buffers `requested`, those with a job, in order. -/
def spinningAmong (busy requested : List Nat) : List Nat :=
  requested.filter (busy.contains ·)

def busy (jobs : List Job) : List Nat := jobs.map (·.1)

/-- Whether buffer `b` has its loader on. -/
def spinning (jobs : List Job) (b : Nat) : Bool := (busy jobs).contains b

theorem mem_spinningAmong (busy requested : List Nat) (b : Nat) :
    b ∈ spinningAmong busy requested ↔ b ∈ requested ∧ b ∈ busy := by
  simp [spinningAmong]

/-- What the Lisp asks, of the one buffer, is whether it has a job. -/
theorem spinning_iff_among (jobs : List Job) (b : Nat) :
    spinning jobs b = true ↔ b ∈ spinningAmong (busy jobs) [b] := by
  simp [mem_spinningAmong, spinning]

theorem spinning_iff (jobs : List Job) (b : Nat) :
    spinning jobs b = true ↔ ∃ j ∈ jobs, j.1 = b := by
  simp [spinning, busy, List.mem_map]

/-- L1. -/
theorem begin_spins (jobs : List Job) (j : Job) :
    spinning (begin jobs j) j.1 = true :=
  (spinning_iff _ _).mpr ⟨j, by simp [begin], rfl⟩

/-- L1: begun again, a job changes nothing. -/
theorem begin_idempotent (jobs : List Job) (j : Job) :
    begin (begin jobs j) j = begin jobs j := by
  simp [begin]

/-- L2: the loader stops with the last job of its buffer. -/
theorem finish_stops_the_last (jobs : List Job) (j : Job)
    (only : ∀ k ∈ jobs, k.1 = j.1 → k = j) :
    spinning (finish jobs j) j.1 = false := by
  cases h : spinning (finish jobs j) j.1 with
  | false => rfl
  | true =>
    obtain ⟨k, hk, e⟩ := (spinning_iff _ _).mp h
    simp only [finish, List.mem_filter, decide_eq_true_eq] at hk
    exact absurd (only k hk.1 e) hk.2

/-- L2: and not before. -/
theorem finish_keeps_the_others (jobs : List Job) (j k : Job) (hk : k ∈ jobs)
    (ne : k ≠ j) (same : k.1 = j.1) : spinning (finish jobs j) j.1 = true :=
  (spinning_iff _ _).mpr ⟨k, by simp [finish, hk, ne], same⟩

/-- L3: another buffer's loader is not touched. -/
theorem finish_other_buffer (jobs : List Job) (j : Job) (b : Nat)
    (h : b ≠ j.1) : spinning (finish jobs j) b = spinning jobs b := by
  apply Bool.eq_iff_iff.mpr
  rw [spinning_iff, spinning_iff]
  constructor
  · rintro ⟨k, hk, e⟩
    simp only [finish, List.mem_filter] at hk
    exact ⟨k, hk.1, e⟩
  · rintro ⟨k, hk, e⟩
    have : k ≠ j := fun hkj => h (by rw [← e, hkj])
    exact ⟨k, by simp [finish, hk, this], e⟩

theorem begin_other_buffer (jobs : List Job) (j : Job) (b : Nat)
    (h : b ≠ j.1) : spinning (begin jobs j) b = spinning jobs b := by
  apply Bool.eq_iff_iff.mpr
  rw [spinning_iff, spinning_iff]
  constructor
  · rintro ⟨k, hk, e⟩
    simp only [begin, List.mem_cons, List.mem_filter] at hk
    rcases hk with rfl | hk
    · exact absurd e.symm h
    · exact ⟨k, hk.1, e⟩
  · rintro ⟨k, hk, e⟩
    have : k ≠ j := fun hkj => h (by rw [← e, hkj])
    exact ⟨k, by simp [begin, hk, this], e⟩

/-- L4: a buffer with no job has no loader. -/
theorem idle_does_not_spin (jobs : List Job) (b : Nat)
    (h : ∀ j ∈ jobs, j.1 ≠ b) : spinning jobs b = false := by
  cases h' : spinning jobs b with
  | false => rfl
  | true =>
    obtain ⟨j, hj, e⟩ := (spinning_iff _ _).mp h'
    exact absurd e (h j hj)

end Tuned.LeanSpin
