/-
# `tuned-org-indent-add-properties`: grouping lines into runs

The pass of `lisp/tuned-org-indent.el` gives each line a pair of strings
(`line-prefix`, `wrap-prefix`).  Instead of one `add-text-properties` call per
line it keeps the start of the current *run* and the pair of that run, and
flushes the run when a line has a different pair:

```elisp
(unless (and run-beg (eq line run-line) (eq wrap run-wrap))
  (flush bol)
  (setq run-beg bol run-line line run-wrap wrap))
...
(flush (point))                  ; at the end, and before an interrupt
```

Whatever the pairs are, the runs must cover every line exactly once, in
order, each with the pair its lines were given, and no run may be empty.  The
model abstracts a pair to a key (`eq` on the cached strings) and the buffer
to the list of keys of its lines.  The properties proved:

* the runs, expanded back to one key per line, are the input: no line is lost,
  duplicated or reordered, and every line keeps its key;
* every run holds at least one line, so no call has an empty range;
* there are at most as many runs (calls) as lines;
* a pass interrupted at a line boundary and resumed (the slice of the idle
  agent) covers the same lines: the runs of the two halves expand to the
  whole.
-/

set_option linter.unusedSectionVars false

namespace Tuned.OrgIndentRuns

variable {α : Type} [DecidableEq α]

/-- The open run (key and length) and the closed runs, newest first. -/
structure State (α : Type) where
  cur : Option (α × Nat)
  done : List (α × Nat)

/-- No line seen yet. -/
def State.init : State α := ⟨none, []⟩

/-- One line with key `k`: extend the open run, or close it and open a new one. -/
def step (s : State α) (k : α) : State α :=
  match s.cur with
  | none => { s with cur := some (k, 1) }
  | some (c, n) =>
      if k = c then { s with cur := some (c, n + 1) }
      else ⟨some (k, 1), (c, n) :: s.done⟩

/-- The final `flush`: close the open run. -/
def finish (s : State α) : List (α × Nat) := s.done.reverse ++ s.cur.toList

/-- The runs of a list of line keys. -/
def runs (keys : List α) : List (α × Nat) :=
  finish (keys.foldl step State.init)

/-- A run list read back as one key per line. -/
def expand : List (α × Nat) → List α
  | [] => []
  | (k, n) :: rest => List.replicate n k ++ expand rest

theorem expand_append (a b : List (α × Nat)) :
    expand (a ++ b) = expand a ++ expand b := by
  induction a with
  | nil => simp [expand]
  | cons r rest ih =>
      obtain ⟨k, n⟩ := r
      simp [expand, ih, List.append_assoc]

/-- One more line adds exactly that line at the end. -/
theorem expand_step (s : State α) (k : α) :
    expand (finish (step s k)) = expand (finish s) ++ [k] := by
  obtain ⟨cur, done⟩ := s
  cases cur with
  | none =>
      simp [step, finish, expand_append, expand]
  | some r =>
      obtain ⟨c, n⟩ := r
      by_cases h : k = c
      · subst h
        simp [step, finish, expand_append, expand, List.replicate_succ']
      · simp [step, finish, expand_append, expand, h]

theorem expand_foldl (keys : List α) :
    ∀ s : State α, expand (finish (keys.foldl step s)) = expand (finish s) ++ keys := by
  induction keys with
  | nil => intro s; simp
  | cons k rest ih =>
      intro s
      simp only [List.foldl_cons]
      rw [ih, expand_step, List.append_assoc]
      rfl

/-- **No line is lost, duplicated or reordered, and each keeps its key.** -/
theorem runs_expand (keys : List α) : expand (runs keys) = keys := by
  unfold runs
  rw [expand_foldl]
  simp [State.init, finish, expand]

/-! ## No empty run -/

/-- Every run, closed or open, has at least one line. -/
def Positive (s : State α) : Prop :=
  (∀ r ∈ s.done, 0 < r.2) ∧ (∀ r ∈ s.cur, 0 < r.2)

theorem positive_init : Positive (State.init : State α) := by
  simp [Positive, State.init]

theorem positive_step (s : State α) (k : α) (h : Positive s) : Positive (step s k) := by
  obtain ⟨cur, done⟩ := s
  obtain ⟨hd, hc⟩ := h
  cases cur with
  | none =>
      simp only [step, Positive]
      refine ⟨hd, ?_⟩
      intro r hr
      simp at hr
      subst hr
      omega
  | some r =>
      obtain ⟨c, n⟩ := r
      have hn : 0 < n := hc (c, n) (by simp)
      by_cases hk : k = c
      · subst hk
        simp only [step, ite_true, Positive]
        refine ⟨hd, ?_⟩
        intro r hr
        simp at hr
        subst hr
        omega
      · simp only [step, hk, ite_false, Positive]
        refine ⟨?_, ?_⟩
        · intro r hr
          simp at hr
          rcases hr with hr | hr
          · subst hr; exact hn
          · exact hd r hr
        · intro r hr
          simp at hr
          subst hr
          omega

theorem positive_foldl (keys : List α) :
    ∀ s : State α, Positive s → Positive (keys.foldl step s) := by
  induction keys with
  | nil => intro s h; simpa using h
  | cons k rest ih =>
      intro s h
      exact ih _ (positive_step s k h)

/-- Every run of the pass holds at least one line: no `add-text-properties`
call gets an empty range. -/
theorem runs_nonempty (keys : List α) : ∀ r ∈ runs keys, 0 < r.2 := by
  intro r hr
  have h := positive_foldl keys State.init positive_init
  simp only [runs, finish, List.mem_append, List.mem_reverse] at hr
  rcases hr with hr | hr
  · exact h.1 r hr
  · exact h.2 r (by simpa using hr)

/-! ## Counting -/

theorem length_expand (rs : List (α × Nat)) :
    (expand rs).length = (rs.map (·.2)).sum := by
  induction rs with
  | nil => simp [expand]
  | cons r rest ih =>
      obtain ⟨k, n⟩ := r
      simp [expand, ih]

theorem length_le_sum (rs : List (α × Nat)) (h : ∀ r ∈ rs, 0 < r.2) :
    rs.length ≤ (rs.map (·.2)).sum := by
  induction rs with
  | nil => simp
  | cons r rest ih =>
      have hr := h r (by simp)
      have := ih (fun x hx => h x (by simp [hx]))
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      omega

/-- There are never more calls than lines. -/
theorem runs_length_le (keys : List α) : (runs keys).length ≤ keys.length := by
  have h1 := length_le_sum (runs keys) (runs_nonempty keys)
  have h2 := length_expand (runs keys)
  rw [runs_expand] at h2
  omega

/-! ## Interrupt and resume -/

/-- The runs of two slices, flushed at the boundary, expand to the same lines
as one pass over both: an interrupt between lines loses nothing. -/
theorem slices_cover (a b : List α) :
    expand (runs a ++ runs b) = a ++ b := by
  rw [expand_append, runs_expand, runs_expand]

end Tuned.OrgIndentRuns
