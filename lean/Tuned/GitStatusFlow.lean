/-
# The Git status buffer under any order of events

Loads, queued writes, the loader's label and which buffer shows which
repository.  Where the Lisp was wrong, the old rule and its counterexample are
kept beside the new one.
-/

namespace Tuned.GitStatusFlow

/-! ## A status is four Git reads: `tuned-git-status--load` -/

namespace Load

structure State where
  next : Nat
  /-- The newest load, whose reads are still wanted. -/
  current : Nat
  /-- How many of its four reads have answered. -/
  got : Nat
  /-- The loads that reached the screen, newest first. -/
  rendered : List Nat

def start : State := ⟨1, 0, 4, []⟩

inductive Event where
  /-- a new load, which cancels the reads of the one before -/
  | load
  /-- one read of load `n` answers; a cancelled read may still try -/
  | answer (n : Nat)

def step (s : State) : Event → State
  | .load => { s with next := s.next + 1, current := s.next, got := 0 }
  | .answer n =>
      if n = s.current ∧ s.got < 4 then
        { s with got := s.got + 1,
                 rendered := if s.got + 1 = 4 then n :: s.rendered
                             else s.rendered }
      else s

def Good (s : State) : Prop :=
  s.current < s.next ∧ s.rendered.Pairwise (· > ·) ∧
  (∀ r ∈ s.rendered, r ≤ s.current) ∧ (s.got < 4 → ∀ r ∈ s.rendered, r < s.current)

theorem step_good (s : State) (e : Event) (h : Good s) : Good (step s e) := by
  obtain ⟨hlt, sorted, below, strict⟩ := h
  cases e with
  | load =>
      refine ⟨Nat.lt_succ_self _, sorted, ?_, ?_⟩
      · intro r hr
        exact Nat.le_of_lt (Nat.lt_of_le_of_lt (below r hr) hlt)
      · intro _ r hr
        exact Nat.lt_of_le_of_lt (below r hr) hlt
  | answer n =>
      simp only [step]
      split
      · rename_i hn
        obtain ⟨rfl, hgot⟩ := hn
        have old := strict hgot
        by_cases hfull : s.got + 1 = 4
        · simp only [hfull, ite_true]
          refine ⟨hlt, List.pairwise_cons.mpr ⟨old, sorted⟩, ?_,
            fun h => absurd h (by simp)⟩
          intro r hr
          rcases List.mem_cons.mp hr with rfl | hr
          · exact Nat.le_refl _
          · exact below r hr
        · simp only [hfull, ite_false]
          exact ⟨hlt, sorted, below, fun _ => old⟩
      · exact ⟨hlt, sorted, below, strict⟩

/-- **The screen never goes back**: in any order of loads and answers, each
render is of a newer load than the one before. -/
theorem renders_only_move_forward (events : List Event) :
    (events.foldl step start).rendered.Pairwise (· > ·) := by
  have key : ∀ (es : List Event) s, Good s → Good (es.foldl step s) := by
    intro es
    induction es with
    | nil => intro s h; exact h
    | cons e rest ih => intro s h; exact ih _ (step_good s e h)
  exact (key events start (by simp [Good, start])).2.1

end Load

/-! ## Writes, refreshes and the loader's label, for a status on screen -/

namespace Label

inductive Label where
  | off | queue | refreshing
deriving DecidableEq, Repr

structure State where
  /-- Writes queued or running. -/
  writes : Nat
  /-- Writes finished so far. -/
  done : Nat
  /-- The load in flight, as the number of writes it can have seen. -/
  loading : Option Nat
  /-- What the screen shows, the same way. -/
  view : Nat
  label : Label
deriving DecidableEq, Repr

def start : State := ⟨0, 0, none, 0, .off⟩

inductive Event where
  /-- `tuned-git-status--enqueue` -/
  | write
  /-- a write ends; the last one drains the queue, which refreshes -/
  | writeDone
  /-- `g`, or the watcher -/
  | refresh
  /-- the newest load reaches the screen -/
  | render
deriving DecidableEq, Repr

def load (s : State) : State :=
  { s with loading := some s.done, label := .refreshing }

/-- `relabel` says whether a render gives a busy queue its label back. -/
def step (relabel : Bool) (s : State) : Event → State
  | .write => { s with writes := s.writes + 1, label := .queue }
  | .writeDone =>
      match s.writes with
      | 0 => s
      | 1 => load { s with writes := 0, done := s.done + 1 }
      | n + 2 => { s with writes := n + 1, done := s.done + 1 }
  | .refresh => load s
  | .render =>
      match s.loading with
      | none => s
      | some seen =>
          { s with loading := none, view := seen,
                   label := if s.writes = 0 then .off
                            else if relabel then .queue else s.label }

def run (relabel : Bool) (events : List Event) : State :=
  events.foldl (step relabel) start

/-- With nothing loading, the label tells the truth about the queue; with
nothing left to write, the screen is or is about to be up to date. -/
def Good (s : State) : Prop :=
  (s.loading = none → s.label = if s.writes = 0 then .off else .queue) ∧
  (s.writes = 0 → s.loading = some s.done ∨ (s.loading = none ∧ s.view = s.done))

theorem step_good (s : State) (e : Event) (h : Good s) : Good (step true s e) := by
  obtain ⟨writes, done, loading, view, label⟩ := s
  obtain ⟨hl, hv⟩ := h
  cases e with
  | write => exact ⟨fun h => by simp [step], fun h => by simp [step] at h⟩
  | writeDone =>
      match writes with
      | 0 => exact ⟨hl, hv⟩
      | 1 => exact ⟨fun h => by simp [step, load] at h,
                    fun _ => Or.inl (by simp [step, load])⟩
      | n + 2 =>
          refine ⟨fun h => ?_, fun h => by simp [step] at h⟩
          simp only [step] at h ⊢
          have := hl h
          simpa using this
  | refresh =>
      exact ⟨fun h => by simp [step, load] at h,
             fun _ => Or.inl (by simp [step, load])⟩
  | render =>
      cases loading with
      | none => exact ⟨hl, hv⟩
      | some seen =>
          refine ⟨fun _ => by simp [step], fun h => ?_⟩
          simp only [step] at h ⊢
          rcases hv h with e | ⟨e, _⟩
          · injection e with e
            exact Or.inr ⟨trivial, e⟩
          · simp at e

theorem run_good (events : List Event) : Good (run true events) := by
  have key : ∀ (es : List Event) s, Good s → Good (es.foldl (step true) s) := by
    intro es
    induction es with
    | nil => intro s h; exact h
    | cons e rest ih => intro s h; exact ih _ (step_good s e h)
  exact key events start (by simp [Good, start])

/-- **Once all is quiet**, after any order of writes, refreshes and renders,
the screen has seen every write and no loader is left. -/
theorem quiet_means_current (events : List Event)
    (hw : (run true events).writes = 0) (hl : (run true events).loading = none) :
    (run true events).view = (run true events).done ∧
      (run true events).label = .off := by
  obtain ⟨label, view⟩ := run_good events
  refine ⟨?_, by simpa [hw] using label hl⟩
  rcases view hw with e | ⟨_, e⟩
  · rw [hl] at e; cases e
  · exact e

/-- **While writes run and nothing loads, the label names the queue.** -/
theorem busy_queue_keeps_its_label (events : List Event)
    (hw : 0 < (run true events).writes) (hl : (run true events).loading = none) :
    (run true events).label = .queue := by
  have := (run_good events).1 hl
  simpa [Nat.ne_of_gt hw] using this

/-- As it was: a refresh during a write left "Refreshing" behind. -/
theorem old_refresh_keeps_the_wrong_label :
    let s := run false [.write, .refresh, .render]
    s.writes = 1 ∧ s.loading = none ∧ s.label = .refreshing := by decide

end Label

/-! ## Which buffer shows which repository -/

namespace Buffers

structure Buffer where
  /-- The repository the buffer shows. -/
  root : Nat
  /-- The repository whose files it watches, set once. -/
  watch : Nat
deriving DecidableEq, Repr

/-- As it was: one buffer for a directory name, so two repositories of the
same name took turns in it. -/
def oldOpen (b : Option Buffer) (root : Nat) : Option Buffer :=
  match b with
  | none => some ⟨root, root⟩
  | some b => some { b with root := root }

theorem old_watches_the_other_repository :
    [1, 2].foldl oldOpen none = some ⟨2, 1⟩ := by decide

/-- A buffer of its own for each repository. -/
def openRepo (buffers : List Buffer) (root : Nat) : List Buffer :=
  if buffers.any (fun b => b.root == root) then buffers
  else ⟨root, root⟩ :: buffers

theorem openRepo_keeps (buffers : List Buffer) (root : Nat)
    (h : (∀ b ∈ buffers, b.watch = b.root) ∧ (buffers.map (·.root)).Nodup) :
    (∀ b ∈ openRepo buffers root, b.watch = b.root) ∧
      ((openRepo buffers root).map (·.root)).Nodup := by
  unfold openRepo
  split
  · exact h
  · rename_i hnew
    refine ⟨?_, ?_⟩
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · rfl
      · exact h.1 b hb
    · simp only [List.map_cons, List.nodup_cons]
      refine ⟨?_, h.2⟩
      intro hm
      obtain ⟨b, hb, e⟩ := List.mem_map.mp hm
      exact hnew (List.any_eq_true.mpr ⟨b, hb, by simp [e]⟩)

/-- **Every status buffer watches what it shows**, one buffer a repository,
after opening repositories in any order. -/
theorem every_buffer_watches_its_own (roots : List Nat) :
    (∀ b ∈ roots.foldl openRepo [], b.watch = b.root) ∧
      ((roots.foldl openRepo []).map (·.root)).Nodup := by
  have key : ∀ (rs : List Nat) (bs : List Buffer),
      (∀ b ∈ bs, b.watch = b.root) ∧ (bs.map (·.root)).Nodup →
      (∀ b ∈ rs.foldl openRepo bs, b.watch = b.root) ∧
        ((rs.foldl openRepo bs).map (·.root)).Nodup := by
    intro rs
    induction rs with
    | nil => intro bs h; exact h
    | cons r rest ih => intro bs h; exact ih _ (openRepo_keeps bs r h)
  exact key roots [] ⟨by simp, by simp⟩

end Buffers
end Tuned.GitStatusFlow
