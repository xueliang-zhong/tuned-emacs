/-
# Async eshell: the spec

Draft, written before any Lisp.  A worker Emacs runs eshell commands; this
Emacs keeps the prompt, the input, the history and the screen.

## Who does what

* **This Emacs** draws the shell buffer, queues what is typed, holds the
  working directory, and starts external programs itself (`make-process`), so
  a program that reads input (`sudo`, a REPL) gets the keys.
* **The worker**, one per shell, runs eshell's built-ins, aliases, Lisp forms
  and pipelines of them.  A command that acts on the editor (`find-file`,
  `dired`, a change to this Emacs) comes back as a request run here.

The model is this Emacs's side.  Whichever of the two runs a command, what
this Emacs sees is the same: pieces of output, then the end.  Every message
carries the *epoch* of the worker it came from and the number of its command.

## Specification

* E1 own output: output changes only the block of the running command.
* E2 nothing lost: each accepted piece is appended, in arrival order.
* E3 order: commands get their blocks in the order they were typed, each once.
* E4 one at a time: only the running command's block says it is running.
* E5 recover: after `C-c C-c` or a dead worker nothing runs, nothing waits,
  and the directory is kept.
* E6 no ghosts: a message from before that changes nothing, ever after.
* E7 never stuck: when nothing runs, nothing is waiting.

## Decisions to confirm

* `C-c C-c` and a dead worker drop what was typed ahead, so that no command
  runs after one that did not finish (`rm` after a failed `cd`).
* The worker keeps variables and aliases; restarting it loses them.  Only the
  directory and the environment this Emacs holds survive.

## Not in the model

Bytes forwarded to an external program's input, ordering of stdout against
stderr, the drawing itself, and that the worker's eshell means what eshell
means: that last one is for differential tests against real eshell.
-/

namespace Tuned.AsyncEshell

inductive Status | running | ok | interrupted | died
  deriving DecidableEq, Repr

/-- Why a worker's command did not finish. -/
inductive Why | interrupted | died
  deriving DecidableEq, Repr

def Why.status : Why → Status
  | .interrupted => .interrupted
  | .died => .died

/-- One command on the screen: its prompt line and what it printed. -/
structure Block where
  id : Nat
  out : List String
  status : Status
  deriving DecidableEq, Repr

structure State where
  next : Nat                    -- the number of the next command typed
  epoch : Nat                   -- which worker is alive
  cwd : String
  queue : List (Nat × String)   -- typed ahead, not sent
  running : Option Nat
  blocks : List Block
  deriving DecidableEq, Repr

def init (dir : String) : State :=
  { next := 0, epoch := 0, cwd := dir, queue := [], running := none,
    blocks := [] }

/-- The state once command `i`, the head of the queue, is sent. -/
def start (s : State) (i : Nat) (rest : List (Nat × String)) : State :=
  { s with
    running := some i
    queue := rest
    blocks := s.blocks ++ [{ id := i, out := [], status := .running }] }

/-- The state once `c` is typed, before anything is sent. -/
def typed (s : State) (c : String) : State :=
  { s with queue := s.queue ++ [(s.next, c)], next := s.next + 1 }

def mark (id : Option Nat) (status : Status) (b : Block) : Block :=
  if some b.id = id then { b with status := status } else b

/-- The state once the running command `i` ends in `dir`. -/
def finished (s : State) (i : Nat) (dir : String) : State :=
  { s with
    cwd := dir
    running := none
    blocks := s.blocks.map (mark (some i) .ok) }

/-- Send the oldest waiting command when nothing runs. -/
def dispatch (s : State) : State :=
  match s.running, s.queue with
  | none, (i, _) :: rest => start s i rest
  | _, _ => s

inductive Event
  | submit (command : String)
  | output (epoch id : Nat) (piece : String)
  | done (epoch id : Nat) (cwd : String)
  | stop (why : Why)

def current (s : State) (epoch id : Nat) : Bool :=
  epoch == s.epoch && s.running == some id

def append (id : Nat) (piece : String) (b : Block) : Block :=
  if b.id = id then { b with out := b.out ++ [piece] } else b

def step (s : State) : Event → State
  | .submit c => dispatch (typed s c)
  | .output e i piece =>
      if current s e i then { s with blocks := s.blocks.map (append i piece) }
      else s
  | .done e i dir =>
      if current s e i then
        dispatch (finished s i dir)
      else s
  | .stop why =>
      { s with epoch := s.epoch + 1, queue := [], running := none,
               blocks := s.blocks.map (mark s.running why.status) }

def run (s : State) (es : List Event) : State := es.foldl step s

/-! ## E1, E2: output -/

theorem output_appends (s : State) (e i : Nat) (piece : String) (b : Block)
    (now : current s e i = true) (mem : b ∈ s.blocks) (mine : b.id = i) :
    { b with out := b.out ++ [piece] } ∈ (step s (.output e i piece)).blocks := by
  simp only [step, now, ite_true]
  exact List.mem_map.mpr ⟨b, mem, by simp [append, mine]⟩

theorem output_keeps_others (s : State) (e i : Nat) (piece : String)
    (b : Block) (mem : b ∈ s.blocks) (other : b.id ≠ i) :
    b ∈ (step s (.output e i piece)).blocks := by
  simp only [step]
  split
  · exact List.mem_map.mpr ⟨b, mem, by simp [append, other]⟩
  · exact mem

theorem stale_output (s : State) (e i : Nat) (piece : String)
    (old : current s e i = false) : step s (.output e i piece) = s := by
  simp [step, old]

theorem stale_done (s : State) (e i : Nat) (dir : String)
    (old : current s e i = false) : step s (.done e i dir) = s := by
  simp [step, old]

/-! ## E3, E4, E7: the invariant -/

/-- Every command number on the screen or waiting, in order. -/
def ids (s : State) : List Nat := s.blocks.map (·.id) ++ s.queue.map (·.1)

structure Inv (s : State) : Prop where
  sorted : (ids s).Pairwise (· < ·)
  below : ∀ i ∈ ids s, i < s.next
  runs : ∀ b ∈ s.blocks, b.status = .running ↔ s.running = some b.id
  live : s.running = none → s.queue = []

theorem inv_init (dir : String) : Inv (init dir) := by
  constructor <;> simp [init, ids]

/-- `Inv` without `live`: what holds just before `dispatch`. -/
structure Ready (s : State) : Prop where
  sorted : (ids s).Pairwise (· < ·)
  below : ∀ i ∈ ids s, i < s.next
  runs : ∀ b ∈ s.blocks, b.status = .running ↔ s.running = some b.id

theorem inv_dispatch (s : State) (h : Ready s) : Inv (dispatch s) := by
  unfold dispatch
  split
  · rename_i i c rest idle waiting
    have same : ids (start s i rest) = ids s := by
      simp [ids, start, waiting]
    refine ⟨same ▸ h.sorted, same ▸ h.below, ?_, by simp [start]⟩
    intro b mem
    show b.status = .running ↔ some i = some b.id
    rcases List.mem_append.mp mem with old | new
    · have notRunning : b.status ≠ .running := by
        intro r
        have := (h.runs b old).mp r
        rw [idle] at this
        cases this
      have different : b.id < i := by
        have sorted := h.sorted
        rw [ids, waiting] at sorted
        exact (List.pairwise_append.mp sorted).2.2 b.id
          (List.mem_map.mpr ⟨b, old, rfl⟩) i (by simp)
      constructor
      · intro r; exact absurd r notRunning
      · intro r; simp at r; omega
    · simp at new
      subst new
      simp
  · rename_i no
    refine ⟨h.sorted, h.below, h.runs, ?_⟩
    intro idle
    cases q : s.queue with
    | nil => rfl
    | cons head rest => exact absurd q (no head.1 head.2 rest idle)

theorem ids_map (s : State) (f : Block → Block) (keeps : ∀ b, (f b).id = b.id) :
    (s.blocks.map f).map (·.id) = s.blocks.map (·.id) := by
  rw [List.map_map]
  exact List.map_congr_left fun b _ => keeps b

theorem append_id (i : Nat) (piece : String) (b : Block) :
    (append i piece b).id = b.id := by unfold append; split <;> rfl

theorem mark_id (i : Option Nat) (st : Status) (b : Block) :
    (mark i st b).id = b.id := by unfold mark; split <;> rfl

theorem inv_step (s : State) (ev : Event) (h : Inv s) : Inv (step s ev) := by
  cases ev with
  | submit c =>
      apply inv_dispatch
      have more : ids (typed s c) = ids s ++ [s.next] := by
        simp [ids, typed]
      refine ⟨?_, ?_, h.runs⟩
      · rw [more, List.pairwise_append]
        exact ⟨h.sorted, by simp, fun a am b bm => by
          simp at bm; subst bm; exact h.below a am⟩
      · intro i mem
        rw [more] at mem
        rcases List.mem_append.mp mem with old | new
        · exact Nat.lt_succ_of_lt (h.below i old)
        · simp at new; subst new; exact Nat.lt_succ_self _
  | output e i piece =>
      simp only [step]
      split
      · have same : ids { s with blocks := s.blocks.map (append i piece) } =
            ids s := by
          simp only [ids]
          rw [ids_map s _ (append_id i piece)]
        refine ⟨same ▸ h.sorted, same ▸ h.below, ?_, h.live⟩
        intro b mem
        obtain ⟨v, vm, rfl⟩ := List.mem_map.mp mem
        have st : (append i piece v).status = v.status := by
          unfold append; split <;> rfl
        rw [st, append_id]
        exact h.runs v vm
      · exact h
  | done e i dir =>
      simp only [step]
      split
      · rename_i now
        apply inv_dispatch
        have running : s.running = some i := by
          simp [current] at now; exact now.2
        have same : ids (finished s i dir) = ids s := by
          simp only [ids, finished]
          rw [ids_map s _ (mark_id (some i) .ok)]
        refine ⟨same ▸ h.sorted, same ▸ h.below, ?_⟩
        intro b mem
        show b.status = .running ↔ none = some b.id
        obtain ⟨v, vm, rfl⟩ := List.mem_map.mp mem
        constructor
        · intro r
          unfold mark at r
          split at r
          · cases r
          · rename_i ne
            have := (h.runs v vm).mp r
            rw [running] at this
            exact absurd (by rw [← this] : some v.id = some i) ne
        · intro r; cases r
      · exact h
  | stop why =>
      have same : ids (step s (.stop why)) = s.blocks.map (·.id) := by
        simp only [step, ids, List.map_nil, List.append_nil]
        rw [ids_map s _ (mark_id s.running why.status)]
      have part : (s.blocks.map (·.id)).Pairwise (· < ·) :=
        (List.pairwise_append.mp h.sorted).1
      refine ⟨same ▸ part, ?_, ?_, fun _ => rfl⟩
      · intro i mem
        rw [same] at mem
        exact h.below i (List.mem_append_left _ mem)
      · intro b mem
        obtain ⟨v, vm, rfl⟩ := List.mem_map.mp mem
        constructor
        · intro r
          unfold mark at r
          split at r
          · cases why <;> cases r
          · rename_i ne
            exact absurd ((h.runs v vm).mp r).symm ne
        · intro r; cases r

/-- **The contract**: whatever arrives in whatever order, commands keep their
typed order, each has one block, at most the running one says so, and nothing
waits while nothing runs. -/
theorem inv_run (s : State) (es : List Event) (h : Inv s) : Inv (run s es) := by
  induction es generalizing s with
  | nil => exact h
  | cons e rest ih => exact ih _ (inv_step s e h)

/-! ## E5, E6: after an interrupt or a dead worker -/

theorem stop_recovers (s : State) (why : Why) :
    (step s (.stop why)).running = none ∧ (step s (.stop why)).queue = [] ∧
      (step s (.stop why)).cwd = s.cwd ∧ s.epoch < (step s (.stop why)).epoch :=
  ⟨rfl, rfl, rfl, Nat.lt_succ_self _⟩

theorem dispatch_epoch (s : State) : (dispatch s).epoch = s.epoch := by
  unfold dispatch; split <;> rfl

theorem epoch_grows (s : State) (es : List Event) :
    s.epoch ≤ (run s es).epoch := by
  induction es generalizing s with
  | nil => exact Nat.le_refl _
  | cons e rest ih =>
      refine Nat.le_trans ?_ (ih (step s e))
      cases e <;> simp only [step]
      · rw [dispatch_epoch]; exact Nat.le_refl _
      · split <;> exact Nat.le_refl _
      · split
        · rw [dispatch_epoch]; exact Nat.le_refl _
        · exact Nat.le_refl _
      · exact Nat.le_succ _

/-- A message of the stopped worker changes nothing, however much later. -/
theorem no_ghosts (s : State) (why : Why) (es : List Event) (i : Nat)
    (piece : String) (dir : String) :
    let later := run (step s (.stop why)) es
    step later (.output s.epoch i piece) = later ∧
      step later (.done s.epoch i dir) = later := by
  intro later
  have newer : s.epoch < later.epoch :=
    Nat.lt_of_lt_of_le (stop_recovers s why).2.2.2 (epoch_grows _ es)
  have old : current later s.epoch i = false := by
    simp [current]
    intro same; omega
  exact ⟨stale_output later _ i piece old, stale_done later _ i dir old⟩

/-! ## Witnesses -/

/-- Typed ahead, two commands run in turn, each with its own output. -/
theorem two_commands :
    (run (init "/") [.submit "a", .submit "b", .output 0 0 "A",
        .done 0 0 "/x", .output 0 1 "B", .done 0 1 "/x"]).blocks =
      [{ id := 0, out := ["A"], status := .ok },
       { id := 1, out := ["B"], status := .ok }] := by decide

/-- `C-c C-c` drops what was typed ahead, and the late output is ignored. -/
theorem interrupted_then_late :
    run (init "/") [.submit "sleep", .submit "rm", .stop .interrupted,
        .output 0 0 "late"] =
      { next := 2, epoch := 1, cwd := "/", queue := [], running := none,
        blocks := [{ id := 0, out := [], status := .interrupted }] } := by decide

end Tuned.AsyncEshell
