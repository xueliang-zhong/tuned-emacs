import Tuned.AsyncQueue

/-!
# Executable queue model for the differential check

This file is not part of the proof library.  It runs the same state machine
as `Tuned.AsyncQueue` with a fixed, deterministic scheduler, so an ERT test
can feed the same random operation trace to Lean and to the real
`tuned-async` queue and compare the observations.

Trace format: one trace per line, tokens separated by spaces.

* `pN` — push job `N`, which stays running until a finish/clear
* `qN` — push job `N`, which calls `DONE` synchronously and returns no process
* `f`  — finish the running job normally
* `c`  — abortive clear
* `k`  — polite clear
* `s`  — the politely stopped process has gone

The queue loop is not an operation: `pump` starts the head of the waiting
list when idle, or drains an empty entry, exactly as
`tuned-async--queue-start` does after every operation.  A synchronous job
starts and completes in the same pass of the loop, so the next job may start
before `pump` returns.
-/

namespace Tuned.AsyncQueue

/-- An executable job: the id observed by the test, and whether the job calls
`DONE` synchronously (no process) or leaves a process running. -/
structure Job where
  id : Nat
  sync : Bool
  deriving DecidableEq, Repr

structure Machine where
  state : State Job
  drains : Nat
  deriving Repr

def Machine.ofList (all : List Job) : Machine :=
  { state := { initial all with entry := !all.isEmpty }, drains := 0 }

/-- Run one queue-loop pass.  A synchronous job is started and completed in
the same pass, then the loop tries again. -/
def pumpFuel : Nat → State Job → State Job × Bool
  | 0, s => (s, false)
  | n + 1, s =>
      if s.entry = true ∧ s.running = none ∧ s.stopping = none then
        match s.waiting with
        | [] => ({ s with entry := false }, true)
        | job :: rest =>
            let started : State Job :=
              { s with waiting := rest, running := some job }
            if job.sync then
              let completed : State Job :=
                { started with running := none,
                               completed := started.completed ++ [job] }
              pumpFuel n completed
            else (started, false)
      else (s, false)

/-- The waiting list shrinks by one per synchronous job and a drain empties
the entry, so `waiting.length + 1` passes are enough. -/
def pumpState (s : State Job) : State Job × Bool :=
  pumpFuel (s.waiting.length + 1) s

def pump (m : Machine) : Machine :=
  let (s', drained) := pumpState m.state
  { state := s', drains := m.drains + (if drained then 1 else 0) }

@[simp] theorem pump_state (m : Machine) :
    (pump m).state = (pumpState m.state).1 := rfl

/-- Every pass of the executable loop is one or two `Step`s. -/
theorem pumpFuel_reachable (n : Nat) {s : State Job} (h : Reachable s) :
    Reachable (pumpFuel n s).1 := by
  induction n generalizing s with
  | zero => exact h
  | succ n ih =>
      unfold pumpFuel
      split
      · rename_i hidle
        obtain ⟨hentry, hrunning, hstopping⟩ := hidle
        split
        · rename_i hwait
          exact Reachable.step h (Step.drain hwait hrunning hstopping hentry)
        · rename_i job rest hwait
          have hstart : Reachable { s with waiting := rest, running := some job } :=
            Reachable.step h (Step.start hwait hrunning hstopping hentry)
          split
          · rename_i hsync
            have hcomplete : Reachable { s with
                waiting := rest, running := none,
                completed := s.completed ++ [job] } := by
              simpa using
                (Reachable.step hstart
                  (Step.complete (s := { s with waiting := rest, running := some job })
                    (job := job) rfl))
            exact ih hcomplete
          · exact hstart
      · exact h

theorem pumpState_reachable {s : State Job} (h : Reachable s) :
    Reachable (pumpState s).1 :=
  pumpFuel_reachable (s.waiting.length + 1) h

def clearState (s : State Job) : State Job :=
  { s with
    waiting := [], running := none,
    completed := s.completed ++ s.running.toList,
    dropped := s.dropped ++ s.waiting,
    entry := false }

def clearNow (m : Machine) : Machine :=
  { state := clearState m.state, drains := m.drains + 1 }

inductive Op where
  | push (j : Nat)
  | pushSync (j : Nat)
  | finish
  | clear
  | clearPolite
  | stop
  deriving Repr

def runOp : Op → Machine → Machine
  | .push j, m =>
      if j ∈ m.state.enqueued.map Job.id then m
      else pump { state := enqueue m.state { id := j, sync := false },
                  drains := m.drains }
  | .pushSync j, m =>
      if j ∈ m.state.enqueued.map Job.id then m
      else pump { state := enqueue m.state { id := j, sync := true },
                  drains := m.drains }
  | .finish, m =>
      match m.state.running with
      | some job =>
          pump { state := { m.state with
                     running := none,
                     completed := m.state.completed ++ [job] },
                 drains := m.drains }
      | none => m
  | .clear, m =>
      if m.state.entry then pump (clearNow m) else m
  | .clearPolite, m =>
      let s := m.state
      if s.entry then
        match s.running with
        | some job =>
            if s.stopping.isNone then
              { state := { s with
                  waiting := [], running := none, stopping := some job,
                  dropped := s.dropped ++ s.waiting, entry := false },
                drains := m.drains }
            else m
        | none => pump (clearNow m)
      else m
  | .stop, m =>
      match m.state.stopping with
      | some job =>
          pump { state := { m.state with
                     stopping := none,
                     completed := m.state.completed ++ [job] },
                 drains := m.drains + 1 }
      | none => m

/-- Every executable operation lands in a state reachable in the proof model.
The differential check therefore compares the Lisp with the same state
machine the theorems are about, not with a second implementation. -/
theorem runOp_reachable {m : Machine} (h : Reachable m.state) (op : Op) :
    Reachable (runOp op m).state := by
  cases op with
  | push j =>
      by_cases hmem : j ∈ m.state.enqueued.map Job.id
      · simpa [runOp, hmem] using h
      · have hfresh : ({ id := j, sync := false } : Job) ∉ m.state.enqueued := by
          intro hmem'
          exact hmem (List.mem_map_of_mem (f := Job.id) hmem')
        have hpush : Reachable (enqueue m.state { id := j, sync := false }) :=
          Reachable.step h (Step.push _ hfresh)
        simpa [runOp, hmem] using pumpState_reachable hpush
  | pushSync j =>
      by_cases hmem : j ∈ m.state.enqueued.map Job.id
      · simpa [runOp, hmem] using h
      · have hfresh : ({ id := j, sync := true } : Job) ∉ m.state.enqueued := by
          intro hmem'
          exact hmem (List.mem_map_of_mem (f := Job.id) hmem')
        have hpush : Reachable (enqueue m.state { id := j, sync := true }) :=
          Reachable.step h (Step.push _ hfresh)
        simpa [runOp, hmem] using pumpState_reachable hpush
  | finish =>
      cases hr : m.state.running with
      | none => simpa [runOp, hr] using h
      | some job =>
          have hcomplete : Reachable { m.state with
              running := none,
              completed := m.state.completed ++ [job] } :=
            Reachable.step h (Step.complete hr)
          simpa [runOp, hr] using pumpState_reachable hcomplete
  | clear =>
      by_cases hentry : m.state.entry
      · have hclear : Reachable (clearState m.state) :=
          Reachable.step h (Step.clear hentry)
        simpa [runOp, hentry, clearNow] using pumpState_reachable hclear
      · simpa [runOp, hentry] using h
  | clearPolite =>
      by_cases hentry : m.state.entry
      · cases hr : m.state.running with
        | none =>
            have hclear : Reachable (clearState m.state) :=
              Reachable.step h (Step.clear hentry)
            simpa [runOp, hentry, hr, clearNow] using
              pumpState_reachable hclear
        | some job =>
            cases hs : m.state.stopping with
            | none =>
                have hpolite : Reachable { m.state with
                    waiting := [], running := none, stopping := some job,
                    dropped := m.state.dropped ++ m.state.waiting,
                    entry := false } :=
                  Reachable.step h (Step.clearPolite hentry hr)
                simpa [runOp, hentry, hr, hs] using hpolite
            | some k => simpa [runOp, hentry, hr, hs] using h
      · simpa [runOp, hentry] using h
  | stop =>
      cases hs : m.state.stopping with
      | none => simpa [runOp, hs] using h
      | some job =>
          have hstop : Reachable { m.state with
              stopping := none,
              completed := m.state.completed ++ [job] } :=
            Reachable.step h (Step.stop hs)
          simpa [runOp, hs] using pumpState_reachable hstop

def renderJobs (l : List Job) : String :=
  if l.isEmpty then "-" else String.intercalate "," (l.map (fun j => toString j.id))

def renderJob? : Option Job → String
  | none => "-"
  | some j => toString j.id

/-- The observation compared with the Lisp side. -/
def observe (m : Machine) : String :=
  let s := m.state
  String.intercalate ";"
    [ s!"started={renderJobs s.served}",
      s!"waiting={renderJobs s.waiting}",
      s!"running={renderJob? s.running}",
      s!"stopping={renderJob? s.stopping}",
      s!"busy={if s.entry || s.stopping.isSome then "1" else "0"}",
      s!"drains={m.drains}" ]

def parseOp (tok : String) : Option Op :=
  if tok == "f" then some .finish
  else if tok == "c" then some .clear
  else if tok == "k" then some .clearPolite
  else if tok == "s" then some .stop
  else if tok.startsWith "p" then
    match (tok.drop 1).toNat? with
    | some n => some (.push n)
    | none => none
  else if tok.startsWith "q" then
    match (tok.drop 1).toNat? with
    | some n => some (.pushSync n)
    | none => none
  else none

def runTrace (line : String) : String :=
  let ops := (line.splitOn " ").filterMap parseOp
  let m := ops.foldl (fun m op => runOp op m) (Machine.ofList [])
  observe m

end Tuned.AsyncQueue

open Tuned.AsyncQueue

def main (args : List String) : IO Unit := do
  let text ← match args with
    | f :: _ => IO.FS.readFile f
    | [] => do
        let stdin ← IO.getStdin
        stdin.readToEnd
  for line in text.splitOn "\n" do
    if !line.isEmpty then
      IO.println (runTrace line)
