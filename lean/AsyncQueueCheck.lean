import Tuned.AsyncQueue

/-!
# Executable queue model for the differential check

This file is not part of the proof library.  It runs the same state machine
as `Tuned.AsyncQueue` with a fixed, deterministic scheduler, so an ERT test
can feed the same random operation trace to Lean and to the real
`tuned-async` queue and compare the observations.

Trace format: one trace per line, tokens separated by spaces.

* `pN` — push job `N`
* `f`  — finish the running job normally
* `c`  — abortive clear
* `k`  — polite clear
* `s`  — the politely stopped process has gone

The queue loop is not an operation: `pump` starts the head of the waiting
list when idle, or drains an empty entry, exactly as
`tuned-async--queue-start` does after every operation.
-/

namespace Tuned.AsyncQueue

structure Machine where
  state : State Nat
  drains : Nat
  deriving Repr

def Machine.ofList (all : List Nat) : Machine :=
  { state := { initial all with entry := !all.isEmpty }, drains := 0 }

/-- One pass of the queue loop.  A start makes `running` non-empty and a
drain empties `entry`, so one pass is enough; the real loop's `again` only
matters for jobs that call `DONE` synchronously. -/
def pumpState (s : State Nat) : State Nat × Bool :=
  if s.entry = true ∧ s.running = none ∧ s.stopping = none then
    match s.waiting with
    | [] => ({ s with entry := false }, true)
    | j :: rest => ({ s with waiting := rest, running := some j }, false)
  else (s, false)

def pump (m : Machine) : Machine :=
  let (s', drained) := pumpState m.state
  { state := s', drains := m.drains + (if drained then 1 else 0) }

@[simp] theorem pump_state (m : Machine) :
    (pump m).state = (pumpState m.state).1 := rfl

/-- Every pass of the executable loop is a `Step` (or no step). -/
theorem pumpState_reachable {s : State Nat} (h : Reachable s) :
    Reachable (pumpState s).1 := by
  unfold pumpState
  split
  · rename_i hidle
    obtain ⟨hentry, hrunning, hstopping⟩ := hidle
    split
    · rename_i hwait
      exact Reachable.step h (Step.drain hwait hrunning hstopping hentry)
    · rename_i j rest hwait
      exact Reachable.step h (Step.start hwait hrunning hstopping hentry)
  · exact h

def clearState (s : State Nat) : State Nat :=
  { s with
    waiting := [], running := none,
    completed := s.completed ++ s.running.toList,
    dropped := s.dropped ++ s.waiting,
    entry := false }

def clearNow (m : Machine) : Machine :=
  { state := clearState m.state, drains := m.drains + 1 }

inductive Op where
  | push (j : Nat)
  | finish
  | clear
  | clearPolite
  | stop
  deriving Repr

def runOp : Op → Machine → Machine
  | .push j, m =>
      if j ∈ m.state.enqueued then m
      else pump { state := enqueue m.state j, drains := m.drains }
  | .finish, m =>
      match m.state.running with
      | some j =>
          pump { state := { m.state with
                     running := none,
                     completed := m.state.completed ++ [j] },
                 drains := m.drains }
      | none => m
  | .clear, m =>
      if m.state.entry then pump (clearNow m) else m
  | .clearPolite, m =>
      let s := m.state
      if s.entry then
        match s.running with
        | some j =>
            if s.stopping.isNone then
              { state := { s with
                  waiting := [], running := none, stopping := some j,
                  dropped := s.dropped ++ s.waiting, entry := false },
                drains := m.drains }
            else m
        | none => pump (clearNow m)
      else m
  | .stop, m =>
      match m.state.stopping with
      | some j =>
          pump { state := { m.state with
                     stopping := none,
                     completed := m.state.completed ++ [j] },
                 drains := m.drains + 1 }
      | none => m

/-- Every executable operation lands in a state reachable in the proof model.
The differential check therefore compares the Lisp with the same state
machine the theorems are about, not with a second implementation. -/
theorem runOp_reachable {m : Machine} (h : Reachable m.state) (op : Op) :
    Reachable (runOp op m).state := by
  cases op with
  | push j =>
      by_cases hmem : j ∈ m.state.enqueued
      · simpa [runOp, hmem] using h
      · have hpush : Reachable (enqueue m.state j) :=
          Reachable.step h (Step.push j hmem)
        simpa [runOp, hmem] using pumpState_reachable hpush
  | finish =>
      cases hr : m.state.running with
      | none => simpa [runOp, hr] using h
      | some j =>
          have hcomplete : Reachable { m.state with
              running := none,
              completed := m.state.completed ++ [j] } :=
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
        | some j =>
            cases hs : m.state.stopping with
            | none =>
                have hpolite : Reachable { m.state with
                    waiting := [], running := none, stopping := some j,
                    dropped := m.state.dropped ++ m.state.waiting,
                    entry := false } :=
                  Reachable.step h (Step.clearPolite hentry hr)
                simpa [runOp, hentry, hr, hs] using hpolite
            | some k => simpa [runOp, hentry, hr, hs] using h
      · simpa [runOp, hentry] using h
  | stop =>
      cases hs : m.state.stopping with
      | none => simpa [runOp, hs] using h
      | some j =>
          have hstop : Reachable { m.state with
              stopping := none,
              completed := m.state.completed ++ [j] } :=
            Reachable.step h (Step.stop hs)
          simpa [runOp, hs] using pumpState_reachable hstop

def renderNatList (l : List Nat) : String :=
  if l.isEmpty then "-" else String.intercalate "," (l.map toString)

def renderOption : Option Nat → String
  | none => "-"
  | some n => toString n

/-- The observation compared with the Lisp side. -/
def observe (m : Machine) : String :=
  let s := m.state
  String.intercalate ";"
    [ s!"started={renderNatList s.served}",
      s!"waiting={renderNatList s.waiting}",
      s!"running={renderOption s.running}",
      s!"stopping={renderOption s.stopping}",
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
