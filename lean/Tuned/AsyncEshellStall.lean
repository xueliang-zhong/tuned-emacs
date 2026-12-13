/-
# Async eshell: this Emacs never waits for a command

## Specification

* U1 no wait: handling a keypress or a message never waits for a command or a
  process.  How long a command runs cannot matter.
* U2 bounded output: one piece of output costs no more than the largest piece
  a process filter is given, however much the command prints.
* U3 one scan: routing and sending a line looks through Emacs's symbols once,
  however many commands the line holds.

* U4 first use too: loading a library on the first command waits for nothing
  either.

## What this model cannot say

Milliseconds.  It counts what is done, not how long each thing takes, and a
command of yours (`eshell/NAME`) or a window command (`man`, `compile`) runs
here as arbitrary Elisp: U1 holds for them only if they start their work and
return.  Both are for a heartbeat timer in the running Emacs to check: the
longest gap between its ticks is how long the screen stood still.

`handle` is what the code should do; `scansNow` is what it does.
-/

namespace Tuned.AsyncEshellStall

/-- What this Emacs does while handling one event. -/
inductive Work
  | scan                  -- look through every symbol
  | send                  -- write a request, or start a process
  | insert (chars : Nat)  -- put output into the buffer
  | wait                  -- block until something else finishes
  deriving DecidableEq, Repr

inductive Event
  | submit (commands : Nat)   -- RET on a line of so many commands
  | output (size : Nat)       -- a piece from a process filter
  | done

/-- `chunk` is `read-process-output-max`: no filter gets more at once. -/
def handle (chunk : Nat) : Event → List Work
  | .submit _ => [.scan, .send]
  | .output size => [.insert (min size chunk)]
  | .done => [.send]

/-- U1. -/
theorem never_waits (chunk : Nat) (e : Event) : Work.wait ∉ handle chunk e := by
  cases e <;> simp [handle]

/-- U2: for any size the command printed. -/
theorem output_bounded (chunk size n : Nat)
    (h : Work.insert n ∈ handle chunk (.output size)) : n ≤ chunk := by
  simp [handle] at h
  omega

def scans (work : List Work) : Nat := work.countP (· == .scan)

/-- U3: however long the line. -/
theorem one_scan (chunk commands : Nat) :
    scans (handle chunk (.submit commands)) = 1 := by
  simp [handle, scans]

/-! ## What the code does now

One scan to decide about each command, and one more to send the line. -/

def scansNow (commands : Nat) : Nat := commands + 1

/-- A long line stalls in proportion: no number of scans bounds it. -/
theorem now_unbounded (bound : Nat) : ∃ commands, bound < scansNow commands :=
  ⟨bound, Nat.lt_succ_self _⟩

theorem now_more_than_once (commands : Nat) (some : 0 < commands) :
    1 < scansNow commands := by
  unfold scansNow; omega

/-! ## The first `man`

`man.el` works out the default of `Man-man-k-flags` while it loads, by running
`man -k apropos` synchronously; on macOS that indexes every manual, seconds.
A `defvar` computes nothing when the variable already has a value. -/

def loadMan (preset : Bool) : List Work :=
  if preset then [.send] else [.wait, .send]

/-- U4, once the variable is set before the load. -/
theorem preset_never_waits : Work.wait ∉ loadMan true := by decide

theorem now_waits_on_first_load : Work.wait ∈ loadMan false := by decide

end Tuned.AsyncEshellStall
