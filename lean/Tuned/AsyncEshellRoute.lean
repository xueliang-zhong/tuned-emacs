/-
# Async eshell: every command, listed or not

`man`, `grep`, `rgrep`, `info` each printed nothing useful, one found after
another.  A list of names cannot promise anything about the next one, so the
promises here are about the two rules every command goes through: where its
line is sent, and how its answer comes back.

## Specification

* R1 anywhere: a line in which any command needs eshell (one of yours, one
  that answers in a window, `cd` and the other built-ins) is run by eshell (the
  worker), wherever in the line it stands.
* R2 nothing silent: whatever way a command answers, you see it: its text, the
  text of the buffer it made, or a message saying why not.

`route` and `deliver` are the specification.  `oldRoute` and `oldDeliver` are
what the code does now; the theorems at the end are where it breaks them.

## What no proof here can say

That every answer an eshell command can give is one of `Answer`'s.  That is a
fact about Emacs, to be tested by running every `eshell/` function there is,
so that a new one joins the test by itself.
-/

namespace Tuned.AsyncEshellRoute

/-! ## Where a line goes -/

/-- What is known of one command word of a line. -/
structure Word where
  user : Bool      -- you defined `eshell/NAME`
  window : Bool    -- answers in a window: `man`, `compile`
  builtin : Bool   -- the worker's eshell has it
  program : Bool   -- there is an executable of that name
  text : Bool      -- better as a program, its text in the shell: `grep`
  deriving DecidableEq, Repr

structure Line where
  words : List Word   -- the command words, one for each command of the line
  lisp : Bool         -- a `(` or `{` form, or `$(…)`
  pipe : Bool
  deriving DecidableEq, Repr

inductive Route
  | worker   -- eshell runs it, handing your commands back
  | spawn    -- this Emacs starts `sh -c`
  deriving DecidableEq, Repr

/-- This word is eshell's to run: `sh` would run something else, or would
forget what it did (`cd` in a child changes nothing here).  A window word is
left to its program only inside a pipeline. -/
def Word.needsEshell (pipe : Bool) (w : Word) : Bool :=
  w.user || (w.window && !pipe) || (w.builtin && !w.text) || !w.program

/-- The specification: every word of the line counts. -/
def route (l : Line) : Route :=
  if l.lisp || l.words.any (Word.needsEshell l.pipe) then .worker else .spawn

/-- R1, for any line, any number of commands, any future name. -/
theorem needed_reaches_eshell (l : Line) (w : Word) (mem : w ∈ l.words)
    (needs : w.needsEshell l.pipe = true) : route l = .worker := by
  have any : l.words.any (Word.needsEshell l.pipe) = true := by
    rw [List.any_eq_true]; exact ⟨w, mem, needs⟩
  simp [route, any]

theorem yours_reach_eshell (l : Line) (w : Word) (mem : w ∈ l.words)
    (mine : w.user = true) : route l = .worker :=
  needed_reaches_eshell l w mem (by simp [Word.needsEshell, mine])

theorem windows_reach_eshell (l : Line) (w : Word) (mem : w ∈ l.words)
    (opens : w.window = true) (alone : l.pipe = false) : route l = .worker :=
  needed_reaches_eshell l w mem (by simp [Word.needsEshell, opens, alone])

/-- `cd`, `export`, `setq`: never lost in a child `sh`. -/
theorem builtins_reach_eshell (l : Line) (w : Word) (mem : w ∈ l.words)
    (built : w.builtin = true) (stateful : w.text = false) :
    route l = .worker :=
  needed_reaches_eshell l w mem (by simp [Word.needsEshell, built, stateful])

/-- A line never goes to `sh` with a word `sh` cannot run. -/
theorem spawn_only_programs (l : Line) (spawned : route l = .spawn) :
    ∀ w ∈ l.words, w.program = true ∧ w.user = false := by
  intro w mem
  have no : w.needsEshell l.pipe = false := by
    cases h : w.needsEshell l.pipe
    · rfl
    · rw [needed_reaches_eshell l w mem h] at spawned; cases spawned
  simp [Word.needsEshell] at no
  exact ⟨no.2, no.1.1.1⟩

/-! ## Lines written for `sh`

`for`, `$((…))`, `<<<`, `X=5`: eshell does not read these.  Such a line goes to
`sh` whatever its words, unless one of them only eshell can run (yours, one
that answers in a window, `cd` and the others whose effect must stay). -/

def routeSh (sh onlyEshell : Bool) (base : Route) : Route :=
  if sh && !onlyEshell then .spawn else base

theorem only_eshell_still_reaches (sh : Bool) (base : Route) :
    routeSh sh true base = base := by
  simp [routeSh]

theorem sh_lines_go_to_sh (base : Route) : routeSh true false base = .spawn :=
  rfl

theorem other_lines_are_unchanged (only : Bool) (base : Route) :
    routeSh false only base = base := rfl

/-! ## How an answer comes back -/

/-- Every way a command in the worker can answer. -/
inductive Answer
  | text (shown : String)      -- printed
  | buffer (contents : String) -- made or showed a buffer
  | question                   -- asked for input
  | nothing                    -- succeeded quietly
  deriving DecidableEq, Repr

inductive Seen
  | text (shown : String)
  | note (why : String)
  | nothing
  | objectName                 -- `#<buffer *Man ls*>`
  deriving DecidableEq, Repr

/-- The specification: a buffer comes back as its text. -/
def deliver : Answer → Seen
  | .text s => .text s
  | .buffer c => if c.isEmpty then .note "it opened an empty buffer" else .text c
  | .question => .note "it asks a question"
  | .nothing => .nothing

/-- R2: nothing is seen only when nothing was said, and never an object. -/
theorem nothing_silent (a : Answer) :
    deliver a ≠ .objectName ∧ (deliver a = .nothing ↔ a = .nothing) := by
  cases a with
  | text s => simp [deliver]
  | buffer c => by_cases h : c.isEmpty <;> simp [deliver, h]
  | question => simp [deliver]
  | nothing => simp [deliver]

/-! ## What the code does now -/

/-- Only the first word is looked at. -/
def oldRoute (l : Line) : Route :=
  match l.words with
  | [] => .worker
  | w :: _ =>
      if l.lisp || w.user || (w.window && !(l.pipe && w.program)) ||
          (w.builtin && !w.text && !w.window) || !w.program then .worker
      else .spawn

/-- A buffer a command returns prints as its name; one it only shows is gone
with the worker. -/
def oldDeliver (returned : Bool) : Answer → Seen
  | .buffer _ => if returned then .objectName else .nothing
  | a => deliver a

def git : Word :=
  { user := false, window := false, builtin := false, program := true,
    text := false }

def vim : Word :=
  { user := true, window := false, builtin := false, program := true,
    text := false }

def rgrepNoProgram : Word :=
  { user := false, window := false, builtin := true, program := false,
    text := false }

/-- `git log; vim notes`: your `vim` goes to `sh`, which starts the program. -/
theorem old_loses_your_second_command :
    oldRoute { words := [git, vim], lisp := false, pipe := false } = .spawn := by
  decide

theorem now_keeps_it :
    route { words := [git, vim], lisp := false, pipe := false } = .worker := by
  decide

/-- A command nobody listed that returns a buffer: its name is all you get. -/
theorem old_prints_the_object (c : String) :
    oldDeliver true (.buffer c) = .objectName := rfl

/-- One that only shows its buffer: silence. -/
theorem old_is_silent (c : String) :
    oldDeliver false (.buffer c) = .nothing := rfl

end Tuned.AsyncEshellRoute
