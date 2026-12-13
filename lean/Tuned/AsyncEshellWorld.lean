/-
# Async eshell: what a shell owes its user

The earlier modules cover the order of commands (`AsyncEshell`), commands
handed back (`AsyncEshellCall`), where a line goes (`AsyncEshellRoute`) and
waiting (`AsyncEshellStall`).  None says anything about the environment, the
interrupt key, end of input, the size or shape of output, or focus.  This one
does.  Each section is a property, a rule that has it for every input, and
what the code does now.

* W1 environment: what you export is seen by every later command.
* W2 interrupt: `C-c C-c` costs only what it stops.
* W3 end of input: `C-d` while a program reads ends its input.
* W4 memory: the transcript is bounded, whatever is printed.
* W5 messages: no message is larger than the limit, and nothing is lost.
* W6 no hang: every program a line starts in the worker has its input ended.
* W7 focus: a command that answers late does not take you away.
* W8 carriage return: a progress line reads as a terminal shows it, however
  the output is cut into pieces.
* W9 chains: a line split at `;`, `&&`, `||` runs the parts `sh` would run.
-/

namespace Tuned.AsyncEshellWorld

/-! ## W1: one environment -/

/-- Where a line runs. -/
inductive Where | worker | spawn
  deriving DecidableEq, Repr

structure Envs where
  parent : List String
  worker : List String
  deriving DecidableEq, Repr

def seen (e : Envs) : Where → List String
  | .worker => e.worker
  | .spawn => e.parent

/-- The rule: an export is recorded on both sides. -/
def export' (v : String) (e : Envs) : Envs :=
  { parent := v :: e.parent, worker := v :: e.worker }

/-- Now: `export` is eshell's, so it stays in the worker. -/
def exportNow (v : String) (e : Envs) : Envs := { e with worker := v :: e.worker }

theorem exported_is_seen (v : String) (e : Envs) (w : Where) :
    v ∈ seen (export' v e) w := by
  cases w <;> simp [export', seen]

theorem now_program_misses_export :
    "FOO" ∉ seen (exportNow "FOO" ⟨[], []⟩) .spawn := by decide

/-! ## W2: what an interrupt costs -/

structure Procs where
  worker : Bool      -- the child Emacs lives, with your variables
  program : Bool     -- a program this Emacs started
  workerBusy : Bool
  deriving DecidableEq, Repr

/-- The rule: kill the program; kill the worker only when it is the one busy. -/
def interrupt (p : Procs) : Procs :=
  { worker := p.worker && !p.workerBusy, program := false, workerBusy := false }

def interruptNow (_ : Procs) : Procs :=
  { worker := false, program := false, workerBusy := false }

theorem interrupt_stops (p : Procs) :
    (interrupt p).program = false ∧ (interrupt p).workerBusy = false := by
  simp [interrupt]

theorem interrupt_keeps_an_idle_worker (p : Procs) (alive : p.worker = true)
    (idle : p.workerBusy = false) : (interrupt p).worker = true := by
  simp [interrupt, alive, idle]

/-- `C-c C-c` on `tail -f` loses every variable. -/
theorem now_loses_an_idle_worker :
    (interruptNow ⟨true, true, false⟩).worker = false := rfl

/-! ## W3: end of input -/

inductive CtrlD | endInput | close | deleteChar
  deriving DecidableEq, Repr

def ctrlD (inputEmpty programReads : Bool) : CtrlD :=
  if !inputEmpty then .deleteChar
  else if programReads then .endInput else .close

def ctrlDNow (inputEmpty _programReads : Bool) : CtrlD :=
  if !inputEmpty then .deleteChar else .close

theorem never_closes_under_a_program (inputEmpty : Bool) :
    ctrlD inputEmpty true ≠ .close := by
  cases inputEmpty <;> decide

theorem now_closes_the_shell : ctrlDNow true true = .close := rfl

/-! ## W4: the transcript is bounded -/

/-- Keep the newest `limit` characters. -/
def keep (limit : Nat) (text : List Char) : List Char :=
  text.drop (text.length - limit)

theorem keep_bounded (limit : Nat) (text : List Char) :
    (keep limit text).length ≤ limit := by
  simp [keep]; omega

theorem keep_is_the_newest (limit : Nat) (text : List Char) :
    ∃ older, older ++ keep limit text = text :=
  ⟨text.take (text.length - limit), by simp [keep]⟩

/-- Now the limit counts lines, so one long line is never cut. -/
def lines (text : List Char) : Nat := text.count '\n'

def keepNow (maxLines : Nat) (text : List Char) : List Char :=
  if lines text ≤ maxLines then text else []

theorem now_unbounded (maxLines bound : Nat) :
    ∃ text, bound < (keepNow maxLines text).length := by
  refine ⟨List.replicate (bound + 1) 'x', ?_⟩
  have no : lines (List.replicate (bound + 1) 'x') = 0 := by
    simp [lines, List.count_replicate]
  simp [keepNow, no]

/-! ## W5: messages are cut, and nothing is lost -/

def chunks {α : Type} (n : Nat) (l : List α) : List (List α) :=
  if h : n = 0 ∨ l.length ≤ n then [l]
  else l.take n :: chunks n (l.drop n)
termination_by l.length
decreasing_by
  simp at h ⊢
  omega

theorem chunks_lose_nothing {α : Type} (n : Nat) (l : List α) :
    (chunks n l).flatten = l := by
  induction l using chunks.induct n with
  | case1 l h => rw [chunks, dite_eq_left h]; simp
  | case2 l h ih => rw [chunks, dite_eq_right h]; simp [ih]

theorem chunks_bounded {α : Type} (n : Nat) (positive : 0 < n) (l : List α) :
    ∀ c ∈ chunks n l, c.length ≤ n := by
  induction l using chunks.induct n with
  | case1 l h =>
      intro c mem
      rw [chunks, dite_eq_left h] at mem
      simp at mem; subst mem; omega
  | case2 l h ih =>
      intro c mem
      rw [chunks, dite_eq_right h] at mem
      rcases List.mem_cons.mp mem with rfl | m
      · simp; omega
      · exact ih c m

/-- Now the worker sends a built-in's whole output as one message. -/
def chunksNow {α : Type} (l : List α) : List (List α) := [l]

theorem now_message_unbounded (bound : Nat) :
    ∃ l : List Char, ∃ c ∈ chunksNow l, bound < c.length :=
  ⟨List.replicate (bound + 1) 'x', _, List.mem_singleton.mpr rfl, by simp⟩

/-! ## W6: every program gets its end of input

A line in the worker starts its programs one after another. -/

/-- The rule: end the input of each program as it appears. -/
def ended (started : Nat) : List Nat := List.range started

/-- Now: once, after eshell returns, for what had started by then. -/
def endedNow (startedByThen _started : Nat) : List Nat :=
  List.range startedByThen

theorem all_ended (started i : Nat) (h : i < started) : i ∈ ended started := by
  simpa [ended] using h

/-- `sleep 1; cat`: `cat` starts later, and waits for ever. -/
theorem now_the_second_waits : 1 ∉ endedNow 1 2 := by decide

/-! ## W7: focus -/

/-- The rule: a window command selects its window only if you are still in the
shell that asked. -/
def takesFocus (stillInShell : Bool) : Bool := stillInShell

def takesFocusNow (_ : Bool) : Bool := true

theorem never_pulls_you_away : takesFocus false = false := rfl

theorem now_pulls_you_away : takesFocusNow false = true := rfl

/-! ## W8: carriage return -/

structure Screen where
  done : List Char      -- whole lines
  line : List Char      -- the line being written
  back : Bool           -- a `\r` not yet followed by anything
  deriving DecidableEq, Repr

def put (s : Screen) (c : Char) : Screen :=
  if c = '\n' then { done := s.done ++ s.line ++ ['\n'], line := [], back := false }
  else if c = '\r' then { s with back := true }
  else if s.back then { s with line := [c], back := false }
  else { s with line := s.line ++ [c] }

def feed (s : Screen) (piece : List Char) : Screen := piece.foldl put s

def text (s : Screen) : List Char := s.done ++ s.line

/-- However the output is cut, the screen is the same: the state has to be
kept between pieces. -/
theorem feed_pieces (s : Screen) (a b : List Char) :
    feed s (a ++ b) = feed (feed s a) b := by
  simp [feed]

def blank : Screen := { done := [], line := [], back := false }

theorem progress_overwrites :
    text (feed blank ['1', '0', '%', '\r', '9', '9', '%', '\n']) =
      ['9', '9', '%', '\n'] := by decide

theorem crlf_is_a_newline :
    text (feed blank ['a', '\r', '\n', 'b']) = ['a', '\n', 'b'] := by decide

/-- Now every `\r` is dropped, and the updates pile up on one line. -/
def textNow (piece : List Char) : List Char := piece.filter (· != '\r')

theorem now_progress_piles_up :
    textNow ['1', '0', '%', '\r', '9', '9', '%'] =
      ['1', '0', '%', '9', '9', '%'] := by decide

/-! ## W9: a line run part by part

`cd x && head` needs eshell for `cd` and a terminal for `head`, so the parts
run one at a time and this Emacs decides which come next, from the status of
the last one that ran. -/

inductive Op | seq | and | or
  deriving DecidableEq, Repr

def runs (op : Op) (ok : Bool) : Bool :=
  match op with
  | .seq => true
  | .and => ok
  | .or => !ok

/-- The next part to run and what is left, after a part ending in `ok`. -/
def next (ok : Bool) : List (Op × String) → Option (String × List (Op × String))
  | [] => none
  | (op, part) :: rest => if runs op ok then some (part, rest) else next ok rest

/-- What is started always passed its condition. -/
theorem next_passes (ok : Bool) (chain rest : List (Op × String))
    (part : String) (h : next ok chain = some (part, rest)) :
    ∃ op, (op, part) ∈ chain ∧ runs op ok = true := by
  induction chain with
  | nil => simp [next] at h
  | cons head tail ih =>
      obtain ⟨op, p⟩ := head
      unfold next at h
      split at h
      · rename_i yes
        simp at h
        exact ⟨op, by simp [h.1], yes⟩
      · obtain ⟨o, mem, r⟩ := ih h
        exact ⟨o, List.mem_cons_of_mem _ mem, r⟩

/-- Every step consumes the chain, so a line ends. -/
theorem next_shorter (ok : Bool) (chain rest : List (Op × String))
    (part : String) (h : next ok chain = some (part, rest)) :
    rest.length < chain.length := by
  induction chain with
  | nil => simp [next] at h
  | cons head tail ih =>
      obtain ⟨op, p⟩ := head
      unfold next at h
      split at h
      · simp at h; simp [← h.2]
      · exact Nat.lt_succ_of_lt (ih h)

/-- After `;` comes the next part, whatever happened. -/
theorem seq_always (ok : Bool) (part : String) (rest : List (Op × String)) :
    next ok ((.seq, part) :: rest) = some (part, rest) := rfl

end Tuned.AsyncEshellWorld
