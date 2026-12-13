/-
# Async eshell: running a line part by part

A line whose parts go to different places is run one part at a time.  For a
script of any length this gives the commands `sh` would run, in its order,
and the status it would end with.  What one command does is left open: `exec`
is any function from a command to its status.

Where a line may be cut is `AsyncEshellScan` and `AsyncEshellGrammar`.
The last section says which program in the worker gets its input ended.
-/

namespace Tuned.AsyncEshellScript

inductive Op | seq | and | or
  deriving DecidableEq, Repr

/-! ## Running part by part -/

def runs (op : Op) (status : Bool) : Bool :=
  match op with
  | .seq => true
  | .and => status
  | .or => !status

/-- What `sh` does with a list: left to right, a skipped command leaves the
status as it was.  `exec` is the status each command ends with. -/
def sh (exec : String → Bool) : Bool → List (Op × String) → List String × Bool
  | status, [] => ([], status)
  | status, (op, part) :: rest =>
      if runs op status then
        let (ran, last) := sh exec (exec part) rest
        (part :: ran, last)
      else sh exec status rest

/-- This Emacs: find the next part to run, run it, ask again. -/
def next (status : Bool) : List (Op × String) → Option (String × List (Op × String))
  | [] => none
  | (op, part) :: rest =>
      if runs op status then some (part, rest) else next status rest

theorem next_shorter (status : Bool) (chain rest : List (Op × String))
    (part : String) (h : next status chain = some (part, rest)) :
    rest.length < chain.length := by
  induction chain with
  | nil => simp [next] at h
  | cons head tail ih =>
      obtain ⟨op, p⟩ := head
      unfold next at h
      split at h
      · simp at h; simp [← h.2]
      · exact Nat.lt_succ_of_lt (ih h)

/-- `fuel` bounds the commands run; the length of the chain is enough. -/
def ours (exec : String → Bool) : Nat → Bool → List (Op × String) →
    List String × Bool
  | 0, status, _ => ([], status)
  | fuel + 1, status, chain =>
      match next status chain with
      | none => ([], status)
      | some (part, rest) =>
          let (ran, last) := ours exec fuel (exec part) rest
          (part :: ran, last)

/-- L5: the same commands, in the same order, and the same status, for a
script of any length. -/
theorem ours_is_sh (exec : String → Bool) (chain : List (Op × String)) :
    ∀ (fuel : Nat) (status : Bool), chain.length ≤ fuel →
      ours exec fuel status chain = sh exec status chain := by
  induction chain with
  | nil =>
      intro fuel status _
      cases fuel <;> simp [ours, next, sh]
  | cons head tail ih =>
      intro fuel status enough
      obtain ⟨op, part⟩ := head
      cases fuel with
      | zero => simp at enough
      | succ n =>
          have short : tail.length ≤ n := by simpa using enough
          by_cases go : runs op status = true
          · simp [ours, next, sh, go, ih n (exec part) short]
          · have skip : ours exec (n + 1) status ((op, part) :: tail) =
                ours exec (n + 1) status tail := by
              simp [ours, next, go]
            rw [skip, ih (n + 1) status (Nat.le_succ_of_le short)]
            simp [sh, go]

/-! ## Ending input

In the worker nobody types.  Which program another one feeds is known when it
starts; how long it has run alone says nothing. -/

structure Proc where
  fed : Bool        -- another program writes its input
  deriving DecidableEq, Repr

def endsInput (p : Proc) : Bool := !p.fed

theorem every_unfed_program_ends (p : Proc) (h : p.fed = false) :
    endsInput p = true := by
  simp [endsInput, h]

theorem a_fed_program_keeps_its_input (p : Proc) (h : p.fed = true) :
    endsInput p = false := by
  simp [endsInput, h]

end Tuned.AsyncEshellScript
