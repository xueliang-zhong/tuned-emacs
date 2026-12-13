/-
# `tuned-key-bindings--prebuild` in slices

The idle timer looked up the documentation of every bound command in one go.
It now takes a few per slice (`tuned-key-bindings--warm-docs`) and stops when
a slice's time is up or a key is waiting.

The property: however the slices are cut, as long as each takes at least one
command, the slices look up every command exactly once, in order, and end.
-/

namespace Tuned.PrebuildSlices

variable {α : Type}

/-- One slice: at least one command, and `extra` more while there is time. -/
def slice (extra : Nat) (pending : List α) : List α × List α :=
  (pending.take (extra + 1), pending.drop (extra + 1))

/-- The slices, each with its own `extra`; returns what was looked up and
what still waits. -/
def run : List Nat → List α → List α × List α
  | [], pending => ([], pending)
  | e :: rest, pending =>
      let (done, waiting) := slice e pending
      let (more, left) := run rest waiting
      (done ++ more, left)

/-- **Nothing is lost or looked up twice**, wherever the slices stop. -/
theorem run_partitions (extras : List Nat) (pending : List α) :
    (run extras pending).1 ++ (run extras pending).2 = pending := by
  induction extras generalizing pending with
  | nil => simp [run]
  | cons e rest ih =>
      simp [run, slice, List.append_assoc, ih, List.take_append_drop]

/-- **Enough slices finish**: one per command is always enough. -/
theorem run_finishes (extras : List Nat) (pending : List α)
    (enough : pending.length ≤ extras.length) :
    (run extras pending).2 = [] := by
  induction extras generalizing pending with
  | nil => simp at enough; simp [run, enough]
  | cons e rest ih =>
      simp only [run, slice]
      apply ih
      simp at enough ⊢
      omega

end Tuned.PrebuildSlices
