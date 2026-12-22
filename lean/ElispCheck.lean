import Tuned.Elisp.Codec
import Tuned.Generated.Table

/-! Runs the Emacs Lisp model for `tests/tuned-theorem-lean-tests.el`.

    lake exe elisp-check TABLE               the names of its functions
    lake exe elisp-check TABLE cases.txt     one answer for each line

TABLE is `primitives` or `generated`, the definitions exported from lisp/. -/

open Tuned.Elisp

def main (args : List String) : IO UInt32 := do
  let tables := [("primitives", Prim.table), ("generated", Tuned.Generated.table)]
  match args.head?.bind (tables.lookup ·), args.tail with
  | some table, [] =>
      for (name, _) in table do IO.println name
      return 0
  | some table, [file] =>
      for line in (← IO.FS.lines file) do
        IO.println (Codec.answer table line)
      return 0
  | _, _ =>
      IO.eprintln "usage: elisp-check primitives|generated [FILE]"
      return 1
