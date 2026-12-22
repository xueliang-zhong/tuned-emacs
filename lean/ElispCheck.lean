import Tuned.Elisp.Codec
import Tuned.Elisp.Prim

/-! Runs the Emacs Lisp model for `tests/tuned-theorem-lean-tests.el`.

    lake exe elisp-check               the names of the functions
    lake exe elisp-check cases.txt     one answer for each line -/

open Tuned.Elisp

def main (args : List String) : IO UInt32 := do
  match args with
  | [] =>
      for (name, _) in Prim.table do IO.println name
      return 0
  | [file] =>
      for line in (← IO.FS.lines file) do
        IO.println (Codec.answer Prim.table line)
      return 0
  | _ =>
      IO.eprintln "usage: elisp-check [FILE]"
      return 1
