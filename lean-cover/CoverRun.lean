import Cover.Semantics.Codec
import Cover.Generated.Table

/-! Runs the model of Emacs Lisp for `test/cover-lean-tests.el`.

    lake exe cover-run TABLE               the names of its functions
    lake exe cover-run TABLE cases.txt     one answer for each line

TABLE is `primitives`, or `generated` for the functions written from the IR. -/

open Cover

def main (args : List String) : IO UInt32 := do
  let tables := [("primitives", Prim.table), ("generated", Lisp.table)]
  match args.head?.bind (tables.lookup ·), args.tail with
  | some table, [] =>
      for (name, _) in table do IO.println name
      return 0
  | some table, [file] =>
      for line in (← IO.FS.lines file) do
        IO.println (Codec.answer table line)
      return 0
  | _, _ =>
      IO.eprintln "usage: cover-run primitives|generated [FILE]"
      return 1
