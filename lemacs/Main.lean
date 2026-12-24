import Lemacs

def core : String := include_str "lisp/core.el"
def lib : String := include_str "lisp/lib.el"

def main (args : List String) : IO UInt32 := do
  let m ← Driver.forms (Driver.fresh Driver.setup) (Read.ofString core) 0
  let m ← Driver.call m "%start" (.cons (.str lib) (.list (args.map .str)))
  (← IO.getStdout).flush
  if m.status == .done then return 0
  IO.eprintln s!"lemacs: {Driver.message m}"
  return 255
