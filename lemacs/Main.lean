import Lemacs

def core : String := include_str "lisp/core.el"
def lib : String := include_str "lisp/lib.el"
/-- The editor, which only a terminal needs: it stands after the library in the same text. -/
def editor : String := include_str "lisp/edit.el"

def main (args : List String) : IO UInt32 := do
  match ← IO.getEnv "LEMACS_TRACE" with
  | some f => if !f.isEmpty then Trace.start f (((← IO.getEnv "LEMACS_TRACE_PERIOD").bind String.toNat?).getD 20000)
  | none => pure ()
  let m ← Driver.forms (Driver.fresh Driver.setup) (Read.ofString core) 0
  let m ← Driver.call m "%start" (.cons (.str (lib ++ editor)) (.cons (.int lib.length) (.list (args.map .str))))
  let _ ← Trace.stop
  (← IO.getStdout).flush
  let _ ← (Proc.cooked.toBaseIO : BaseIO _)
  if m.status == .done then return 0
  IO.eprintln s!"lemacs: {Driver.message m}"
  return 255
