import Tuned.TextWidth
import Tuned.WrapIndex
import Tuned.CompletionWindow
import Tuned.DiredBinary
import Tuned.StartupRecent

/-!
# Executable checks for the pure models

The differential tests in `tests/tuned-pure-model-tests.el` write one case
per line and compare the output with the real Lisp function.  Commands:

* `truncate` — `<width>\t<text>` → `<result>\t<result-width>`
* `wrap`     — `<index>\t<delta>\t<count>` → `<index>`
* `window`   — `<index>\t<menu-height>\t<count>` → `<first>\t<rows>`
* `binary`   — `<nul 0/1>\t<total>\t<controls>` → `<0/1>`
* `recent`   — `<count>\t<kept 0/1 per entry>` → the chosen positions
-/

namespace Tuned.Check

def splitTabs (line : String) : List String := line.splitOn "\t"

def parseNat (s : String) : Option Nat := s.toNat?

def parseInt (s : String) : Option Int := s.toInt?

def parseTruncate (line : String) : Option (Nat × String) :=
  match splitTabs line with
  | [width, text] => (parseNat width).map fun n => (n, text)
  | _ => none

def renderTruncate (width : Nat) (text : String) : String :=
  let out := Tuned.TextWidth.truncate text.toList width
  s!"{String.ofList out}\t{Tuned.TextWidth.textWidth out}"

def parseWrap (line : String) : Option (Int × Int × Nat) :=
  match splitTabs line with
  | [index, delta, count] =>
      match parseInt index, parseInt delta, parseNat count with
      | some i, some d, some n => some (i, d, n)
      | _, _, _ => none
  | _ => none

def renderWrap (index delta : Int) (count : Nat) : String :=
  toString (Tuned.WrapIndex.move index delta count)

def parseWindow (line : String) : Option (Int × Int × Int) :=
  match splitTabs line with
  | [index, height, count] =>
      match parseInt index, parseInt height, parseInt count with
      | some i, some h, some n => some (i, h, n)
      | _, _, _ => none
  | _ => none

def renderWindow (index height count : Int) : String :=
  let rows := Tuned.CompletionWindow.menuRows height count
  let first := Tuned.CompletionWindow.firstRow index rows count
  s!"{first}\t{rows}"

def parseBinary (line : String) : Option (Bool × Nat × Nat) :=
  match splitTabs line with
  | [nul, total, found] =>
      match parseNat total, parseNat found with
      | some t, some f => some (nul == "1", t, f)
      | _, _ => none
  | _ => none

def renderBinary (nul : Bool) (total found : Nat) : String :=
  if Tuned.DiredBinary.binaryText nul total found then "1" else "0"

def parseRecent (line : String) : Option (Nat × List Bool) :=
  match splitTabs line with
  | [count, flags] =>
      (parseNat count).map fun n => (n, flags.toList.map (· == '1'))
  | _ => none

def renderRecent (count : Nat) (flags : List Bool) : String :=
  let entries := flags.zipIdx
  let chosen := Tuned.StartupRecent.recent (·.1) count entries
  ",".intercalate (chosen.map fun e => toString e.2)

def readInput (args : List String) : IO String :=
  match args with
  | f :: _ => IO.FS.readFile f
  | [] => do
      let stdin ← IO.getStdin
      stdin.readToEnd

def runLines (text : String) (f : String → IO Unit) : IO Unit := do
  for line in text.splitOn "\n" do
    if !line.isEmpty then
      f line

end Tuned.Check

open Tuned.Check

def main (args : List String) : IO Unit := do
  let (command, rest) := match args with
    | c :: r => (c, r)
    | [] => ("", [])
  let text ← readInput rest
  match command with
  | "truncate" =>
      runLines text fun line =>
        match parseTruncate line with
        | some (width, input) => IO.println (renderTruncate width input)
        | none => IO.println "?"
  | "wrap" =>
      runLines text fun line =>
        match parseWrap line with
        | some (index, delta, count) => IO.println (renderWrap index delta count)
        | none => IO.println "?"
  | "window" =>
      runLines text fun line =>
        match parseWindow line with
        | some (index, height, count) => IO.println (renderWindow index height count)
        | none => IO.println "?"
  | "binary" =>
      runLines text fun line =>
        match parseBinary line with
        | some (nul, total, found) => IO.println (renderBinary nul total found)
        | none => IO.println "?"
  | "recent" =>
      runLines text fun line =>
        match parseRecent line with
        | some (count, flags) => IO.println (renderRecent count flags)
        | none => IO.println "?"
  | _ => IO.println "unknown command"
