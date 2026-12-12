import Tuned.TextWidth
import Tuned.WrapIndex
import Tuned.CompletionWindow
import Tuned.DiredBinary
import Tuned.StartupRecent
import Tuned.TermSession
import Tuned.TmuxNav
import Tuned.TmuxSync

/-!
# Executable checks for the pure models

The differential tests in `tests/tuned-pure-model-tests.el` write one case
per line and compare the output with the real Lisp function.  Commands:

* `truncate` — `<width>\t<text>` → `<result>\t<result-width>`
* `wrap`     — `<index>\t<delta>\t<count>` → `<index>`
* `window`   — `<index>\t<menu-height>\t<count>` → `<first>\t<rows>`
* `binary`   — `<nul 0/1>\t<total>\t<controls>` → `<0/1>`
* `recent`   — `<count>\t<kept 0/1 per entry>` → the chosen positions
* `term`     — `<display>\t<daemon>\t<batch>\t<zero>\t<author>` → `<0/1>`
* `move`     — `<window>\t<in-tmux>\t<save>` → the actions, in order
* `paste`    — `<ok>\t<text>\t<last, or ->` → `some:<text>` or `none`
* `stale`    — `<file>\t<modified>\t<remote>\t<readable>\t<current>` → `<0/1>`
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

def bits (line : String) : List Bool := (splitTabs line).map (· == "1")

def renderBit (b : Bool) : String := if b then "1" else "0"

def renderTerm (line : String) : String :=
  match bits line with
  | [a, b, c, d, e] => renderBit (Tuned.TermSession.terminal ⟨a, b, c, d, e⟩)
  | _ => "?"

def renderAction : Tuned.TmuxNav.Action → String
  | .select => "select"
  | .save => "save"
  | .pane => "pane"

def renderMove (line : String) : String :=
  match bits line with
  | [w, t, s] =>
      "move:" ++ ",".intercalate ((Tuned.TmuxNav.move w t s).map renderAction)
  | _ => "?"

def renderPaste (line : String) : String :=
  match splitTabs line with
  | [ok, text, last] =>
      let last := if last == "-" then none else some last.toList
      match Tuned.TmuxSync.foreign (ok == "1") text.toList last with
      | some out => "some:" ++ String.ofList out
      | none => "none"
  | _ => "?"

def renderStale (line : String) : String :=
  match bits line with
  | [a, b, c, d, e] => renderBit (Tuned.TmuxSync.stale ⟨a, b, c, d, e⟩)
  | _ => "?"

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
  | "term" => runLines text fun line => IO.println (renderTerm line)
  | "move" => runLines text fun line => IO.println (renderMove line)
  | "paste" => runLines text fun line => IO.println (renderPaste line)
  | "stale" => runLines text fun line => IO.println (renderStale line)
  | _ => IO.println "unknown command"
