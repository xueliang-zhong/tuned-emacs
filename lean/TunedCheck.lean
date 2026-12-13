import Tuned.OpenWindow
import Tuned.PanelAdopt
import Tuned.Quickfix
import Tuned.Parity
import Tuned.TextWidth
import Tuned.WrapIndex
import Tuned.CompletionWindow
import Tuned.DiredBinary
import Tuned.StartupRecent
import Tuned.TermSession
import Tuned.TmuxNav
import Tuned.TmuxSync
import Tuned.Modeline
import Tuned.Gblame
import Tuned.TagbarRefresh
import Tuned.LoadPathFilter
import Tuned.GitStatusLazy
import Tuned.OrgBabelOutput
import Tuned.WorkerSeed
import Tuned.HelpEntries
import Tuned.JobsAge
import Tuned.GitDiffPath
import Tuned.LookupClean
import Tuned.TagbarFlatten
import Tuned.DiredPreview
import Tuned.GitPorcelain
import Tuned.GitShow
import Tuned.SpellLocate
import Tuned.Composition
import Tuned.GitStatusFlow
import Tuned.PanelFill
import Tuned.FunctionKeys
import Tuned.AsyncEshell
import Tuned.AsyncEshellCall
import Tuned.AsyncEshellRoute
import Tuned.AsyncEshellWorld
import Tuned.AsyncEshellScan
import Tuned.AsyncEshellInput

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
* `parity`   — `A|B\t<context>\t<key>\t<value>`, `X\t<a>\t<b>`, cases split by `===` → `U…`, `S…`, `end` each
* `stale`    — `<file>\t<modified>\t<remote>\t<readable>\t<current>` → `<0/1>`
* `head`     — `<first line of HEAD>` → `some:<branch>` or `none`
* `escape`   — `<text>` → `<mode line string>`
* `typename` — `<major mode>` → `<type>`
* `fit`      — `<width>\t<branch>` → `<section>|<encoding 0/1>|<type 0/1>`
* `state`    — `<evil state>\t<selection>` → `<kind>\t<label>`
* `slot`     — `<op>,<op>,...` → `<local><wrapped><base>` after each op
* `pad`      — `<width>\t<text>` → `<result>\t<result-width>`
* `blame`    — porcelain lines joined with U+001F → records, oldest last
* `orgtail`  — `<count>\t<text, newline as \\n>` → `<n>|` and the last lines
* `orgformat`— `<n>\t<lines joined with U+001F>` → `<n>|` and the text, newline as `\\n`
* `workerrow`— `<n>\t<s:text and i:number fields>` → `<0/1>`
* `helpprintable`— `<event>` → `<0/1>`
* `helpitems`— `<n>\t<titles and specs>` → `<n>|` and the flattened items
* `workerseed`— `<known>\t<stamps>\t<cache>\t<rows>\t<names>` → `<added>|` and each name's doc
* `helpcollect`— `<reserved>\t<maps>` → `<key>:<command>,...`
* `eshell`   — tab-separated events →
  `<blocks>|<running>|<queue>|<epoch>|<cwd>|<calls waiting>|<calls run>`
* `route`    — `<lisp 0/1>\t<pipe 0/1>\t<user window builtin program text>...` → `worker` or `spawn`
* `screen`   — pieces, tab separated, `n` for newline and `r` for return → the text
* `chain`    — `<ok 0/1>\t<;|&|o><part>...` → `<part>\t<parts left>` or `none`
* `scan`     — `<line, N for newline, T for tab>` → `<pos>:<kind>:<depth>,…|<comment positions>`
* `fkeys`    — `<crowded 0/1>\t<tool>\t<windows>` → the windows after the press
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

def renderHead (line : String) : String :=
  match Tuned.Modeline.parseHead line.toList with
  | some branch => "some:" ++ String.ofList branch
  | none => "none"

def renderFit (line : String) : String :=
  match splitTabs line with
  | [width, branch] =>
      match parseNat width with
      | some w =>
          let section_ := Tuned.Modeline.branchSection w branch.toList
          let enc := renderBit (Tuned.Modeline.showsEncoding w)
          let type := renderBit (Tuned.Modeline.showsType w)
          s!"{String.ofList section_}|{enc}|{type}"
      | none => "?"
  | _ => "?"

def parseEvil : String → Tuned.Modeline.Evil
  | "normal" => .normal
  | "insert" => .insert
  | "visual" => .visual
  | "replace" => .replace
  | "operator" => .operator
  | "motion" => .motion
  | "emacs" => .emacs
  | _ => .off

def parseSelection : String → Tuned.Modeline.Selection
  | "line" => .line
  | "block" => .block
  | _ => .char

def kindName : Tuned.Modeline.Kind → String
  | .normal => "normal"
  | .insert => "insert"
  | .visual => "visual"
  | .replace => "replace"
  | .other => "other"

def renderState (line : String) : String :=
  match splitTabs line with
  | [evil, selection] =>
      let out := Tuned.Modeline.state (parseEvil evil) (parseSelection selection)
      s!"{kindName out.1}\t{out.2}"
  | _ => "?"

def parseOp : String → Option Tuned.Modeline.Op
  | "toggle" => some .toggle
  | "start" => some .start
  | "stop" => some .stop
  | "install" => some .install
  | "copy" => some .copy
  | "major" => some (.major false)
  | "own" => some (.major true)
  | _ => none

def renderLine (l : Tuned.Modeline.Line) : String :=
  let shown := Tuned.Modeline.shown l
  let base := match shown.2 with
    | .old => "old"
    | .native => "native"
    | .own => "own"
  renderBit l.loc.isSome ++ renderBit shown.1 ++ base

def renderSlot (line : String) : String :=
  let ops := (line.splitOn ",").filterMap parseOp
  let trace := ops.foldl
    (fun (acc : Tuned.Modeline.Line × List String) op =>
      let next := Tuned.Modeline.step op acc.1
      (next, renderLine next :: acc.2))
    (⟨false, none, false⟩, [])
  " ".intercalate trace.2.reverse

/-- Lines `A/B\tcontext\tkey\tvalue` and `X\tfirst\tsecond`. -/
def parityReport (text : String) : List String :=
  let rows := (text.splitOn "\n").map splitTabs
  let table (tag : String) : Tuned.Parity.Table :=
    rows.filterMap fun
      | [t, c, k, v] => if t == tag then some ((c, k), v) else none
      | _ => none
  let allowed := rows.filterMap fun
    | ["X", a, b] => some (a, b)
    | _ => none
  let a := table "A"
  let b := table "B"
  ((Tuned.Parity.unexplained a b allowed).eraseDups.map
      fun p => "U\t" ++ p.1 ++ "\t" ++ p.2) ++
    ((Tuned.Parity.stale a b allowed).map fun d => "S\t" ++ d.1 ++ "\t" ++ d.2)

def parseRole : String → Tuned.OpenWindow.Role
  | "source" => .source
  | "preview" => .preview
  | "dired" => .dired
  | "git-status" => .gitStatus
  | "tagbar" => .tagbar
  | "eshell" => .eshell
  | "home" => .home
  | _ => .other

/-- A window as `role,side,dedicated,selected,shows,splits`. -/
def parseWin (text : String) : Option Tuned.OpenWindow.Win :=
  match text.splitOn "," with
  | [r, a, d, s, h, p] =>
      some ⟨parseRole r, a == "1", d == "1", s == "1", h == "1", p == "1"⟩
  | _ => none

/-- `before|after\t<roles>\t<win>;<win>…\t<room>`, most recently used first. -/
def renderOpen (line : String) : String :=
  match splitTabs line with
  | [which, roles, wins, room] =>
      let ws := (wins.splitOn ";").filterMap parseWin
      let rs := (roles.splitOn ",").map parseRole
      let free := room == "1"
      let choice := if which == "before"
        then Tuned.OpenWindow.before rs free ws
        else Tuned.OpenWindow.choose rs free ws
      match choice with
      | .show w => s!"show {ws.idxOf w}"
      | .beside w => s!"beside {ws.idxOf w}"
      | .besideRoot => "root"
  | _ => "?"

def parseSrc (text : String) : Option Tuned.PanelAdopt.Src :=
  match text.splitOn "," with
  | [kind, sel] =>
      let buf := match kind with
        | "file" => .file
        | "dired" => .tool true 2
        | _ => .tool false 3
      some ⟨buf, sel == "1"⟩
  | _ => none

/-- `<left 0/1>\t<right 0/1>\t<kind,selected>;…` → what the panels show:
1 is the Dired already there, 4 the status already there, 2 and 3 strays. -/
def renderAdopt (line : String) : String :=
  match splitTabs line with
  | [l, r, wins] =>
      let f : Tuned.PanelAdopt.Frame :=
        ⟨if l == "1" then some 1 else none, if r == "1" then some 4 else none,
          (wins.splitOn ";").filterMap parseSrc⟩
      let g := Tuned.PanelAdopt.adopt f
      let name : Option Nat → String := fun o => o.elim "-" toString
      s!"{name g.left} {name g.right}"
  | _ => "?"

/-- `<tool>,<history>;…` → what is left of the editing windows. -/
def renderLeft (line : String) : String :=
  let ws : List Tuned.PanelAdopt.Editing :=
    (line.splitOn ";").filterMap fun w =>
      match w.splitOn "," with
      | [t, h] => some ⟨t == "1", h == "1"⟩
      | _ => none
  ",".intercalate ((Tuned.PanelAdopt.leftAfter ws).map fun
    | .file => "file"
    | .placeholder => "placeholder")

def parseQfWin (text : String) : Option Tuned.Quickfix.Win :=
  match text.splitOn "," with
  | [q, s, p] => some ⟨q == "1", s == "1", p == "1"⟩
  | _ => none

def renderQfWin (w : Tuned.Quickfix.Win) : String :=
  s!"{renderBit w.qf},{renderBit w.side},{renderBit w.panel}"

/-- The frame as a sorted list: the order of the windows is not compared. -/
def renderQfFrame (ws : Tuned.Quickfix.Frame) : String :=
  ";".intercalate ((ws.map renderQfWin).toArray.qsort (· < ·)).toList

/-- `open|close\t<panel>\t<tabs>\t<win>;…` → the frame after. -/
def renderQf (line : String) : String :=
  match splitTabs line with
  | [which, panel, tabs, wins] =>
      let ws := (wins.splitOn ";").filterMap parseQfWin
      if which == "open" then
        renderQfFrame (Tuned.Quickfix.open' (panel == "1") ws)
      else
        renderQfFrame (Tuned.Quickfix.close' (panel == "1") (tabs == "1") ws)
  | _ => "?"

def parsePairs (sep : String) (text : String) : List (String × String) :=
  if text.isEmpty then []
  else (text.splitOn ",").filterMap fun item =>
    match item.splitOn sep with
    | [a, b] => some (a, b)
    | _ => none

/-- `known\tstamps\tcache\trows\tnames`; a stamp is `path=mtime:size`, a row
`name|doc|path|mtime|size`, rows joined with `;`. -/
def renderWorkerSeed (line : String) : String :=
  match splitTabs line with
  | [known, stamps, cache, rows, names] =>
      let knownNames := known.splitOn ","
      let current := parsePairs "=" stamps
      let start : Tuned.WorkerSeed.Cache := ⟨parsePairs "=" cache⟩
      let parsed : List (List Tuned.WorkerSeed.Value) :=
        if rows.isEmpty then [] else (rows.splitOn ";").map fun row =>
          match row.splitOn "|" with
          | [name, doc, path, mtime, size] =>
              match mtime.toInt?, size.toInt? with
              | some m, some s => [.str name, .str doc, .str path, .int m, .int s]
              | _, _ => []
          | _ => []
      let result := Tuned.WorkerSeed.seed (fun n => knownNames.contains n)
        (fun path m s => current.contains (path, s!"{m}:{s}")) parsed start
      let found := (names.splitOn ",").map fun n =>
        s!"{n}={(Tuned.WorkerSeed.find n result.2).getD "-"}"
      s!"{result.1}|" ++ ",".intercalate found
  | _ => "?"

/-- `reserved keys\tmaps`: maps joined with `;`, bindings with `,`, each
`event:command` or `event:-`. -/
def renderCollect (line : String) : String :=
  match splitTabs line with
  | [reserved, maps] =>
      let keys := (reserved.splitOn ",").filterMap String.toInt?
      let parsed := (maps.splitOn ";").map fun map =>
        (parsePairs ":" map).filterMap fun (event, command) =>
          event.toInt?.map fun e =>
            (e, if command == "-" then none else some command)
      let entries := (Tuned.HelpEntries.collect (fun k => keys.contains k) parsed).map
        fun (k, c) => s!"{k}:{c}"
      if entries.isEmpty then "none" else ",".intercalate entries
  | _ => "?"

def renderLoader (line : String) : String :=
  let parse : String → Option Tuned.Composition.Loader.Event
    | "begin" => some .begin
    | "stop" => some .stop
    | "show" => some .show
    | "hide" => some .hide
    | "limit" => some .limit
    | "directStart" => some .directStart
    | "directStop" => some .directStop
    | _ => none
  let render (s : Tuned.Composition.Loader.State) : String :=
    let slot := match s.slot with
      | .idle => "idle"
      | .waiting => "waiting"
      | .shown => "shown"
      | .lingering => "lingering"
    let bit (b : Bool) := if b then "1" else "0"
    s!"{slot},{bit s.ticking},{bit s.drawn},{bit s.other}"
  match (line.splitOn ",").mapM parse with
  | none => "?"
  | some events =>
      let (_, out) := events.foldl
        (fun (state, out) event =>
          let next := Tuned.Composition.Loader.step state event
          (next, out ++ [render next]))
        (Tuned.Composition.Loader.start, ([] : List String))
      ";".intercalate out

/-- `width, block, branch, name, mark, loader, icon` → the loader's end. -/
def renderColumns (line : String) : String :=
  match (splitTabs line).mapM String.toNat? with
  | some [width, block, branch, name, mark, loader, icon] =>
      toString (Tuned.Composition.Width.Design.loaderEnd
        ⟨block, branch, name, mark, loader, icon⟩ width)
  | _ => "?"

/-! Fields are separated by tabs, list items by U+001F, and a newline or a
tab inside a field is written `\n` or `\t`. -/

def unescape (s : String) : String := (s.replace "\\n" "\n").replace "\\t" "\t"
def items (s : String) : List String := if s.isEmpty then [] else s.splitOn "\x1f"
def joined (l : List (List Char)) : String :=
  "\x1f".intercalate (l.map String.ofList)

def renderAge (line : String) : String :=
  match line.toNat? with
  | none => "?"
  | some ms =>
      let tenths (t : Nat) := s!"{t / 10}.{t % 10}"
      match Tuned.JobsAge.ageShownFixed ms with
      | .seconds t => tenths t ++ "s"
      | .minutes m => s!"{m}m"
      | .hours t => tenths t ++ "h"

def renderDiffPath (line : String) : String :=
  match Tuned.GitDiffPath.diffPath line.toList with
  | some path => "some:" ++ String.ofList path
  | none => "none"

def renderTrim (line : String) : String :=
  "<" ++ String.ofList (Tuned.LookupClean.trimNew line.toList) ++ ">"

/-- Tokens `(` and `)` open and close a section; a number is a tag. -/
partial def parseEntries : List String →
    List Tuned.TagbarFlatten.Entry × List String
  | [] => ([], [])
  | ")" :: rest => ([], rest)
  | "(" :: rest =>
      let (inner, after) := parseEntries rest
      let (more, left) := parseEntries after
      (.section 0 inner :: more, left)
  | n :: rest =>
      let (more, left) := parseEntries rest
      (.tag (n.toNat?.getD 0) :: more, left)

def renderTagbar (line : String) : String :=
  let tokens := (line.splitOn " ").filter (· ≠ "")
  ",".intercalate
    ((Tuned.TagbarFlatten.newFlat (parseEntries tokens).1).map toString)

def renderClip (line : String) : String :=
  match splitTabs line with
  | [limit, text] =>
      let lines := ((unescape text).splitOn "\n").map String.toList
      let out := Tuned.DiredPreview.clip lines (limit.toNat?.getD 0)
      ("\n".intercalate (out.map String.ofList)).replace "\n" "\\n"
  | _ => "?"

def renderLabel (line : String) : String :=
  match line.toNat? with
  | some n => String.ofList (Tuned.GitPorcelain.label (Char.ofNat n))
  | none => "?"

/-- Records joined by U+001F, the branch header already left out. -/
def renderStatus (line : String) : String :=
  let (staged, unstaged, untracked) :=
    Tuned.GitPorcelain.go ((items line).map String.toList)
  let show' (es : List Tuned.GitPorcelain.Entry) := "\x1f".intercalate
    (es.map fun e => String.ofList e.label ++ "=" ++ String.ofList e.path)
  s!"{show' staged}|{show' unstaged}|{show' untracked}"

def renderSubject (line : String) : String :=
  "<" ++ (String.ofList
    (Tuned.GitPorcelain.subjectTabs (unescape line).toList)).replace "\t" "\\t" ++ ">"

def renderSplit (line : String) : String :=
  let lines := ((unescape line).splitOn "\n").map String.toList
  let (header, hunks) := Tuned.GitShow.splitDiff lines
  s!"{joined header}|" ++ "\x1e".intercalate (hunks.map joined)

/-- `text\tword` → the 1-based position `tuned-spell--locate-words` gives. -/
def renderSpell (line : String) : String :=
  match splitTabs line with
  | [text, word] =>
      match Tuned.SpellLocate.locateFixed text.toList word.toList 0
          text.toList.length with
      | some i => toString (i + 1)
      | none => "none"
  | _ => "?"

/-- Events `request`, `cancel`, `kill` and a number, the end flow of that
request; after each, `<current>/<delivered, newest first>`. -/
def renderResults (line : String) : String :=
  let parse : String → Option Tuned.Composition.Results.Event
    | "request" => some .request
    | "cancel" => some .cancel
    | "kill" => some .killBuffer
    | n => n.toNat?.map .finish
  match (line.splitOn ",").mapM parse with
  | none => "?"
  | some events =>
      let render (s : Tuned.Composition.Results.State) : String :=
        let current := match s.current with
          | some n => toString n
          | none => "-"
        current ++ "/" ++ ".".intercalate (s.delivered.map toString)
      let (_, out) := events.foldl
        (fun (state, out) event =>
          let next := Tuned.Composition.Results.step state event
          (next, out ++ [render next]))
        (Tuned.Composition.Results.start, ([] : List String))
      ";".intercalate out

/-- Events `write`, `done`, `refresh` and `render`; after each,
`<writes>,<label>`. -/
def renderGitLabel (line : String) : String :=
  let parse : String → Option Tuned.GitStatusFlow.Label.Event
    | "write" => some .write
    | "done" => some .writeDone
    | "refresh" => some .refresh
    | "render" => some .render
    | _ => none
  match (line.splitOn ",").mapM parse with
  | none => "?"
  | some events =>
      let render (s : Tuned.GitStatusFlow.Label.State) : String :=
        let label := match s.label with
          | .off => "off"
          | .queue => "queue"
          | .refreshing => "refreshing"
        s!"{s.writes},{label}"
      let (_, out) := events.foldl
        (fun (state, out) event =>
          let next := Tuned.GitStatusFlow.Label.step true state event
          (next, out ++ [render next]))
        (Tuned.GitStatusFlow.Label.start, ([] : List String))
      ";".intercalate out

/-- Events `maximize`, `close`, `toggle` and a file number to visit; after
each, `<mode>,<file in the editing window, or tool>`. -/
def renderPanelFill (line : String) : String :=
  let parse : String → Option Tuned.PanelFill.Event
    | "maximize" => some .maximize
    | "close" => some .closeFull
    | "toggle" => some .toggle
    | n => n.toNat?.map .visit
  match (line.splitOn ",").mapM parse with
  | none => "?"
  | some events =>
      let render (s : Tuned.PanelFill.State) : String :=
        let inside (sh : Option Nat) := match sh with
          | some n => toString n
          | none => "tool"
        match s.mode with
        | .open' => s!"open,{s.file}"
        | .hidden => s!"hidden,{s.file}"
        | .filled sh _ => s!"filled,{inside sh}"
        | .lost sh _ => s!"lost,{inside sh}"
      let (_, out) := events.foldl
        (fun (state, out) event =>
          let next := Tuned.PanelFill.step true state event
          (next, out ++ [render next]))
        (Tuned.PanelFill.start, ([] : List String))
      ";".intercalate out

def parsePad (line : String) : Option (Nat × String) :=
  match splitTabs line with
  | [width, text] => (parseNat width).map fun n => (n, text)
  | _ => none

def renderPad (width : Nat) (text : String) : String :=
  let out := Tuned.Gblame.pad Tuned.TextWidth.charWidth text.toList width
  s!"{String.ofList out}\t{Tuned.Gblame.width Tuned.TextWidth.charWidth out}"

/-- U+001F separates the porcelain lines of one case. -/
def renderBlame (text : String) : String :=
  let records := Tuned.Gblame.parse (text.splitOn "\x1f")
  if records.isEmpty then "none"
  else
    ";".intercalate (records.map fun record =>
      let author := record.author.getD "?"
      let time := match record.time with
        | some t => toString t
        | none => "-"
      s!"{record.line},{record.hash},{author},{time}")

/-- Refreshes separated by `;`, each `label:pos,…` or `-` for no tags; after
each, `<drawn again>|<positions>`. -/
def renderTagbarRefresh (line : String) : String :=
  let tag (text : String) : Option Tuned.TagbarRefresh.Tag :=
    match text.splitOn ":" with
    | [label, pos] => pos.toNat?.map fun n => ⟨label, n⟩
    | _ => none
  let input (text : String) : Option Tuned.TagbarRefresh.Input :=
    if text = "-" then some ⟨"", []⟩
    else ((text.splitOn ",").mapM tag).map fun tags => ⟨"", tags⟩
  match (line.splitOn ";").mapM input with
  | none => "?"
  | some inputs =>
      let (_, out) := inputs.foldl
        (fun (state, out) i =>
          let (next, drawn) := Tuned.TagbarRefresh.step state i
          let positions := ",".intercalate (next.positions.map toString)
          (next, out ++ [s!"{if drawn then 1 else 0}|{positions}"]))
        (Tuned.TagbarRefresh.start, ([] : List String))
      ";".intercalate out

/-- Records `line,hash,author,time` separated by `;`, `-` for no time. -/
def renderBlameComplete (line : String) : String :=
  let record (text : String) : Option Tuned.Gblame.Record :=
    match text.splitOn "," with
    | [n, hash, author, time] =>
        n.toNat?.map fun n => ⟨n, hash, some author, time.toNat?⟩
    | _ => none
  match (line.splitOn ";").mapM record with
  | none => "?"
  | some records =>
      ";".intercalate ((Tuned.Gblame.complete records).map fun r =>
        let time := match r.time with
          | some t => toString t
          | none => "-"
        s!"{r.line},{r.hash},{r.author.getD "?"},{time}")

/-- `<files>|<event>;…` with events `tN`, `a` and `rN.N…`; after each event one
`<expanded><loaded>` pair per file. -/
def renderStatusLazy (line : String) : String :=
  let event (text : String) : Option Tuned.GitStatusLazy.Event :=
    if text = "a" then some .toggleAll
    else
      let rest := (text.drop 1).toString
      if text.startsWith "t" then rest.toNat?.map .toggle
      else if text.startsWith "r" then
        if rest.isEmpty then some (.refresh [])
        else ((rest.splitOn ".").mapM String.toNat?).map .refresh
      else none
  match line.splitOn "|" with
  | [count, events] =>
      match count.toNat?, (events.splitOn ";").mapM event with
      | some n, some events =>
          let bit (b : Bool) := if b then "1" else "0"
          let (_, out) := events.foldl
            (fun (state, out) e =>
              let next := Tuned.GitStatusLazy.step state e
              let row := ",".intercalate (next.map fun f => bit f.expanded ++ bit f.loaded)
              (next, out ++ [row]))
            (Tuned.GitStatusLazy.start n, ([] : List String))
          ";".intercalate out
      | _, _ => "?"
  | _ => "?"

/-- One `stable listed` pair of bits per directory; the numbers kept. -/
def renderLoadPath (line : String) : String :=
  let dirs := (line.splitOn ",").zipIdx
  let stable (d : String × Nat) : Bool := d.1.startsWith "1"
  let listed (d : String × Nat) : Bool := d.1.endsWith "1"
  ",".intercalate ((Tuned.LoadPathFilter.filter stable listed dirs).map fun d => toString d.2)

def decodeNewlines (text : String) : String := text.replace "\\n" "\n"

def renderOrgTail (line : String) : String :=
  match splitTabs line with
  | [count, text] =>
      match parseNat count with
      | some n =>
          let lines := Tuned.OrgBabelOutput.tail (decodeNewlines text).toList n
          s!"{lines.length}|" ++ "\x1f".intercalate (lines.map String.ofList)
      | none => "?"
  | _ => "?"

def renderOrgFormat (line : String) : String :=
  match splitTabs line with
  | [count, text] =>
      match parseNat count with
      | some n =>
          let lines := ((if text.isEmpty then [""] else text.splitOn "\x1f").take n).map String.toList
          s!"{lines.length}|" ++
            (String.ofList (Tuned.OrgBabelOutput.formatLines lines)).replace "\n" "\\n"
      | none => "?"
  | _ => "?"

def parseWorkerValue (text : String) : Option Tuned.WorkerSeed.Value :=
  if text.startsWith "s:" then
    some (.str (String.ofList (text.toList.drop 2)))
  else if text.startsWith "i:" then
    ((String.ofList (text.toList.drop 2)).toInt?).map .int
  else
    none

def renderWorkerRow (line : String) : String :=
  match splitTabs line with
  | [] => "?"
  | count :: fields =>
      match parseNat count with
      | some n =>
          let texts := if n = 0 then [] else fields.take n
          match texts.mapM parseWorkerValue with
          | some row => if Tuned.WorkerSeed.validRow row then "1" else "0"
          | none => "?"
      | none => "?"

def parseHelpSpec (text : String) : Option Tuned.HelpEntries.Spec :=
  match text.splitOn "," with
  | [key, description, command] =>
      some ⟨key, description, command⟩
  | _ => none

def parseHelpGroup (text : String) : Option Tuned.HelpEntries.Group :=
  match text.splitOn ":" with
  | [title, specs] =>
      match (if specs.isEmpty then some [] else
        (specs.splitOn "|").mapM parseHelpSpec) with
      | some parsed => some ⟨title, parsed⟩
      | none => none
  | _ => none

def renderHelpItem (item : Tuned.HelpEntries.Item) : String :=
  s!"{item.group},{item.key},{item.description},{item.command}"

def renderHelpItems (line : String) : String :=
  match splitTabs line with
  | [count, text] =>
      match parseNat count with
      | some n =>
          let groups := if n = 0 then [] else (text.splitOn ";").take n
          match groups.mapM parseHelpGroup with
          | some parsed =>
              let items := Tuned.HelpEntries.writtenItems parsed
              s!"{items.length}|" ++
                ";".intercalate (items.map renderHelpItem)
          | none => "?"
      | none => "?"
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

open Tuned.FunctionKeys in
def fkeyTool : Char → Option Tool
  | 's' => some .shell | 'f' => some .files | 't' => some .tags
  | 'g' => some .git | _ => none

open Tuned.FunctionKeys in
def fkeySide : Char → Option Side
  | 'l' => some .left | 'b' => some .bottom | 'r' => some .right | _ => none

/-- A window is four characters: tool, side, panel, filling the frame. -/
def fkeyWin (s : String) : Option Tuned.FunctionKeys.Win :=
  match s.toList with
  | [t, d, p, m] =>
      some { tool := fkeyTool t, side := fkeySide d, panel := p == '1',
             max := m == '1' }
  | _ => none

open Tuned.FunctionKeys in
def fkeyShow (w : Win) : String :=
  let t := match w.tool with
    | some .shell => "s" | some .files => "f" | some .tags => "t"
    | some .git => "g" | none => "-"
  let d := match w.side with
    | some .left => "l" | some .bottom => "b" | some .right => "r"
    | none => "-"
  s!"{t}{d}{if w.panel then 1 else 0}{if w.max then 1 else 0}"

/-- `home` is the author's layout, which `config.el` shares. -/
def fkeyRun (line : String) : String :=
  open Tuned.FunctionKeys in
  match splitTabs line with
  | [crowded, key, windows] =>
      match key.toList.head?.bind fkeyTool with
      | some t =>
          let home : Tool → Side := fun
            | .files | .tags => .left | .shell => .bottom | .git => .right
          let ws := (windows.splitOn ",").filterMap fkeyWin
          String.intercalate ","
            ((press home (crowded == "1") t ws).map fkeyShow)
      | none => "bad case"
  | _ => "bad case"

open Tuned.AsyncEshell Tuned.AsyncEshellCall in
def eshellEvent (text : String) : Option Tuned.AsyncEshellCall.Event :=
  match text.splitOn ":" with
  | ["s", c] => some (.core (.submit c))
  | ["o", e, i, t] =>
      some (.core (.output (e.toNat?.getD 0) (i.toNat?.getD 0) t))
  | ["d", e, i, d] =>
      some (.core (.done (e.toNat?.getD 0) (i.toNat?.getD 0) d))
  | ["c", e, i, n] => some (.call (e.toNat?.getD 0) (i.toNat?.getD 0) n)
  | ["f"] => some .fire
  | ["k", w] =>
      some (.core (.stop (if w == "died" then .died else .interrupted)))
  | _ => none

open Tuned.AsyncEshell Tuned.AsyncEshellCall in
def eshellRun (line : String) : String :=
  -- The test offers `a` and `b`.
  let shell := Tuned.AsyncEshellCall.run (fun n => n == "a" || n == "b")
    (Tuned.AsyncEshellCall.init "/") ((splitTabs line).filterMap eshellEvent)
  let s := shell.core
  let status : Status → String
    | .running => "running" | .ok => "ok" | .interrupted => "interrupted"
    | .died => "died"
  let blocks := String.intercalate ";" (s.blocks.map fun b =>
    s!"{b.id},{String.join b.out},{status b.status}")
  let running := match s.running with | some i => toString i | none => "-"
  let queue := String.intercalate "," (s.queue.map fun q => toString q.1)
  let waiting := String.intercalate "," shell.pending
  let ran := String.intercalate "," shell.ran
  s!"{blocks}|{running}|{queue}|{s.epoch}|{s.cwd}|{waiting}|{ran}"

open Tuned.AsyncEshellRoute in
def routeWord (bits : String) : Option Word :=
  match bits.toList.map (· == '1') with
  | [u, w, b, p, t] => some ⟨u, w, b, p, t⟩
  | _ => none

open Tuned.AsyncEshellRoute in
def routeRun (line : String) : String :=
  match splitTabs line with
  | lisp :: pipe :: words =>
      match route ⟨words.filterMap routeWord, lisp == "1", pipe == "1"⟩ with
      | .worker => "worker"
      | .spawn => "spawn"
  | _ => "bad case"

open Tuned.AsyncEshellWorld in
def screenRun (line : String) : String :=
  let decode (c : Char) := if c = 'n' then '\n' else if c = 'r' then '\r' else c
  let s := (splitTabs line).foldl
    (fun s piece => feed s (piece.toList.map decode)) blank
  String.ofList ((text s).map fun c => if c = '\n' then 'n' else c)

open Tuned.AsyncEshellWorld in
def chainRun (line : String) : String :=
  match splitTabs line with
  | ok :: parts =>
      let chain := parts.filterMap fun p =>
        match p.toList with
        | ';' :: r => some (Op.seq, String.ofList r)
        | '&' :: r => some (Op.and, String.ofList r)
        | 'o' :: r => some (Op.or, String.ofList r)
        | _ => none
      match next (ok == "1") chain with
      | some (part, rest) => s!"{part}\t{rest.length}"
      | none => "none"
  | _ => "bad case"

open Tuned.AsyncEshellScan in
def scanRun (line : String) : String :=
  let chars := line.toList.map fun c =>
    if c = 'N' then '\n' else if c = 'T' then '\t' else c
  -- Every case starts with `^`, so that an empty one is still a line.
  let out := scan start 0 (chars.drop 1)
  let kind : Kind → String
    | .seq => "seq" | .and => "and" | .or => "or" | .pipe => "pipe"
    | .amp => "amp"
  String.intercalate "," (out.marks.map fun m => s!"{m.pos}:{kind m.kind}:{m.depth}")
    ++ "|" ++ String.intercalate "," (out.comments.map toString)

open Tuned.AsyncEshellInput in
def keysRun (line : String) : String :=
  -- Every case starts with `^`, so that no arguments is still a line.
  let args := (line.toList.drop 1).map fun
    | 'o' => Arg.option
    | 'd' => Arg.dash
    | 'D' => Arg.dashDash
    | _ => Arg.file
  if reads args then "1" else "0"

def main (args : List String) : IO Unit := do
  let (command, rest) := match args with
    | c :: r => (c, r)
    | [] => ("", [])
  let text ← readInput rest
  match command with
  | "eshell" =>
      runLines text fun line => IO.println (eshellRun line)
  | "route" =>
      runLines text fun line => IO.println (routeRun line)
  | "screen" =>
      runLines text fun line => IO.println (screenRun line)
  | "chain" =>
      runLines text fun line => IO.println (chainRun line)
  | "keys" =>
      runLines text fun line => IO.println (keysRun line)
  | "scan" =>
      runLines text fun line => IO.println (scanRun line)
  | "fkeys" =>
      runLines text fun line => IO.println (fkeyRun line)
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
  | "head" => runLines text fun line => IO.println (renderHead line)
  | "escape" =>
      runLines text fun line =>
        IO.println (String.ofList (Tuned.Modeline.escape line.toList))
  | "typename" =>
      runLines text fun line =>
        IO.println (String.ofList (Tuned.Modeline.typeName line.toList))
  | "fit" => runLines text fun line => IO.println (renderFit line)
  | "state" => runLines text fun line => IO.println (renderState line)
  | "slot" => runLines text fun line => IO.println (renderSlot line)
  | "parity" =>
      for block in text.splitOn "===\n" do
        for line in parityReport block do
          IO.println line
        IO.println "end"
  | "workerseed" => runLines text fun line => IO.println (renderWorkerSeed line)
  | "helpcollect" => runLines text fun line => IO.println (renderCollect line)
  | "loader" => runLines text fun line => IO.println (renderLoader line)
  | "columns" => runLines text fun line => IO.println (renderColumns line)
  | "age" => runLines text fun line => IO.println (renderAge line)
  | "diffpath" => runLines text fun line => IO.println (renderDiffPath line)
  | "trimtail" => runLines text fun line => IO.println (renderTrim line)
  | "statuslazy" =>
      runLines text fun line => IO.println (renderStatusLazy line)
  | "loadpath" => runLines text fun line => IO.println (renderLoadPath line)
  | "tagbarrefresh" =>
      runLines text fun line => IO.println (renderTagbarRefresh line)
  | "blamecomplete" =>
      runLines text fun line => IO.println (renderBlameComplete line)
  | "tagbar" => runLines text fun line => IO.println (renderTagbar line)
  | "clip" => runLines text fun line => IO.println (renderClip line)
  | "label" => runLines text fun line => IO.println (renderLabel line)
  | "status" => runLines text fun line => IO.println (renderStatus line)
  | "subject" => runLines text fun line => IO.println (renderSubject line)
  | "splitdiff" => runLines text fun line => IO.println (renderSplit line)
  | "spell" => runLines text fun line => IO.println (renderSpell line)
  | "results" => runLines text fun line => IO.println (renderResults line)
  | "gitlabel" => runLines text fun line => IO.println (renderGitLabel line)
  | "panelfill" => runLines text fun line => IO.println (renderPanelFill line)
  | "open" => runLines text fun line => IO.println (renderOpen line)
  | "adopt" => runLines text fun line => IO.println (renderAdopt line)
  | "left" => runLines text fun line => IO.println (renderLeft line)
  | "qf" => runLines text fun line => IO.println (renderQf line)
  | "pad" =>
      runLines text fun line =>
        match parsePad line with
        | some (width, input) => IO.println (renderPad width input)
        | none => IO.println "?"
  | "blame" => runLines text fun line => IO.println (renderBlame line)
  | "orgtail" => runLines text fun line => IO.println (renderOrgTail line)
  | "orgformat" => runLines text fun line => IO.println (renderOrgFormat line)
  | "workerrow" => runLines text fun line => IO.println (renderWorkerRow line)
  | "helpprintable" =>
      runLines text fun line =>
        match line.toInt? with
        | some event => IO.println (if Tuned.HelpEntries.printable event then "1" else "0")
        | none => IO.println "?"
  | "helpitems" => runLines text fun line => IO.println (renderHelpItems line)
  | "qfname" =>
      -- A name per line, its newlines written as a backslash and an n.
      runLines text fun line =>
        match Tuned.Quickfix.readBack (line.replace "\\n" "\n").toList with
        | some search => IO.println ("some:" ++ String.ofList search)
        | none => IO.println "none"
  | _ => IO.println "unknown command"
