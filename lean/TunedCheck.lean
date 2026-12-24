import Tuned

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
* `input`    — `<state> <op> …`, op a state, `off`, `f2` or `preload` → `<cur><pops><report>` after each op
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
* `leanparts`— `<name>` → `<part>|<part>...`
* `leanjump` — `<events>\t<k>\t<name>\t<events>` → `<place>:<full name>,...`
* `leanvisible`— `<events>\t<k>\t<name>` → `<place>,...|<opened>,...`
* `leansig`  — `<text, newline as ~>` → `<length of the head>`
* `leanstring`— `<line>` → whether a string is open at its end
* `orgtail`  — `<count>\t<text, newline as \\n>` → `<n>|` and the last lines
* `orgformat`— `<n>\t<lines joined with U+001F>` → `<n>|` and the text, newline as `\\n`
* `workerrow`— `<n>\t<s:text and i:number fields>` → `<0/1>`
* `helpprintable`— `<event>` → `<0/1>`
* `helpitems`— `<n>\t<titles and specs>` → `<n>|` and the flattened items
* `asyncprogram`— `<usable>\t<bare>\t<budget>\t<form>` → `fast` or `emacs`; a form is written in prefix order:
  `d` data, `x` unprintable, `s` and six bits, `c` car cdr, `v<n>` elements
* `workerseed`— `<known>\t<stamps>\t<cache>\t<rows>\t<names>` → `<added>|` and each name's doc
* `helpcollect`— `<reserved>\t<maps>` → `<key>:<command>,...`
* `fkeys`    — `<crowded 0/1>\t<tool>\t<windows>` → the windows after the press
-/

namespace Tuned.Check

def splitTabs (line : String) : List String := line.splitOn "\t"

def parseNat (s : String) : Option Nat := s.toNat?

def parseInt (s : String) : Option Int := s.toInt?

def renderBit (b : Bool) : String := if b then "1" else "0"

/-- `-` stands for nothing. -/
def renderOption {α : Type} [ToString α] (value : Option α) : String :=
  value.elim "-" toString

/-- What `show'` says of the state after each event, in order. -/
def traceBy {σ ε : Type} (step : σ → ε → σ) (show' : σ → String) :
    σ → List ε → List String
  | _, [] => []
  | state, event :: rest =>
      let next := step state event
      show' next :: traceBy step show' next rest

/-- Read comma-separated events and show the state after each, joined by `;`;
`?` when an event cannot be read. -/
def renderTrace {σ ε : Type} (parse : String → Option ε) (step : σ → ε → σ)
    (show' : σ → String) (start : σ) (line : String) : String :=
  match (line.splitOn ",").mapM parse with
  | some events => ";".intercalate (traceBy step show' start events)
  | none => "?"

def renderTruncate (line : String) : String :=
  match splitTabs line with
  | [width, text] =>
      match parseNat width with
      | some width =>
          let out := Tuned.TextWidth.truncate text.toList width
          s!"{String.ofList out}\t{Tuned.TextWidth.textWidth out}"
      | none => "?"
  | _ => "?"

def renderWrap (line : String) : String :=
  match splitTabs line with
  | [index, delta, count] =>
      match parseInt index, parseInt delta, parseNat count with
      | some i, some d, some n => toString (Tuned.WrapIndex.move i d n)
      | _, _, _ => "?"
  | _ => "?"

def renderWindow (line : String) : String :=
  match (splitTabs line).mapM parseInt with
  | some [index, height, count] =>
      let rows := Tuned.CompletionWindow.menuRows height count
      let first := Tuned.CompletionWindow.firstRow index rows count
      s!"{first}\t{rows}"
  | _ => "?"

def renderCompose (line : String) : String :=
  match splitTabs line with
  | [column, row, text] =>
      match parseNat column with
      | some n =>
          "[" ++ String.ofList (Tuned.OverlayMenu.compose text.toList n row.toList) ++ "]"
      | none => "?"
  | _ => "?"

def renderSide (line : String) : String :=
  match splitTabs line with
  | [wanted, row, below] =>
      match parseInt wanted, parseInt row, parseInt below with
      | some w, some r, some b =>
          let (above, rows) := Tuned.OverlayMenu.side w r b
          s!"{renderBit above}\t{rows}"
      | _, _, _ => "?"
  | _ => "?"

/-- A case line cannot hold a tab, so `>` stands for one. -/
def renderExpand (line : String) : String :=
  match splitTabs line with
  | [column, tab, mask, text] =>
      match parseNat column, parseNat tab with
      | some c, some t =>
          let chars := text.toList.map fun x => if x == '>' then '\t' else x
          let seen := chars.zip (mask.toList.map (· == '1'))
          "[" ++ String.ofList (Tuned.OverlayMenu.expand t c seen) ++ "]"
      | _, _ => "?"
  | _ => "?"

def renderCover (line : String) : String :=
  match splitTabs line with
  | [column, rows, lines] =>
      match parseNat column with
      | some n =>
          let split := fun (s : String) => (s.splitOn "|").map String.toList
          let drawn := Tuned.OverlayMenu.cover n (split lines) (split rows)
          "|".intercalate (drawn.map String.ofList)
      | none => "?"
  | _ => "?"

def renderBinary (line : String) : String :=
  match splitTabs line with
  | [nul, total, found] =>
      match parseNat total, parseNat found with
      | some t, some f => renderBit (Tuned.DiredBinary.binaryText (nul == "1") t f)
      | _, _ => "?"
  | _ => "?"

def renderRecent (line : String) : String :=
  match splitTabs line with
  | [count, flags] =>
      match parseNat count with
      | some n =>
          let entries := (flags.toList.map (· == '1')).zipIdx
          let chosen := Tuned.StartupRecent.recent (·.1) n entries
          ",".intercalate (chosen.map fun e => toString e.2)
      | none => "?"
  | _ => "?"

def bits (line : String) : List Bool := (splitTabs line).map (· == "1")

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
  " ".intercalate (traceBy (fun l op => Tuned.Modeline.step op l) renderLine
    ⟨false, none, false⟩ ops)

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

/-- `<modes, the major mode first>\t<file 0/1>\t<name>` → the role. -/
def renderRole (line : String) : String :=
  match splitTabs line with
  | [modes, file, name] =>
      Tuned.WindowRole.role Tuned.WindowRole.tools
        ⟨modes.splitOn ",", name, file == "1"⟩
  | _ => "?"

/-- `<window width>\t<text width>\t<window height>` → `<blanks>\t<rows>`. -/
def renderCenter (line : String) : String :=
  match (splitTabs line).mapM parseNat with
  | some [width, text, height] =>
      s!"{Tuned.CenterLoader.pad width text}\t{Tuned.CenterLoader.row height}"
  | _ => "?"

/-- `LISTED;FOUND;CENTER`, each `0` or `1`; where reveal puts point. -/
def renderReveal (line : String) : String :=
  match line.splitOn ";" with
  | [listed, found, center] =>
      let bit (s : String) := s == "1"
      match Tuned.DiredReveal.plan (bit listed) (bit found) (bit center) with
      | some .focus => "focus"
      | some .focusCenter => "focus-center"
      | some .goto => "goto"
      | some .gotoCenter => "goto-center"
      | none => "-"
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
    s!"{slot},{renderBit s.ticking},{renderBit s.drawn},{renderBit s.other}"
  renderTrace parse Tuned.Composition.Loader.step render
    Tuned.Composition.Loader.start line

/-- `width, block, branch, name, mark, loader, busy, narrow, icon` → the end
of the loader and the marks. -/
def renderColumns (line : String) : String :=
  match (splitTabs line).mapM String.toNat? with
  | some [width, block, branch, name, mark, loader, busy, narrow, icon] =>
      toString (Tuned.ModelineBusy.lineEnd
        ⟨⟨block, branch, name, mark, loader, icon⟩, busy, narrow⟩ width)
  | _ => "?"

/-- Events of one org buffer → `mode listed spinning` after each. -/
def renderBusy (line : String) : String :=
  let parse : String → Option Tuned.ModelineBusy.Event
    | "enable" => some .enable
    | "disable" => some .disable
    | "slice" => some (.slice false)
    | "finish" => some (.slice true)
    | "major" => some .major
    | _ => none
  let render (b : Tuned.ModelineBusy.Buffer) : String :=
    s!"{renderBit b.mode},{renderBit b.listed},{renderBit b.spinning}"
  renderTrace parse (fun b event => Tuned.ModelineBusy.fixed event b) render
    Tuned.ModelineBusy.start line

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

def renderDocToken (line : String) : String :=
  match line.splitOn "\t" with
  | [toks, point, text] =>
      let toks := (toks.splitOn " ").map String.toList
      match Tuned.LeanDoc.tokenAt toks text.toList point.toNat! with
      | some (i, j) => s!"{i} {j}"
      | none => "none"
  | _ => "?"

/-- Rows are `category,token,documented,number`. -/
def parseDocRow (s : String) : Option Tuned.LeanDoc.Row :=
  match s.splitOn "," with
  | [c, token, documented, n] =>
      let cat : Option Tuned.LeanDoc.Cat :=
        match c with
        | "tactic" => some .tactic | "conv" => some .conv | "term" => some .term
        | "command" => some .command | "attr" => some .attr
        | "basic" => some .basic | "type" => some .type | "decl" => some .decl | _ => none
      cat.map fun cat =>
        ⟨cat, token.toList, n, if documented == "1" then "d" else ""⟩
  | _ => none

def renderDocEntries (line : String) : String :=
  match line.splitOn "\t" with
  | [token, here, rows] =>
      match parseDocRow (here ++ ",x,1,0") with
      | some h =>
          let table := (rows.splitOn " ").filterMap parseDocRow
          -- Never an empty line: the test drops those.
          String.intercalate " "
            ("=" :: (Tuned.LeanDoc.entries table token.toList h.cat).map (·.kind))
      | none => "?"
  | _ => "?"

def parseDocEvent (s : String) : Option Tuned.LeanDoc.Event :=
  match s.splitOn ":" with
  | ["a"] => some .ask
  | ["d", v, here] => some (.disk v.toNat! (here == "1"))
  | ["p", v, q] => some (.press v.toNat! q.toList)
  | ["b", v] => some (.built v.toNat!)
  | ["f", v] => some (.failed v.toNat!)
  | _ => none

def renderDocRun (line : String) : String :=
  let s := Tuned.LeanDoc.run ((line.splitOn " ").filterMap parseDocEvent)
  let nums (l : List Nat) := String.intercalate "," (l.map toString)
  let pair (p : Option (Nat × List Char)) :=
    match p with
    | some (v, q) => s!"{v}/{String.ofList q}"
    | none => "-"
  let shown := match s.shown with
    | some (f, t, q) => s!"{f}/{t}/{String.ofList q}"
    | none => "-"
  s!"{nums s.cached};{nums s.building};{pair s.waiting};{shown};{pair s.asked}"

def parseNavEvent (s : String) : Option Tuned.LeanDocNav.Event :=
  match s.splitOn ":" with
  | ["a", v, t] => some (.ask v.toNat! t.toList)
  | ["r", v, t] => some (.arrive v.toNat! t.toList)
  | ["f", t, p] => some (.follow t.toList p.toNat!)
  | ["b"] => some .goBack
  | ["c"] => some .close
  | _ => none

/-- Everything is documented but `u`, and `y` in the toolchain 1. -/
def navHas (v : Nat) (t : List Char) : Bool :=
  t != ['u'] && !(v == 1 && t == ['y'])

def renderDocNav (line : String) : String :=
  let s := Tuned.LeanDocNav.run navHas ((line.splitOn " ").filterMap parseNavEvent)
  let page (p : Tuned.LeanDocNav.Page) := s!"{p.ver}/{String.ofList p.tok}/{p.point}"
  let cur := match s.cur with | some p => page p | none => "-"
  let pending := match s.pending with
    | some (v, t) => s!"{v}/{String.ofList t}"
    | none => "-"
  s!"{cur};{String.intercalate "," (s.back.map page)};{pending}"

/-- Lines are `mark|body`, separated by tabs. -/
def parseFillLine (s : String) : Option Tuned.LeanDocFill.Line :=
  match s.splitOn "|" with
  | [m, body] =>
      let mark : Option Tuned.LeanDocFill.Mark :=
        match m with
        | "blank" => some .blank | "fence" => some .fence | "item" => some .item
        | "heading" => some .heading | "text" => some .text | "deep" => some .deep
        | _ => none
      mark.map (⟨·, body⟩)
  | _ => none

def renderDocFill (line : String) : String :=
  let name : Tuned.LeanDocFill.Mark → String
    | .blank => "blank" | .fence => "fence" | .item => "item"
    | .heading => "heading" | .text => "text" | .deep => "deep" | .code => "code"
  let blocks := Tuned.LeanDocFill.join ((line.splitOn "\t").filterMap parseFillLine)
  String.intercalate "\t"
    ("=" :: blocks.map fun b =>
      name b.mark ++ "|" ++ String.intercalate "/" (b.parts.map (·.body)))

def parsePEvent (s : String) : Option Tuned.LeanDocPrefetch.PEvent :=
  match s.splitOn ":" with
  | ["v", v, i] => some (.visit v.toNat! (i == "1"))
  | _ => (parseDocEvent s).map .cmd

def renderDocPrefetch (line : String) : String :=
  let p := Tuned.LeanDocPrefetch.prun ((line.splitOn " ").filterMap parsePEvent)
  let nums (l : List Nat) := String.intercalate "," (l.map toString)
  let waiting := match p.s.waiting with
    | some (v, q) => s!"{v}/{String.ofList q}"
    | none => "-"
  let shown := match p.s.shown with
    | some (f, t, q) => s!"{f}/{t}/{String.ofList q}"
    | none => "-"
  s!"{nums p.s.cached};{nums p.s.building};{waiting};{shown};{nums p.tried}"

def parseRelease (s : String) : Tuned.LeanDocWeb.Release :=
  if s == "-" then none else some s

def parseWebEvent (s : String) : Option Tuned.LeanDocWeb.Event :=
  match s.splitOn ":" with
  | ["p", r, k, t] => some (.press ⟨parseRelease r, k, t == "1"⟩)
  | ["a", r] => some (.arrived (parseRelease r))
  | ["f", r] => some (.failed (parseRelease r))
  | _ => none

/-- A kind `k` has a safe place, `bad` one that climbs out. -/
def webIndex (_ : Tuned.LeanDocWeb.Release) (k : String) : Option String :=
  if k == "k" then some "A/#k" else if k == "bad" then some "../x" else none

/-- Every target of the random traces, in the order the Lisp test uses. -/
def webTargets : List Tuned.LeanDocWeb.Target :=
  [none, some "1.0.0", some "2.0.0"].flatMap fun r =>
    ["k", "bad", "none"].flatMap fun k => [false, true].map fun t => ⟨r, k, t⟩

def renderDocWeb (line : String) : String :=
  let s := Tuned.LeanDocWeb.run webIndex ((line.splitOn " ").filterMap parseWebEvent)
  let rel (r : Tuned.LeanDocWeb.Release) := r.getD "-"
  let waiting := match s.waiting with
    | some t => s!"{rel t.release}/{t.kind}"
    | none => "-"
  String.intercalate ";"
    [String.intercalate "," (s.cached.map rel),
     String.intercalate "," (s.fetching.map rel),
     waiting,
     String.intercalate "," s.opened,
     -- the address a page shows for each target
     String.intercalate ","
       (webTargets.map (Tuned.LeanDocWeb.shown webIndex s))]

/-- A line is `LIMIT<tab>TEXT`. -/
def renderDocSummary (line : String) : String :=
  match line.splitOn "\t" with
  | [n, text] =>
      "=" ++ String.ofList (Tuned.LeanDocHover.summary n.toNat! text.toList)
  | _ => "?"

/-- A line is `PLACE<tab>KINDS`, the documented kinds comma separated. -/
def renderElispKind (line : String) : String :=
  match line.splitOn "\t" with
  | [p, ks] =>
      let place : Tuned.ElispDoc.Place := match p with
        | "function" => .function
        | "call" => .call
        | "quoted" => .quoted
        | _ => .plain
      let kinds := (ks.splitOn ",").filterMap fun
        | "function" => some Tuned.ElispDoc.Kind.function
        | "variable" => some .variable
        | "face" => some .face
        | _ => none
      match Tuned.ElispDoc.choose place kinds with
      | some .function => "function"
      | some .variable => "variable"
      | some .face => "face"
      | none => "-"
  | _ => "?"

/-- A line is `LIMIT<tab>TEXT`, a newline of `TEXT` written as `|`. -/
def renderElispCut (line : String) : String :=
  match line.splitOn "\t" with
  | [n, text] =>
      let cs := text.toList.map fun c => if c = '|' then '\n' else c
      "=" ++ String.ofList (Tuned.ElispDoc.cut n.toNat! cs)
  | _ => "?"

/-- `c:P` a command, `k:P` a check, `r:G:P` the rest of wait `G`, `l` leave;
a place `P` is a number, `-` for none. -/
def parseHoverEvent (s : String) : Option (Tuned.LeanDocHover.Event Nat) :=
  match s.splitOn ":" with
  | ["c", p] => some (.command p.toNat?)
  | ["k", p] => some (.check p.toNat?)
  | ["r", g, p] => some (.rest g.toNat! p.toNat?)
  | ["l"] => some .leave
  | _ => none

/-- The state after each event, `gen;shown;pending;spent`, joined by `/`. -/
def renderDocHover (line : String) : String :=
  let events := (line.splitOn " ").filterMap parseHoverEvent
  let step (acc : Tuned.LeanDocHover.State Nat × List String)
      (e : Tuned.LeanDocHover.Event Nat) :=
    let s := Tuned.LeanDocHover.step acc.1 e
    let shown := renderOption s.shown
    (s, s!"{s.gen};{shown};{renderBit s.pending};{renderBit s.spent}" :: acc.2)
  "=" ++ String.intercalate "/"
    (events.foldl step (Tuned.LeanDocHover.init, [])).2.reverse

/-- `MUTED;WORD`, each a number or `-`: whether the note shows, and the word
that stays put away. -/
def renderDocMute (line : String) : String :=
  match line.splitOn ";" with
  | [muted, word] =>
    let read (s : String) : Option Nat := s.toNat?
    let (show', kept) := Tuned.LeanDocHover.mute (read muted) (read word)
    s!"{renderBit show'};{renderOption kept}"
  | _ => "?"

/-- `STYLE;GRAPHIC;POSFRAME`, each `1` or `0`; the style `1` is the popup. -/
def renderDocDisplay (line : String) : String :=
  match line.splitOn ";" with
  | [style, graphic, posframe] =>
    let bit (s : String) := s == "1"
    let st : Tuned.LeanDocHover.Style := if bit style then .popup else .echo
    renderBit (Tuned.LeanDocHover.usesPopup st (bit graphic) (bit posframe))
  | _ => "?"

/-- A line is `KNOWN<tab>TEXT`, `KNOWN` the known names, comma separated. -/
def renderHighlight (line : String) : String :=
  match line.splitOn "\t" with
  | [known, text] =>
      let ks := (known.splitOn ",").map (·.toList)
      let words := Tuned.LeanHighlight.colored (fun w => ks.contains w) text.toList
      "=" ++ String.intercalate "," (words.map String.ofList)
  | _ => "?"

/-- One token of a case: `n:A.B` a namespace line, `s:A.B` or `s` a section,
`m` a `mutual`, `e:A.B` or `e` an `end`, `d:x.y` a declaration. -/
def jumpEvents (place : Nat) (token : String) : List Tuned.LeanJump.Ev :=
  let name (s : String) := Tuned.LeanJump.parts s.toList
  match token.splitOn ":" with
  | ["n", s] => [.decl (name s) true place, .push ((name s).map some)]
  | ["s", s] => [.push ((name s).map fun _ => none)]
  | ["s"] => [.push [none]]
  | ["m"] => [.push [none]]
  | ["e", s] => [.pop (name s).length]
  | ["e"] => [.pop 1]
  | ["d", s] => [.decl (name s) false place]
  | _ => []

def jumpFile (start : Nat) (line : String) : List (List Tuned.LeanJump.Ev) :=
  ((line.splitOn " ").filter (!·.isEmpty)).mapIdx
    fun i t => jumpEvents (start + i) t

/-- `events<tab>lines before point<tab>name<tab>events of another file`;
the other file's places start at 1000. -/
def renderLeanJump (line : String) : String :=
  match line.splitOn "\t" with
  | [here, k, q, there] =>
      let lines := jumpFile 0 here
      let events := lines.flatten
      let scope := Tuned.LeanJump.scopeOf
        (Tuned.LeanJump.run [] (lines.take (k.toNat?.getD 0)).flatten)
      let found := Tuned.LeanJump.lookup
        [Tuned.LeanJump.walk [] events,
         Tuned.LeanJump.walk [] (jumpFile 1000 there).flatten]
        scope (Tuned.LeanJump.parts q.toList)
      "=" ++ String.intercalate "," (found.map fun d =>
        s!"{d.place}:" ++ String.intercalate "." (d.full.map String.ofList))
  | _ => "?"

/-- Six bits: name, declaring, reserved, head, known, visible. -/
def renderLeanMeaning (line : String) : String :=
  match line.toList.map (· == '1') with
  | [a, b, c, d, e, f] =>
      match Tuned.LeanJump.meaning ⟨a, b, c, d, e, f⟩ with
      | .definition => "definition"
      | .syntactic => "syntax"
  | _ => "?"

def renderLeanSig (line : String) : String :=
  "=" ++ toString (Tuned.LeanJump.sigLen 0 false
    (line.toList.map fun c => if c == '~' then '\n' else c))

def renderLeanString (line : String) : String :=
  if Tuned.LeanJump.inString false false line.toList then "=1" else "=0"

def renderLeanParts (line : String) : String :=
  "=" ++ String.intercalate "|"
    ((Tuned.LeanJump.parts line.toList).map String.ofList)

/-- As `jumpEvents`, for `open`: `o:A.B` for the scope, `i:A.B` for
`open ... in`; several names are joined with `,`. -/
def openEvents (token : String) : List Tuned.LeanJump.OEv :=
  let name (s : String) := Tuned.LeanJump.parts s.toList
  match token.splitOn ":" with
  | ["o", s] => [.opens ((s.splitOn ",").map name) false]
  | ["i", s] => [.opens ((s.splitOn ",").map name) true]
  | _ => (jumpEvents 0 token).map fun
    | .push f => .push f.length
    | .pop n => .pop n
    | .decl .. => .decl

/-- `events<tab>lines before point<tab>name` → the places shown and the
opened namespaces. -/
def renderLeanVisible (line : String) : String :=
  match line.splitOn "\t" with
  | [here, k, q] =>
      let tokens := (here.splitOn " ").filter (!·.isEmpty)
      let before := tokens.take (k.toNat?.getD 0)
      let scope := Tuned.LeanJump.scopeOf (Tuned.LeanJump.run []
        (before.map (jumpEvents 0)).flatten)
      let opened := Tuned.LeanJump.openNames (before.map openEvents).flatten
      let found := Tuned.LeanJump.visible
        (Tuned.LeanJump.walk [] (jumpFile 0 here).flatten)
        scope opened (Tuned.LeanJump.parts q.toList)
      let dotted (n : Tuned.LeanJump.Name) :=
        String.intercalate "." (n.map String.ofList)
      "=" ++ String.intercalate "," (found.map fun d => s!"{d.place}") ++ "|" ++
        String.intercalate "," (opened.map dotted)
  | _ => "?"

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
  let render (s : Tuned.Composition.Results.State) : String :=
    let current := renderOption s.current
    current ++ "/" ++ ".".intercalate (s.delivered.map toString)
  renderTrace parse Tuned.Composition.Results.step render
    Tuned.Composition.Results.start line

/-- Events `write`, `done`, `refresh` and `render`; after each,
`<writes>,<label>`. -/
def renderGitLabel (line : String) : String :=
  let parse : String → Option Tuned.GitStatusFlow.Label.Event
    | "write" => some .write
    | "done" => some .writeDone
    | "refresh" => some .refresh
    | "render" => some .render
    | _ => none
  let render (s : Tuned.GitStatusFlow.Label.State) : String :=
    let label := match s.label with
      | .off => "off"
      | .queue => "queue"
      | .refreshing => "refreshing"
    s!"{s.writes},{label}"
  renderTrace parse (Tuned.GitStatusFlow.Label.step true) render
    Tuned.GitStatusFlow.Label.start line

/-- Events `maximize`, `close`, `toggle` and a file number to visit; after
each, `<mode>,<file in the editing window, or tool>`. -/
def renderPanelFill (line : String) : String :=
  let parse : String → Option Tuned.PanelFill.Event
    | "maximize" => some .maximize
    | "close" => some .closeFull
    | "toggle" => some .toggle
    | n => n.toNat?.map .visit
  let render (s : Tuned.PanelFill.State) : String :=
    let inside (sh : Option Nat) := match sh with
      | some n => toString n
      | none => "tool"
    match s.mode with
    | .open' => s!"open,{s.file}"
    | .hidden => s!"hidden,{s.file}"
    | .filled sh _ => s!"filled,{inside sh}"
    | .lost sh _ => s!"lost,{inside sh}"
  renderTrace parse (Tuned.PanelFill.step true) render
    Tuned.PanelFill.start line

def renderPad (line : String) : String :=
  match splitTabs line with
  | [width, text] =>
      match parseNat width with
      | some width =>
          let out := Tuned.Gblame.pad Tuned.TextWidth.charWidth text.toList width
          s!"{String.ofList out}\t{Tuned.Gblame.width Tuned.TextWidth.charWidth out}"
      | none => "?"
  | _ => "?"

/-- U+001F separates the porcelain lines of one case. -/
def renderBlame (text : String) : String :=
  let records := Tuned.Gblame.parse (text.splitOn "\x1f")
  if records.isEmpty then "none"
  else
    ";".intercalate (records.map fun record =>
      let author := record.author.getD "?"
      let time := renderOption record.time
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
          (next, out ++ [s!"{renderBit drawn}|{positions}"]))
        (Tuned.TagbarRefresh.start, ([] : List String))
      ";".intercalate out

/-- Refreshes separated by `;`, each `text,large,modified,asked`; after each,
the text the kept index was read from. -/
def renderTagbarIndex (line : String) : String :=
  let source (text : String) : Option Tuned.TagbarRefresh.Source :=
    match text.splitOn "," with
    | [n, large, modified, asked] =>
        n.toNat?.map fun n => ⟨n, large == "1", modified == "1", asked == "1"⟩
    | _ => none
  match (line.splitOn ";").mapM source with
  | none => "?"
  | some sources =>
      ";".intercalate
        (traceBy Tuned.TagbarRefresh.read renderOption none sources)

/-- `seen source|seen blame|source|blame|selected`, a view being
`window,top,line` and the seen ones `-` when there are none. -/
def renderBlameLeader (line : String) : String :=
  let view (text : String) : Option Tuned.Gblame.View :=
    match (text.splitOn ",").mapM String.toNat? with
    | some [w, t, l] => some ⟨w, t, l⟩
    | _ => none
  match line.splitOn "|" with
  | [s, b, source, blame, selected] =>
      match view source, view blame with
      | some source, some blame =>
          let seen := match view s, view b with
            | some s, some b => some (s, b)
            | _, _ => none
          match Tuned.Gblame.leader seen source blame
              (if selected == "blame" then .blame else .source) with
          | some .source => "source"
          | some .blame => "blame"
          | none => "-"
      | _, _ => "?"
  | _ => "?"

/-- `parameter own`: `unset`, `hidden` or `given`, then `0` or `1`. -/
def renderBlameHeader (line : String) : String :=
  match line.splitOn " " with
  | [p, own] =>
      let p : Tuned.Gblame.Parameter :=
        if p == "hidden" then .hidden else if p == "given" then .given else .unset
      renderBit (Tuned.Gblame.hasHeader p (own == "1"))
  | _ => "?"

/-- `pick|windows`: a window is `marked filled tool back` as four digits, and
`pick` says what `switch-to-prev-buffer` gives, `tool` or `other`. -/
def renderPanelSettle (line : String) : String :=
  match line.splitOn "|" with
  | [pick, windows] =>
      let pick : Tuned.PanelSettle.Buf := if pick == "tool" then .tool else .other
      let frame : List Tuned.PanelSettle.Win :=
        (windows.splitOn " ").map fun text =>
          match text.toList with
          | [m, f, t, b] =>
              ⟨false, m == '1', f == '1', if t == '1' then .tool else .other, b == '1'⟩
          | _ => ⟨false, false, false, .other, false⟩
      " ".intercalate ((Tuned.PanelSettle.settle (fun _ => pick) frame).map fun w =>
        renderBit w.marked ++ renderBit w.filled ++ renderBit (w.buf == .tool))
  | _ => "?"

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
        let time := renderOption r.time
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
          let row (files : List Tuned.GitStatusLazy.File) := ",".intercalate
            (files.map fun f => renderBit f.expanded ++ renderBit f.loaded)
          ";".intercalate (traceBy Tuned.GitStatusLazy.step row
            (Tuned.GitStatusLazy.start n) events)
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
          | some row => renderBit (Tuned.WorkerSeed.validRow row)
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

/-- `cap TAB old TAB new`, one character per line of text. -/
def renderGutter (line : String) : String :=
  match line.splitOn "\t" with
  | [cap, a, b] =>
    let ops := Tuned.GitGutter.trimmed (cap.toNat?.getD 0) a.toList b.toList
    let hunks := (Tuned.GitGutter.hunks ops).map fun h =>
      s!"{h.oldStart},{h.oldLen},{h.newStart},{h.newLen}"
    let signs := (Tuned.GitGutter.signs ops).map fun s =>
      let kind := match s.2 with
        | .add => "add"
        | .change => "change"
        | .delete => "delete"
      s!"{s.1}:{kind}"
    ";".intercalate hunks ++ "|" ++ ",".intercalate signs
  | _ => "?"

/-- `path TAB untracked TAB unstaged TAB staged`, names joined by `,`. -/
def renderLand (line : String) : String :=
  let names (s : String) := if s.isEmpty then [] else s.splitOn ","
  match line.splitOn "\t" with
  | [path, u, m, s] =>
    match Tuned.GitLanding.land path (Tuned.GitLanding.drawn (names u) (names m) (names s)) with
    | some e =>
      let status := match e.status with
        | .untracked => "untracked"
        | .unstaged => "unstaged"
        | .staged => "staged"
      s!"{status}:{e.path}"
    | none => "none"
  | _ => "?"

/-- `point TAB line:kind,...`, the kind `a`, `c` or `d`. -/
def renderNextHunk (line : String) : String :=
  match line.splitOn "\t" with
  | [point, signs] =>
    let signs := (signs.splitOn ",").filterMap fun s =>
      match s.splitOn ":" with
      | [l, k] =>
        let kind : Tuned.GitGutter.Kind :=
          if k == "a" then .add else if k == "c" then .change else .delete
        l.toNat?.map (·, kind)
      | _ => none
    match Tuned.GitLanding.next (point.toNat?.getD 0) signs with
    | some l => toString l
    | none => "none"
  | _ => "?"

/-- Events joined by `;`: `s`, `c<run>:<text>` with `/` for a newline,
`d<run>`. -/
def renderGitLog (line : String) : String :=
  let events := (line.splitOn ";").filterMap fun w =>
    match w.toList with
    | ['s'] => some Tuned.GitLog.Event.start
    | 'd' :: r => (String.ofList r).toNat?.map .done
    | 'c' :: r =>
      match (String.ofList r).splitOn ":" with
      | [n, text] =>
        n.toNat?.map (.chunk · (text.toList.map fun c => if c = '/' then '\n' else c))
      | _ => none
    | _ => none
  let s := Tuned.GitLog.run ⟨0, ⟨[], []⟩, false⟩ events
  "|".intercalate (s.acc.lines.map String.ofList) ++ "#" ++ toString s.finished

/-- Placings joined by `;`: `s<buffer>` or `q`, on one editing window. -/
def renderPlace (line : String) : String :=
  let es := (line.splitOn ";").filterMap fun w =>
    match w.toList with
    | ['q'] => some Tuned.GitLog.Placing.quit
    | 's' :: r => some (.show (String.ofList r))
    | _ => none
  let ws := es.foldl Tuned.GitLog.place [⟨false, "edit"⟩]
  "|".intercalate (ws.map fun w => (if w.bottom then "v:" else "e:") ++ w.buffer)

/-- Events joined by `;`: `s<buffer>` noted, `d<buffer>` drawn. -/
def renderWaits (line : String) : String :=
  let es := (line.splitOn ";").filterMap fun w =>
    match w.toList with
    | 's' :: r => (String.ofList r).toNat?.map Tuned.GitGutter.Noted.sched
    | 'd' :: r => (String.ofList r).toNat?.map .settle
    | _ => none
  ";".intercalate ((Tuned.GitGutter.waits es).log.map fun p =>
    (if p.1 then "b" else "e") ++ toString p.2)

/-- Events joined by `;`: `s<cost>` a buffer whose last update took that many
microseconds is noted (`sn` none yet), `r` the timer runs.  The delays are the
defaults. -/
def renderTimer (line : String) : String :=
  let es := (line.splitOn ";").filterMap fun w =>
    match w.toList with
    | ['r'] => some Tuned.GitGutter.Arm.run
    | 's' :: r => some (.sched (Tuned.GitGutter.delay 10 100 2000 (String.ofList r).toNat?))
    | _ => none
  match (Tuned.GitGutter.timer es).armed with
  | some a => toString a
  | none => "none"

/-- `bound TAB indent:kind,...`, the lines above the top, nearest first; kind
`d` a definition, `o` another line, `s` one that says nothing. -/
def renderContext (line : String) : String :=
  match line.splitOn "\t" with
  | [bound, lines] =>
    let parsed := ((lines.splitOn ",").filterMap fun w =>
      match w.splitOn ":" with
      | [n, k] => n.toNat?.map fun n => (n, k)
      | _ => none)
    let above := parsed.zipIdx.map fun (p, i) =>
      ({ id := i, indent := p.1, skip := p.2 == "s", isDef := p.2 == "d" } :
        Tuned.Context.Line)
    let b := bound.toNat?.getD 0
    let show' (ls : List Tuned.Context.Line) := ",".intercalate (ls.map fun l => toString l.id)
    show' (Tuned.Context.openAt b above) ++ "|" ++ show' (Tuned.Context.chain b above)
  | _ => "?"

/-- Events joined by `;`: `b` an edit past what the header reads, `w` one
within, `s` one with the hooks held off, `l` a look.  One `1` or `0` for each
look: whether it computed. -/
def renderKept (line : String) : String :=
  let step := fun (acc : Tuned.Context.Kept × String) (w : String) =>
    let (s, out) := acc
    match w with
    | "b" => (s.step .below, out)
    | "w" => (s.step .within, out)
    | "s" => (s.step .silent, out)
    | "l" =>
      (s.step .look, out ++ if s.kept.map (·.1) = some s.version then "0" else "1")
    | _ => acc
  ((line.splitOn ";").foldl step (⟨0, 0, none⟩, "")).2

/-- An Evil state, `off`, `f2` or `preload`. -/
def parseInputOp : String → Option Tuned.InputMethod.Op
  | "f2" => some .toggle
  | "preload" => some .preload
  | "off" => some (.change .off)
  | "normal" => some (.change .normal)
  | "insert" => some (.change .insert)
  | "replace" => some (.change .replace)
  | "emacs" => some (.change .emacs)
  | "visual" => some (.change .visual)
  | "motion" => some (.change .motion)
  | "operator" => some (.change .operator)
  | _ => none

/-- A new buffer in the first state, then the ops; after each, three bits:
pyim on, pyim reads a pinyin letter, F2's message says Chinese. -/
def renderInput (line : String) : String :=
  match line.splitOn " " with
  | first :: ops =>
    match parseInputOp first with
    | some (.change s) =>
      let step := fun (acc : Tuned.InputMethod.Buf × List String) (w : String) =>
        match parseInputOp w with
        | some o =>
          let b := Tuned.InputMethod.step o acc.1
          (b, acc.2 ++ [renderBit b.cur ++ renderBit (Tuned.InputMethod.pops b) ++
                        renderBit (Tuned.InputMethod.report b)])
        | none => (acc.1, acc.2 ++ ["?"])
      " ".intercalate (ops.foldl step (Tuned.InputMethod.fresh s, [])).2
    | _ => "?"
  | [] => "?"

/-- A newline is written `~` in a case line. -/
def mathText (line : String) : List Char :=
  line.toList.map fun c => if c == '~' then '\n' else c

def renderMathSpans (line : String) : String :=
  let step (acc : Nat × List String) (p : Tuned.MarkdownMath.Piece) :=
    let next := acc.1 + p.chars.length
    match p with
    | .text _ => (next, acc.2)
    | .math o b _ =>
      (next, s!"{acc.1},{acc.1 + o.length},{acc.1 + o.length + b.length},{next}" :: acc.2)
  ";".intercalate ((Tuned.MarkdownMath.scan (mathText line)).foldl step (0, [])).2.reverse

def renderMathTokens (line : String) : String :=
  ",".intercalate ((Tuned.MarkdownMath.tokens (mathText line)).map fun t => toString t.length)

/-- Tokens are separated by spaces in a case line. -/
def renderMathCells (line : String) : String :=
  let parts := Tuned.MarkdownMath.cut 0 ((line.splitOn " ").filter (!·.isEmpty))
  ";".intercalate (toString parts.1.length ::
    parts.2.map fun p => p.1 ++ toString p.2.length)

def renderMathRoot (line : String) : String :=
  match Tuned.MarkdownMath.radicand (mathText line) with
  | some b => "+" ++ String.ofList (b.map fun c => if c == '\n' then '~' else c)
  | none => "-"

/-- `body|from|to|depth|start.stop.shown.depth,...`; shown `_` is empty and
`*` a drawing. -/
def renderMathColumn (line : String) : String :=
  match line.splitOn "|" with
  | [body, fr, to, d, eds] =>
    let ed (s : String) : Tuned.MarkdownMath.Ed :=
      match s.splitOn "." with
      | [a, z, shown, dep] =>
        { start := a.toNat!, stop := z.toNat!, depth := dep.toNat!,
          shown := if shown == "*" then none
                   else if shown == "_" then some [] else some shown.toList }
      | _ => { start := 0, stop := 0, shown := none, depth := 0 }
    match Tuned.MarkdownMath.column body.toList fr.toNat! to.toNat! d.toNat!
        (((eds.splitOn ",").filter (!·.isEmpty)).map ed) with
    | some r => "+" ++ String.ofList r
    | none => "-"
  | _ => "?"

def mathCharWidth (c : Char) : Nat := if c == '数' then 2 else 1

/-- `size|sub|sup`: the stacked width, and that of a root over `sub` with
columns of `size` pixels. -/
def renderMathWidth (line : String) : String :=
  match line.splitOn "|" with
  | [size, sub, sup] =>
    s!"{Tuned.MarkdownMath.stackWidth mathCharWidth 14 size.toNat! sub.toList sup.toList},{Tuned.MarkdownMath.rootWidth mathCharWidth 14 size.toNat! sub.toList}"
  | _ => "?"

def renderMathVector (line : String) : String :=
  let l := line.toNat!
  s!"{Tuned.MarkdownMath.head l},{Tuned.MarkdownMath.room l},{Tuned.MarkdownMath.letters l},{Tuned.MarkdownMath.baseline l}"

def renderOrgKind (line : String) : String :=
  match Tuned.MarkdownMath.kind line.toList with
  | .markdown => "m" | .other => "o" | .close => "c" | .plain => "p"

/-- Lines separated by `|`: the marks, and whether a block is open after them. -/
def renderOrgMarks (line : String) : String :=
  let ls := (line.splitOn "|").map String.toList
  String.join ((Tuned.MarkdownMath.marks false ls).map renderBit) ++ ";" ++
    renderBit (ls.foldl Tuned.MarkdownMath.step false)

/-- Rows of widths, `;` between rows and `,` between cells: the starts, the
column widths, and each cell's start, row by row. -/
def renderMathAligned (line : String) : String :=
  let rows := (line.splitOn ";").map fun r =>
    ((r.splitOn ",").filter (!·.isEmpty)).map String.toNat!
  let widths := Tuned.MarkdownMath.columnWidths rows
  let starts := Tuned.MarkdownMath.starts widths 0 0
  let nums (xs : List Nat) := ",".intercalate (xs.map toString)
  let cells := rows.map fun row =>
    nums ((List.range row.length).zip row |>.map fun (j, w) =>
      Tuned.MarkdownMath.cellX j (starts.getD j 0) (widths.getD j 0) w)
  nums starts ++ "|" ++ nums widths ++ "|" ++ ";".intercalate cells

def renderMathGroup (line : String) : String :=
  match Tuned.MarkdownMath.groupEnd 0 ((line.splitOn " ").filter (!·.isEmpty)) with
  | some n => toString n
  | none => "-"

def renderMathUnder (line : String) : String :=
  match ((line.splitOn " ").filter (!·.isEmpty)).map String.toNat! with
  | [l, c, b, a] =>
    let u := Tuned.MarkdownMath.under l c b a
    ",".intercalate ([u.width, u.bodyX, u.labelX, u.height, u.baseline,
      u.braceTop, u.braceHeight, u.labelBaseline].map toString)
  | _ => "?"

def renderMathArrow (line : String) : String :=
  match Tuned.MarkdownMath.arrows.find? (·.1 == line) with
  | some p => String.singleton p.2
  | none => "-"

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
  s!"{t}{d}{renderBit w.panel}{renderBit w.max}"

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

/-! ## The window that shows what Lean sees -/

def lensNums (s : String) : List Nat :=
  (s.splitOn " ").filterMap (·.toNat?)

def lensSpan (s : String) : Tuned.LeanLens.Span :=
  match lensNums s with
  | [a, b, c, d] => ⟨⟨a, b⟩, ⟨c, d⟩⟩
  | _ => ⟨⟨0, 0⟩, ⟨0, 0⟩⟩

def lensShow (t : Tuned.LeanLens.Span) : String :=
  s!"{t.start.line} {t.start.col} {t.stop.line} {t.stop.col}"

def renderLensPick (line : String) : String :=
  match line.splitOn ";" with
  | head :: change :: spans =>
    let d : Option Tuned.LeanLens.Pos := match lensNums change with
      | [l, c] => some ⟨l, c⟩
      | _ => none
    match lensNums head with
    | [l, c, blank, floor] =>
      let ts := spans.map lensSpan
      let picked := match Tuned.LeanLens.pickNow
          ⟨⟨l, c⟩, blank == 1, floor⟩ d ts with
        | some (.here, t) => "here " ++ lensShow t
        | some (.above, t) => "above " ++ lensShow t
        | some (.around, t) => "around " ++ lensShow t
        | none => "none"
      let expanded := match Tuned.LeanLens.pickMacro ⟨l, c⟩ ts with
        | some m => lensShow m
        | none => "none"
      picked ++ ";" ++ expanded
    | _ => "?"
  | _ => "?"

def renderLensAfter (line : String) : String :=
  match line.splitOn ";" with
  | dirty :: tactic :: errors =>
    let d : Option Tuned.LeanLens.Pos := match lensNums dirty with
      | [l, c] => some ⟨l, c⟩
      | _ => none
    match Tuned.LeanLens.after d (errors.map lensSpan) (lensSpan tactic) with
    | .goals => "goals"
    | .stale => "stale"
    | .failed => "failed"
    | .unread => "unread"
  | _ => "?"

def renderLensChain (line : String) : String :=
  match line.splitOn "\t" with
  | source :: rows =>
    let pairs := rows.filterMap fun r =>
      match r.splitOn "|" with
      | [i, o] => some (i.toList, o.toList)
      | _ => none
    let found := Tuned.LeanLens.chain source.toList pairs
    let text (l : List (List Char)) := "|".intercalate (l.map String.ofList)
    "=" ++ text found ++ "\t" ++ text (Tuned.LeanLens.shown found)
  | _ => "?"

def renderLensResult (line : String) : String :=
  match line.splitOn ";" with
  | tactic :: before :: after :: others =>
    let lines (s : String) := s.splitOn "|"
    let t := lensSpan tactic
    let isBlock := Tuned.LeanLens.block t (others.map lensSpan)
    match Tuned.LeanLens.result isBlock (lines before) (lines after) with
    | .hidden => "hidden"
    | .same => "same"
    | .changed => "changed"
  | _ => "?"

def renderLensVerdict (line : String) : String :=
  match line.splitOn ";" with
  | change :: decl :: axioms :: errors =>
    let d : Option Tuned.LeanLens.Pos := match lensNums change with
      | [l, c] => some ⟨l, c⟩
      | _ => none
    match Tuned.LeanLens.verdict d (errors.map lensSpan) (lensSpan decl)
        ((axioms.splitOn " ").filter (· ≠ "")) with
    | .unknown => "unknown"
    | .failed => "failed"
    | .holed => "holed"
    | .proved => "proved"
    | .assumes others => "assumes " ++ " ".intercalate others
  | _ => "?"

def renderLensCloses (line : String) : String :=
  match line.splitOn ";" with
  | proved :: decl :: t :: after :: others =>
    let v : Tuned.LeanLens.Verdict := if proved == "1" then .proved else .holed
    if Tuned.LeanLens.closes v (lensSpan decl) (lensSpan t)
        (others.map lensSpan) (after.splitOn "|")
    then "1" else "0"
  | _ => "?"

def renderLensMark (line : String) : String :=
  match line.splitOn ";" with
  | [sizes, tactic] =>
    match lensNums sizes with
    | [indent, len] =>
      let (a, b) := Tuned.LeanLens.mark indent len (lensSpan tactic)
      s!"{a} {b}"
    | _ => "?"
  | _ => "?"

def renderLensAuto (line : String) : String :=
  match line.splitOn ";" with
  | [auto, window, state] =>
    let bit (s : String) := s == "1"
    s!"{renderBit (Tuned.LeanLens.startsOnVisit (bit auto) (bit state))};{renderBit (Tuned.LeanLens.rerunsOnSave (bit auto) (bit window) (bit state))}"
  | _ => "?"

/-- Events `b<buffer>:<kind>` and `f<buffer>:<kind>`; after each, which of
the buffers 1 to 3 have their loader on. -/
def renderLeanSpin (line : String) : String :=
  let events := (line.splitOn " ").filterMap fun w =>
    match (w.drop 1).toString.splitOn ":" with
    | [b, k] => (b.toNat?).bind fun b => (k.toNat?).map fun k => (w.startsWith "b", (b, k))
    | _ => none
  let step (acc : List (Nat × Nat) × List String) (e : Bool × (Nat × Nat)) :=
    let jobs := if e.1 then Tuned.LeanSpin.begin acc.1 e.2
      else Tuned.LeanSpin.finish acc.1 e.2
    let on := [1, 2, 3].map fun b => renderBit (Tuned.LeanSpin.spinning jobs b)
    (jobs, "".intercalate on :: acc.2)
  "=" ++ "/".intercalate (events.foldl step ([], [])).2.reverse

def renderLensStatement (line : String) : String :=
  match line.splitOn ";" with
  | [a, b, c, d] =>
    let bit (s : String) := s == "1"
    if Tuned.LeanLens.statementShown (bit a) (bit b) (bit c) (bit d)
    then "1" else "0"
  | _ => "?"

/-- `TACTIC;L C TEXT;...`: the text of the suggestion that begins where the
tactic does, or `-`. -/
def renderLensSuggest (line : String) : String :=
  match line.splitOn ";" with
  | tactic :: rest =>
    let ss : List (Tuned.LeanLens.Pos × List Char) := rest.filterMap fun r =>
      match r.splitOn " " with
      | [l, c, text] => (l.toNat?).bind fun l => (c.toNat?).map fun c =>
          (⟨l, c⟩, text.toList)
      | _ => none
    match Tuned.LeanLens.suggestionFor (lensSpan tactic) ss with
    | some x => String.ofList x
    | none => "-"
  | _ => "?"

/-- `TACTIC;L C L C RULE;...`: the rules of the rewrite steps inside the
tactic, in order, or `-`. -/
def renderLensSteps (line : String) : String :=
  match line.splitOn ";" with
  | tactic :: rest =>
      let step (r : String) : Option (Tuned.LeanLens.Span × List Char) :=
        match r.splitOn " " with
        | [l1, c1, l2, c2, rule] =>
            match l1.toNat?, c1.toNat?, l2.toNat?, c2.toNat? with
            | some a, some b, some c, some d =>
                some (⟨⟨a, b⟩, ⟨c, d⟩⟩, rule.toList)
            | _, _, _, _ => none
        | _ => none
      let found := Tuned.LeanLens.stepsFor (lensSpan tactic)
        (rest.filterMap step)
      if found.isEmpty then "-"
      else ",".intercalate (found.map fun s => String.ofList s.2)
  | _ => "?"

/-! ### What the window says of a `rw`, a `simp` and an `omega` -/

/-- A text of lines for one line of cases: `|` between lines. -/
def lensLines (s : String) : List String :=
  if s.isEmpty then [] else s.splitOn "|"

/-- `LINES`: the groups of the lines, groups by `/`, lines by `|`. -/
def renderLensGroups (line : String) : String :=
  "/".intercalate
    ((Tuned.LeanLensOmega.groups Tuned.LeanLensOmega.contSpace (lensLines line)).map
      fun g => "|".intercalate g)

/-- `PREVIOUS;LINES`: the lines of the goals that the step changed. -/
def renderLensDiffer (line : String) : String :=
  match line.splitOn ";" with
  | [previous, lines] =>
    "=" ++ "|".intercalate
      (Tuned.LeanLensOmega.differing Tuned.LeanLensOmega.contSpace
        (lensLines previous) (lensLines lines))
  | _ => "?"

/-- `OK N`: the number of a step. -/
def renderLensNumber (line : String) : String :=
  match line.splitOn " " with
  | [ok, n] =>
    match n.toNat? with
    | some n => Tuned.LeanLensOmega.number (fun _ => ok == "1") n
    | none => "?"
  | _ => "?"

/-- `TEXT`: the parts of a list cut at its top-level commas. -/
def renderLensSplit (line : String) : String :=
  "|".intercalate
    ((Tuned.LeanLensOmega.splitTop line.toList).map String.ofList) ++ "#"

def lensInts (s : String) : List Int :=
  if s.isEmpty then [] else (s.splitOn ",").map fun w => Tuned.LeanLensOmega.s2n w.toList

/-- `COEFFICIENTS;ATOMS;CONSTANT`: a linear form. -/
def renderLensLinear (line : String) : String :=
  match line.splitOn ";" with
  | [cs, atoms, c] =>
    "=" ++ Tuned.LeanLensOmega.linear (lensInts cs)
      (if atoms.isEmpty then [] else atoms.splitOn ",")
      (Tuned.LeanLensOmega.s2n c.toList)
  | _ => "?"

/-- `TEXT;NAMES`: a constraint of Lean over the names. -/
def renderLensConstraint (line : String) : String :=
  match line.splitOn ";" with
  | [text, names] =>
    match Tuned.LeanLensOmega.constraint text
        (if names.isEmpty then [] else names.splitOn ",") with
    | some t => "=" ++ t
    | none => "-"
  | _ => "?"

/-- `NAMES;LINE`: a line with its vectors written over the names. -/
def renderLensVectors (line : String) : String :=
  match line.splitOn ";" with
  | [names, text] =>
    "=" ++ Tuned.LeanLensOmega.vectors
      (if names.isEmpty then [] else names.splitOn ",") text
  | _ => "?"

/-- `OK;LINE`: a line with its assumptions written as facts, and their numbers. -/
def renderLensFacts (line : String) : String :=
  match line.splitOn ";" with
  | [ok, text] =>
    let r := Tuned.LeanLensOmega.factsOf (fun _ => ok == "1") text
    "=" ++ r.1 ++ "#" ++ ",".intercalate (r.2.map toString)
  | _ => "?"

/-- `OK;TRACE`, the lines of the trace joined by `~`: what the window says. -/
def renderLensOmega (line : String) : String :=
  match line.splitOn ";" with
  | [ok, trace] =>
    match Tuned.LeanLensOmega.omegaText (fun _ => ok == "1") (trace.replace "~" "\n") with
    | some t => "=" ++ t.replace "\n" "~"
    | none => "-"
  | _ => "?"

def lensPartName : Tuned.LeanLensOmega.Part → String
  | .prove => "prove" | .before => "before" | .steps => "steps"
  | .suggestion => "suggestion" | .after => "after" | .next => "next"
  | .note => "note" | .failed => "failed"

/-- `ABOVE STATE RESULT STEPS SAID`: the parts of a tactic, in order. -/
def renderLensLayout (line : String) : String :=
  match line.splitOn " " with
  | [above, state, result, steps, said] =>
    let st : Option Tuned.LeanLens.After := match state with
      | "goals" => some .goals | "stale" => some .stale
      | "failed" => some .failed | "unread" => some .unread | _ => none
    let res : Option Tuned.LeanLens.Result := match result with
      | "hidden" => some .hidden | "same" => some .same
      | "changed" => some .changed | _ => none
    match st, res with
    | some st, some res =>
      ",".intercalate ((Tuned.LeanLensOmega.layout (above == "1") st res
        (steps == "1") (said == "1")).map lensPartName)
    | _, _ => "?"
  | _ => "?"

/-- Ops `t<kind>` and `a<kind,kind,...>`; after each, which of the kinds 1 to
4 are folded. -/
def renderLensFold (line : String) : String :=
  let ops := (line.splitOn " ").filterMap fun w =>
    if w.startsWith "t" then (w.drop 1).toString.toNat?.map (Sum.inl ·)
    else if w.startsWith "a" then
      some (Sum.inr (((w.drop 1).toString.splitOn ",").filterMap (·.toNat?)))
    else none
  let step (acc : Tuned.LeanLens.Folds × List String) op :=
    let c := match op with
      | Sum.inl k => Tuned.LeanLens.toggleFold acc.1 k
      | Sum.inr present => Tuned.LeanLens.toggleAllFolds acc.1 present
    (c, "".intercalate ([1, 2, 3, 4].map fun k =>
      renderBit (Tuned.LeanLens.folded c k)) :: acc.2)
  "=" ++ "/".intercalate (ops.foldl step ([], [])).2.reverse

/-- `POSITION;START STOP KIND;...` -/
def renderLensSection (line : String) : String :=
  match line.splitOn ";" with
  | p :: rest =>
    let ss : List Tuned.LeanLens.Sec := rest.filterMap fun r =>
      match lensNums r with
      | [a, b, k] => some ⟨a, b, k⟩
      | _ => none
    match p.toNat? with
    | some p =>
      match Tuned.LeanLens.sectionAt ss p with
      | some s => s!"{s.start} {s.stop} {s.kind}"
      | none => "-"
    | none => "?"
  | _ => "?"

/-- `NAME;HYPS;HYPS`, a hypothesis `a,b:type`, joined by `|`. -/
def renderLensLocal (line : String) : String :=
  match line.splitOn ";" with
  | [name, goals, statement] =>
    let hyps (s : String) : List Tuned.LeanLens.Hyp :=
      (s.splitOn "|").filterMap fun h =>
        match h.splitOn ":" with
        | [names, ty] => some ((names.splitOn ",").filter (· ≠ ""), ty)
        | _ => none
    match Tuned.LeanLens.localType name (hyps goals) (hyps statement) with
    | some t => t
    | none => "-"
  | _ => "?"

def renderLensMix (line : String) : String :=
  match lensNums line with
  | [bg, tint, p] => toString (Tuned.LeanLens.mix bg tint p)
  | _ => "?"

def renderLensFresh (line : String) : String :=
  match line.splitOn ";" with
  | [before, after] =>
    let words (s : String) := (s.splitOn " ").filter (· ≠ "")
    "=" ++ String.ofList ((Tuned.LeanLens.fresh (words before) (words after)).map
      fun b => if b then '1' else '0')
  | _ => "?"

/-- Events: `e<offset>` inserts a character there, `s` starts a run, `d<n>+`
and `d<n>-` end run `n` well or badly.  Every edit makes the text one longer,
so a snapshot's length says how many edits came before it. -/
def renderLensStep (line : String) : String :=
  let events := (line.splitOn " ").filterMap fun w =>
    let rest := (w.drop 1).toString
    if w.startsWith "e" then
      rest.toNat?.map fun n => Tuned.LeanLens.Event.edit ⟨n, 0, ['x']⟩
    else if w == "s" then some .start
    else if w.startsWith "d" then
      (rest.dropEnd 1).toString.toNat?.map fun g => .done g (w.endsWith "+")
    else none
  let s := Tuned.LeanLens.run (Tuned.LeanLens.init (List.replicate 20 'a')) events
  let d : Option Nat → String
    | some n => toString n
    | none => "-"
  let table := match s.table with
    | some (b, first) => s!"{b.length - 20}:{d first}"
    | none => "none"
  let run := match s.run with
    | some (g, _, first) => s!"{g}:{d first}"
    | none => "none"
  s!"{table} {run} {s.next}"

def renderEscape (line : String) : String :=
  String.ofList (Tuned.Modeline.escape line.toList)

def renderTypeName (line : String) : String :=
  String.ofList (Tuned.Modeline.typeName line.toList)

def renderHelpPrintable (line : String) : String :=
  match parseInt line with
  | some event => renderBit (Tuned.HelpEntries.printable event)
  | none => "?"

/-- A name per line, its newlines written as a backslash and an n. -/
def renderQfName (line : String) : String :=
  match Tuned.Quickfix.readBack (line.replace "\\n" "\n").toList with
  | some search => "some:" ++ String.ofList search
  | none => "none"

/-- Apply `render` to each line that is not empty. -/
def perLine (render : String → String) (text : String) : List String :=
  ((text.splitOn "\n").filter (!·.isEmpty)).map render

/-- Cases are blocks of lines here, split by `===`. -/
def renderParity (text : String) : List String :=
  (text.splitOn "===\n").flatMap fun block => parityReport block ++ ["end"]

/-- One form in prefix order, and the words after it. -/
def parseAsyncForm : Nat → List String → Option (Tuned.AsyncProgram.Form × List String)
  | 0, _ | _, [] => none
  | n + 1, w :: ws => match w.toList with
    | ['d'] => some (.data, ws)
    | ['x'] => some (.other, ws)
    | ['s', a, b, c, d, e, g] => some (.sym ⟨a == '1', b == '1', c == '1', d == '1', e == '1', g == '1'⟩, ws)
    | ['c'] => do
      let (car, ws) ← parseAsyncForm n ws
      let (cdr, ws) ← parseAsyncForm n ws
      return (.cons car cdr, ws)
    | 'v' :: k => do
      let k ← (String.ofList k).toNat?
      let mut ws := ws
      let mut l := []
      for _ in [0:k] do
        let (e, r) ← parseAsyncForm n ws
        l := e :: l; ws := r
      return (.vec l.reverse, ws)
    | _ => none

def renderAsyncProgram (line : String) : String :=
  match line.splitOn "\t" with
  | [usable, bare, budget, form] =>
    match budget.toNat?, parseAsyncForm 10000 (form.splitOn " ") with
    | some n, some (f, []) =>
      match Tuned.AsyncProgram.choose (usable == "1") (bare == "1") n f with
      | .fast => "fast"
      | .emacs => "emacs"
    | _, _ => "bad"
  | _ => "bad"

/-- The commands that read one case per line and print one line for each. -/
def commands : List (String × (String → String)) := [
  ("fkeys", fkeyRun),
  ("truncate", renderTruncate),
  ("wrap", renderWrap),
  ("window", renderWindow),
  ("compose", renderCompose),
  ("side", renderSide),
  ("expand", renderExpand),
  ("cover", renderCover),
  ("binary", renderBinary),
  ("recent", renderRecent),
  ("term", renderTerm),
  ("move", renderMove),
  ("paste", renderPaste),
  ("stale", renderStale),
  ("head", renderHead),
  ("escape", renderEscape),
  ("typename", renderTypeName),
  ("fit", renderFit),
  ("state", renderState),
  ("slot", renderSlot),
  ("workerseed", renderWorkerSeed),
  ("asyncprogram", renderAsyncProgram),
  ("helpcollect", renderCollect),
  ("loader", renderLoader),
  ("columns", renderColumns),
  ("busy", renderBusy),
  ("age", renderAge),
  ("land", renderLand),
  ("nexthunk", renderNextHunk),
  ("place", renderPlace),
  ("kept", renderKept),
  ("input", renderInput),
  ("context", renderContext),
  ("timer", renderTimer),
  ("waits", renderWaits),
  ("gitlog", renderGitLog),
  ("gutter", renderGutter),
  ("diffpath", renderDiffPath),
  ("leandoctoken", renderDocToken),
  ("leandocentries", renderDocEntries),
  ("leandocrun", renderDocRun),
  ("leandocnav", renderDocNav),
  ("leandocfill", renderDocFill),
  ("leandocprefetch", renderDocPrefetch),
  ("leandocweb", renderDocWeb),
  ("leandocsummary", renderDocSummary),
  ("leandochover", renderDocHover),
  ("leandocdisplay", renderDocDisplay),
  ("leandocmute", renderDocMute),
  ("elispkind", renderElispKind),
  ("elispcut", renderElispCut),
  ("leanhighlight", renderHighlight),
  ("leanvisible", renderLeanVisible),
  ("leanmeaning", renderLeanMeaning),
  ("leansig", renderLeanSig),
  ("leanstring", renderLeanString),
  ("leanparts", renderLeanParts),
  ("lenspick", renderLensPick),
  ("lensafter", renderLensAfter),
  ("lenschain", renderLensChain),
  ("lensresult", renderLensResult),
  ("lensverdict", renderLensVerdict),
  ("lenscloses", renderLensCloses),
  ("lensmark", renderLensMark),
  ("lensauto", renderLensAuto),
  ("leanspin", renderLeanSpin),
  ("lensstatement", renderLensStatement),
  ("lenssuggest", renderLensSuggest),
  ("lenssteps", renderLensSteps),
  ("lensfold", renderLensFold),
  ("lenssection", renderLensSection),
  ("lenslocal", renderLensLocal),
  ("lensmix", renderLensMix),
  ("lensfresh", renderLensFresh),
  ("lensstep", renderLensStep),
  ("lenslayout", renderLensLayout),
  ("lensgroups", renderLensGroups),
  ("lensdiffer", renderLensDiffer),
  ("lensnumber", renderLensNumber),
  ("lenssplit", renderLensSplit),
  ("lenslinear", renderLensLinear),
  ("lensconstraint", renderLensConstraint),
  ("lensvectors", renderLensVectors),
  ("lensfacts", renderLensFacts),
  ("lensomega", renderLensOmega),
  ("leanjump", renderLeanJump),
  ("mathspans", ("=" ++ renderMathSpans ·)),
  ("mathcolumn", ("=" ++ renderMathColumn ·)),
  ("mathwidth", ("=" ++ renderMathWidth ·)),
  ("mathvector", ("=" ++ renderMathVector ·)),
  ("mathaligned", ("=" ++ renderMathAligned ·)),
  ("matharrow", ("=" ++ renderMathArrow ·)),
  ("mathgroup", ("=" ++ renderMathGroup ·)),
  ("mathunder", ("=" ++ renderMathUnder ·)),
  ("orgkind", ("=" ++ renderOrgKind ·)),
  ("orgmarks", ("=" ++ renderOrgMarks ·)),
  ("mathroot", ("=" ++ renderMathRoot ·)),
  ("mathcells", ("=" ++ renderMathCells ·)),
  ("mathtokens", ("=" ++ renderMathTokens ·)),
  ("trimtail", renderTrim),
  ("statuslazy", renderStatusLazy),
  ("loadpath", renderLoadPath),
  ("tagbarindex", renderTagbarIndex),
  ("tagbarrefresh", renderTagbarRefresh),
  ("blameleader", renderBlameLeader),
  ("blameheader", renderBlameHeader),
  ("panelsettle", renderPanelSettle),
  ("blamecomplete", renderBlameComplete),
  ("tagbar", renderTagbar),
  ("clip", renderClip),
  ("label", renderLabel),
  ("status", renderStatus),
  ("subject", renderSubject),
  ("splitdiff", renderSplit),
  ("spell", renderSpell),
  ("results", renderResults),
  ("gitlabel", renderGitLabel),
  ("panelfill", renderPanelFill),
  ("open", renderOpen),
  ("role", renderRole),
  ("center", renderCenter),
  ("reveal", renderReveal),
  ("adopt", renderAdopt),
  ("left", renderLeft),
  ("qf", renderQf),
  ("pad", renderPad),
  ("blame", renderBlame),
  ("orgtail", renderOrgTail),
  ("orgformat", renderOrgFormat),
  ("workerrow", renderWorkerRow),
  ("helpprintable", renderHelpPrintable),
  ("helpitems", renderHelpItems),
  ("qfname", renderQfName)]

def main (args : List String) : IO UInt32 := do
  let command := args.headD ""
  let render? := if command == "parity" then some renderParity
    else (commands.lookup command).map perLine
  match render? with
  | some render =>
      (render (← readInput (args.drop 1))).forM IO.println
      return 0
  | none =>
      IO.eprintln s!"unknown command: {command}"
      IO.eprintln ("commands: " ++ " ".intercalate ("parity" :: commands.map (·.1)))
      return 1
