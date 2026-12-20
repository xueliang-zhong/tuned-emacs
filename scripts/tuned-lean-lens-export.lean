-- Write what Lean sees in a file, for `tuned-lean-lens.el'.
-- Usage: lean --run tuned-lean-lens-export.lean INPUT OUTPUT
-- One JSON array a line, in the order Lean met them.  Places are lines from
-- 1 and columns in characters from 0.
--   ["t", KIND, L1, C1, L2, C2, BEFORE, AFTER]  a tactic written in the file
--   ["m", WRITTEN, L1, C1, L2, C2, FROM, TO]    a macro expansion step;
--                        WRITTEN is 1 when FROM is the text of the file
--   ["e", L1, C1, L2, C2, TEXT]                 an error
--   ["d", NAME, THEOREM, L1, C1, L2, C2, AXIOMS]
--                        a declaration of the file and every axiom it rests
--                        on, through the lemmas it uses
--   ["end"]                                     the table is complete
import Lean
open Lean Elab

abbrev Rows := IO.Ref (Array String)

def place (map : FileMap) (start stop : String.Pos.Raw) : List Json :=
  let a := map.toPosition start
  let b := map.toPosition stop
  [a.line, a.column, b.line, b.column]

def push (rows : Rows) (items : List Json) : IO Unit :=
  rows.modify (·.push (Json.arr items.toArray).compress)

/-- Whether the user wrote `stx`, rather than a macro. -/
def written (stx : Syntax) : Bool :=
  match stx.getHeadInfo with
  | .original .. => true
  | _ => false

/-- `stx` as source text, without the hygiene marks of macro names. -/
def show' (ctx : ContextInfo) (lctx : LocalContext) (stx : Syntax) :
    IO String := do
  try
    let fmt ← ctx.runMetaM lctx do
      PrettyPrinter.ppCategory (if stx.getKind.toString.startsWith
        "Lean.Parser.Command" then `command else `term) stx
    return (fmt.pretty 70).replace "✝" ""
  catch _ => return (toString stx.prettyPrint).replace "✝" ""

partial def walk (map : FileMap) (rows : Rows) (ctx? : Option ContextInfo) :
    InfoTree → IO Unit
  | .context c t => walk map rows (c.mergeIntoOuter? ctx?) t
  | .hole _ => pure ()
  | .node info children => do
    if let some ctx := ctx? then
      let stx := info.stx
      if let some start := stx.getPos? then
        let at' := place map start (stx.getTailPos?.getD start)
        match info with
        | .ofMacroExpansionInfo m =>
          let flag : Nat := if written stx then 1 else 0
          let from' ← if written stx then
              pure (String.Pos.Raw.extract map.source start
                (stx.getTailPos?.getD start))
            else show' ctx m.lctx m.stx
          push rows ([("m" : Json), (flag : Json)] ++ at' ++
            [(from' : Json),
              (← show' ctx m.lctx m.output : Json)])
        | .ofTacticInfo t =>
          if written stx && !stx.isAtom then
            let before ← { ctx with mctx := t.mctxBefore }.ppGoals t.goalsBefore
            let after ← { ctx with mctx := t.mctxAfter }.ppGoals t.goalsAfter
            push rows ([("t" : Json), (stx.getKind.toString : Json)] ++ at' ++
              [(before.pretty : Json), (after.pretty : Json)])
        | _ => pure ()
    for child in children do
      walk map rows (info.updateContext? ctx?) child

unsafe def main (args : List String) : IO Unit := do
  let [input, output] := args | throw (IO.userError "usage: INPUT OUTPUT")
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let rows ← IO.mkRef #[]
  let context := Parser.mkInputContext (← IO.FS.readFile input) input
  let map := context.fileMap
  let (header, parser, messages) ← Parser.parseHeader context
  let opts := Elab.async.set {} false
  let (env, messages) ← processHeader header opts messages context
  let start := Command.mkState env messages opts
  let state ← IO.processCommands context parser
    { start with infoState := { enabled := true } }
  for tree in state.commandState.infoState.trees do
    walk map rows none tree
  for message in state.commandState.messages.toList do
    if message.severity matches .error then
      let a := message.pos
      let b := message.endPos.getD a
      push rows ["e", a.line, a.column, b.line, b.column,
        ← message.data.toString]
  let env := state.commandState.env
  for (name, info) in env.constants.map₂.toList do
    if (privateToUserName name).isInternalDetail then continue
    let core : CoreM (Array Name) := do
      let some ranges ← findDeclarationRanges? name | return #[]
      let axioms ← collectAxioms name
      let a := ranges.range.pos
      let b := ranges.range.endPos
      let theorem' : Nat := if info matches .thmInfo _ then 1 else 0
      let items : List Json := [("d" : Json), ((privateToUserName name).toString : Json),
        (theorem' : Json), (a.line : Json), (a.column : Json), (b.line : Json),
        (b.column : Json), Json.arr (axioms.map fun x => (x.toString : Json))]
      push rows items
      return axioms
    discard <| (core.run' { fileName := input, fileMap := map } { env }).toIO'
  push rows ["end"]
  IO.FS.writeFile output (String.intercalate "\n" (← rows.get).toList ++ "\n")
