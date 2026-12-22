import Lean

/-!
# What a proof really shows

`#cover «f»` looks at the function `f` of the Lisp and prints one line:

    cover|f|STATUS|INTENTS|AXIOMS

The proof module of `f` has these names:

* `f.pre`, `f.post`: the contract
* `f.covered : f.Covered f.pre f.post`
* `f.example`: some arguments satisfy `pre`, so the contract is not empty
* `f.total`, only if it is true: all arguments satisfy `pre`
* `f.intent_...`: what the user is promised beyond that

STATUS is `proved` with `f.total`, `given` without it, and `open` when
something is missing.  The type of each is compared with what it has to be, so
a theorem with the right name and a weaker statement counts for nothing.
-/

namespace Cover.Report

open Lean Meta Elab Command

/-- The axioms of Lean's own logic. -/
def standard : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- `∀ x₁ ... xₙ, p x₁ ... xₙ`, or `∃` with `ex`, for `p : Val → ... → Prop`. -/
def closing (ex : Bool) (p : Expr) : MetaM Expr := do
  forallTelescope (← inferType p) fun xs _ => do
    let body := (mkAppN p xs).headBeta
    if ex then xs.foldrM (fun x b => do mkAppM ``Exists #[← mkLambdaFVars #[x] b]) body
    else mkForallFVars xs body

/-- Whether `name` is a theorem that shows `type`. -/
def shows (name : Name) (type : Expr) : MetaM Bool := do
  match (← getEnv).find? name with
  | some (.thmInfo info) => isDefEq info.type type
  | _ => return false

def axiomsOf (names : List Name) : CoreM (List Name) := do
  let mut all : List Name := []
  for name in names do
    for a in ← collectAxioms name do
      unless all.contains a || standard.contains a do all := all ++ [a]
  return all

def line (f : Name) : MetaM String := do
  let env ← getEnv
  let label := f.componentsRev.head!.toString (escape := false)
  let missing (why : String) := s!"cover|{label}|open||{why}"
  let some covered := env.find? (f ++ `Covered) | return missing "not generated"
  for part in [`pre, `post] do
    unless env.contains (f ++ part) do return missing s!"{part} is missing"
  let pre := mkConst (f ++ `pre)
  let statement := mkAppN (mkConst covered.name) #[pre, mkConst (f ++ `post)]
  unless ← (try isTypeCorrect statement catch _ => pure false) do
    return missing "the contract has the wrong type"
  unless ← shows (f ++ `covered) statement do
    return missing "covered does not show the statement"
  unless ← shows (f ++ `example) (← closing true pre) do
    return missing "example does not show that some arguments satisfy pre"
  let total ← shows (f ++ `total) (← closing false pre)
  let intents := env.constants.fold (init := []) fun found name info =>
    match info, name with
    | .thmInfo _, .str parent s =>
        if parent == f && s.startsWith "intent_" then name :: found else found
    | _, _ => found
  let used := [f ++ `covered, f ++ `example] ++ (if total then [f ++ `total] else [])
  let axioms ← axiomsOf (used ++ intents)
  if axioms.contains ``sorryAx then return missing "a proof uses sorry"
  let labels := intents.map fun n => n.componentsRev.head!.toString (escape := false)
  let labels := labels.toArray.qsort (· < ·) |>.toList
  return s!"cover|{label}|{if total then "proved" else "given"}|{",".intercalate labels}|{",".intercalate (axioms.map toString)}"

/-- Print the line of a function. -/
elab "#cover " f:ident : command => do
  logInfo (← liftTermElabM (line (`Cover.Lisp ++ f.getId)))

end Cover.Report
