-- Write the documentation table of this toolchain for `tuned-lean-doc.el'.
-- Usage: lean --run tuned-lean-doc-export.lean OUTPUT-FILE
-- One JSON array [category, first token, syntax kind, documentation] a line.
-- The categories: `basic' (written here), Lean's parser categories, and
-- `type' and `decl' for the documented types and other declarations of the
-- library.
import Lean
open Lean Parser

/-- The symbols and keywords a beginner meets first, which Lean itself does
not document, or only for a special case.  Each code block compiles alone. -/
def basics : List (String × String) := [
  (":=", "`:=` gives the definition: what stands before it is declared to be what stands after it.\n\n```lean\ndef two : Nat := 2\ntheorem two_is_two : two = 2 := rfl\n```"),
  (":", "`:` states a type: `x : α` says that `x` has type `α`. In a theorem the type after `:` is the statement being proved.\n\n```lean\ndef inc (n : Nat) : Nat := n + 1\n```"),
  ("=>", "`=>` separates a pattern or the argument of a function from its result, in `fun`, `match` and `cases`.\n\n```lean\ndef double : Nat → Nat := fun n => 2 * n\n```"),
  ("|", "`|` starts one alternative: a case of pattern matching or a constructor of an inductive type.\n\n```lean\ninductive Color where\n  | red\n  | green\n\ndef isRed : Color → Bool\n  | .red => true\n  | .green => false\n```"),
  ("def", "`def` defines a function or a value: a name, its parameters, its type after `:` and its body after `:=`.\n\n```lean\ndef add3 (n : Nat) : Nat := n + 3\n```"),
  ("theorem", "`theorem` names a proof: the type after `:` is the statement and the body after `:=` proves it.\n\n```lean\ntheorem add_zero' (n : Nat) : n + 0 = n := rfl\n```"),
  ("example", "`example` checks a definition or a proof without giving it a name.\n\n```lean\nexample : 2 + 2 = 4 := rfl\n```"),
  ("structure", "`structure` declares a record type: a single constructor with named fields.\n\n```lean\nstructure Point where\n  x : Nat\n  y : Nat\n\ndef origin : Point := { x := 0, y := 0 }\n```"),
  ("inductive", "`inductive` declares a type by listing its constructors, the only ways to build a value of it.\n\n```lean\ninductive Tree where\n  | leaf\n  | node (left right : Tree)\n```"),
  ("class", "`class` declares a structure that Lean finds by itself wherever an argument is written `[C α]`; `instance` provides it.\n\n```lean\nclass Greet (α : Type) where\n  greet : α → String\n```"),
  ("instance", "`instance` gives the value of a type class for a type, so that Lean can find it by itself.\n\n```lean\ninstance : Inhabited Bool := ⟨false⟩\n```"),
  ("where", "`where` introduces the fields of a structure, the constructors of an inductive type, or local definitions after a body.\n\n```lean\ndef quad (n : Nat) : Nat := twice (twice n)\n  where twice (m : Nat) : Nat := 2 * m\n```"),
  ("fun", "`fun x => e` is the function that takes `x` and returns `e`.\n\n```lean\n#eval (fun x => x + 1) 2\n```"),
  ("λ", "`λ` is another spelling of `fun`.\n\n```lean\n#eval (λ x => x + 1) 2\n```"),
  ("→", "`α → β` is the type of functions from `α` to `β`. Between propositions it reads \"implies\".\n\n```lean\ntheorem self (p : Prop) : p → p := fun h => h\n```"),
  ("←", "`← e` in a `do` block runs `e` and uses its result; in `rw [← h]` it rewrites with `h` from right to left.\n\n```lean\ntheorem back (a b : Nat) (h : a = b) : b = a := by\n  rw [← h]\n```"),
  ("⊢", "`⊢` (read \"turnstile\") shows in a goal: above it is what you have, the hypotheses, and after it what is left to prove. In a tactic it names the goal itself, as in `simp at h ⊢`, which works on the hypothesis `h` and on the goal. `|-` is its plain spelling.\n\n```lean\ntheorem t (a b : Nat) (h : a + 0 = b) : a = b := by\n  simp at h ⊢\n  exact h\n```"),
  ("|-", "`|-` is the plain spelling of `⊢`: it names the goal in a tactic, as in `simp at h |-`.\n\n```lean\ntheorem t (a b : Nat) (h : a + 0 = b) : a = b := by\n  simp at h |-\n  exact h\n```"),
  ("at", "`at` says where a tactic works: `at h` on the hypothesis `h`, `at h ⊢` on it and on the goal, `at *` on everything. Without it a tactic works on the goal.\n\n```lean\ntheorem t (a b : Nat) (h : a + 0 = b) : a = b := by\n  rw [Nat.add_zero] at h\n  exact h\n```"),
  ("with", "`with` follows what is taken apart, and then comes one case for each way it was built: in `induction` and `cases`, and in `match`. After a structure it gives the fields to change, `{ p with y := 5 }`.\n\n```lean\ntheorem t (n : Nat) : 0 + n = n := by\n  induction n with\n  | zero => rfl\n  | succ k ih => omega\n\nstructure P where\n  x : Nat\n  y : Nat\n\ndef p : P := { x := 1, y := 2 }\ndef q : P := { p with y := 5 }\n```"),
  ("then", "`then` ends the condition of an `if`, and `else` begins what is used when it does not hold.\n\n```lean\ndef sign (n : Int) : Int :=\n  if n < 0 then -1 else 1\n```"),
  ("else", "`else` follows the `then` of an `if`: what is used when the condition does not hold.\n\n```lean\ndef sign (n : Int) : Int :=\n  if n < 0 then -1 else 1\n```"),
  ("in", "`in` limits a command to the one after it: `open Nat in` opens the namespace for it only, and `set_option ... in` sets the option for it only.\n\n```lean\nopen Nat in\n#check succ\n```"),
  ("..", "`..` in a structure value leaves the other fields to their default values.\n\n```lean\nstructure P where\n  x : Nat\n  y : Nat := 0\n\ndef p : P := { x := 1, .. }\n```"),
  ("attribute", "`attribute [simp] name` gives an attribute to a declaration that already exists, here making `simp` use it.\n\n```lean\ntheorem one_add_one : 1 + 1 = 2 := rfl\n\nattribute [simp] one_add_one\n```"),
  ("#check", "`#check e` shows the type of `e` without evaluating it.\n\n```lean\n#check Nat.succ\n```"),
  ("import", "`import M` makes the declarations of module `M` available. Imports come before everything else in a file.\n\n```lean\nimport Init\n```"),
  ("deriving", "`deriving` asks Lean to write instances for a new type, such as printing or equality.\n\n```lean\ninductive Bit where\n  | zero\n  | one\n  deriving Repr, BEq\n```")]

/-- Whether a declaration of type `e` is a type, or makes one. -/
def makesType : Expr → Bool
  | .forallE _ _ body _ => makesType body
  | .sort _ => true
  | _ => false

unsafe def main (args : List String) : IO Unit := do
  let [output] := args | throw (IO.userError "usage: OUTPUT-FILE")
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[`Lean] {} (loadExts := true)
  let categories := (parserExtension.getState env).categories
  let mut out := #[]
  let row (cat token kind doc : String) := (Json.arr #[cat, token, kind, doc]).compress
  for (token, doc) in basics do
    out := out.push (row "basic" token token doc)
  for cat in [`tactic, `conv, `term, `command, `attr] do
    let some c := categories.find? cat | continue
    for (kind, _) in c.kinds.toList do
      try
        let (_, p) ← mkParserOfConstant categories kind |>.run { env, opts := {} }
        let tokens := match p.info.firstTokens with
          | .tokens ts => ts
          | .optTokens ts => ts
          | _ => []
        let doc := (← findDocString? env kind).getD ""
        for t in tokens do
          -- Undocumented tokens too: `#check' is one token, not `check'.
          out := out.push (row cat.toString t.trimAscii.toString kind.toString doc)
      catch _ => pure ()
  for (name, info) in env.constants.toList do
    if name.isInternalDetail || isPrivateName name then continue
    let some doc ← findDocString? env name | continue
    let token := name.toString (escape := false)
    let cat := if makesType info.type then "type" else "decl"
    out := out.push (row cat token token doc)
  IO.FS.writeFile output (String.intercalate "\n" out.toList ++ "\n")
