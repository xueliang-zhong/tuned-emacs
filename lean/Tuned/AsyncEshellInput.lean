/-
# Async eshell: who can be typed to

Only a program this Emacs starts can be typed to.  A line in the worker gets
no keys.  Measured on the current code, with `sh` for comparison:

| line                              | before                       |
| --------------------------------- | -------------------------- |
| `cat`, `env cat`, `time cat`      | prints eshell's usage      |
| `cat > o`, `cat >> o`             | usage, and `o` is empty    |
| `cat -n`, `cat -`                 | nothing                    |
| `cat f -`                         | `f`, then ends             |
| `cat < f`                         | "does not support input redirection" |
| `cd sub && cat > ../o`            | usage                      |

## Specification

* K1 keys: a part whose first command reads the keyboard is run by `sh`, so
  you can type to it: `cat` with no file, or with `-` among its files, through
  `env` and `time`.
* K2 input from a file: a part with `<` is run by `sh`, eshell having no `<`.
  A `<` in quotes or brackets (`echo (< 1 2)`) or in `#<buffer …>` is not one.
* K3 nothing else moves: every other line goes where it goes today.  `cat f`
  stays eshell's.
* K4 yours stay yours: a part with a word only eshell can run (your own `cat`
  among them) stays eshell's.

`route` below is the specification (`tuned-async-eshell--worker-line-p`),
`old` what the code did before.

## What no proof here can say

Whether a program reads its input cannot be told from its name in general.
The claim is for `cat`, the one built-in that reads; every other program is
already started here when it stands alone.  A reader inside a line that only
eshell can run (a Lisp form, a `for` around `cd`, `*cat`) still gets no keys.
-/

import Tuned.AsyncEshellRoute

namespace Tuned.AsyncEshellInput

open Tuned.AsyncEshellRoute (Route routeSh)

/-! ## When `cat` reads the keyboard

No option of `cat` takes a value, so each argument is one of these. -/

inductive Arg
  | option     -- `-n`
  | dash       -- `-`
  | dashDash   -- `--`
  | file
  deriving DecidableEq, Repr

inductive Src
  | keys
  | file
  deriving DecidableEq, Repr

/-- What `cat` reads from, in order.  `opts`: `--` has not been seen. -/
def operands : Bool → List Arg → List Src
  | _, [] => []
  | opts, .dash :: r => .keys :: operands opts r
  | true, .option :: r => operands true r
  | true, .dashDash :: r => operands false r
  | _, _ :: r => .file :: operands false r

def reads (args : List Arg) : Bool :=
  let s := operands true args
  s.isEmpty || s.contains .keys

/-- Any number of options and no file: the keyboard. -/
theorem options_alone_read (args : List Arg) (h : ∀ a ∈ args, a = .option) :
    reads args = true := by
  have : operands true args = [] := by
    induction args with
    | nil => rfl
    | cons a r ih =>
        have ha : a = .option := h a (by simp)
        subst ha
        simpa [operands] using ih (fun b m => h b (by simp [m]))
  simp [reads, this]

theorem dash_is_among_the_operands (args : List Arg) (mem : .dash ∈ args) :
    ∀ opts, .keys ∈ operands opts args := by
  induction args with
  | nil => cases mem
  | cons a r ih =>
      intro opts
      rcases List.mem_cons.mp mem with here | later
      · subst here; cases opts <;> simp [operands]
      · cases a <;> cases opts <;> simp [operands, ih later]

/-- A `-` anywhere, among any files: the keyboard. -/
theorem a_dash_reads (args : List Arg) (mem : .dash ∈ args) :
    reads args = true := by
  simp [reads, dash_is_among_the_operands args mem true]

theorem files_do_not_read (n : Nat) :
    reads (List.replicate (n + 1) .file) = false := by
  have keys : ∀ m opts, .keys ∉ operands opts (List.replicate m .file) := by
    intro m
    induction m with
    | zero => intro opts; cases opts <;> simp [operands]
    | succ k ih =>
        intro opts
        cases opts <;> simp [List.replicate_succ, operands, ih]
  have h := keys (n + 1) true
  simp [List.replicate_succ, operands] at h
  simp [reads, List.replicate_succ, operands, h]

/-! ## Where a part goes -/

/-- One part of a line: what stands between `;`, `&&` and `||`. -/
structure Part where
  cat : Option (List Arg)  -- its first command is `cat`, with these
  from_ : Bool             -- it has a `<`
  only : Bool              -- a word only eshell can run
  sh : Bool                -- already written for `sh`
  base : Route             -- where its words send it today
  deriving DecidableEq, Repr

def keys (p : Part) : Bool :=
  match p.cat with
  | some args => reads args && !p.from_
  | none => false

/-- Before. -/
def old (p : Part) : Route := routeSh p.sh p.only p.base

/-- The specification. -/
def route (p : Part) : Route :=
  routeSh (p.sh || p.from_ || keys p) p.only p.base

/-- K1. -/
theorem keyboard_reader_goes_to_sh (p : Part) (k : keys p = true)
    (free : p.only = false) : route p = .spawn := by
  simp [route, routeSh, k, free]

/-- K2. -/
theorem input_from_a_file_goes_to_sh (p : Part) (f : p.from_ = true)
    (free : p.only = false) : route p = .spawn := by
  simp [route, routeSh, f, free]

/-- K3. -/
theorem nothing_else_moves (p : Part) (k : keys p = false)
    (f : p.from_ = false) : route p = old p := by
  simp [route, old, k, f]

/-- K4. -/
theorem yours_stay (p : Part) (mine : p.only = true) : route p = p.base := by
  simp [route, routeSh, mine]

/-! ## What the code did before -/

def bareCat : Part :=
  { cat := some [], from_ := false, only := false, sh := false,
    base := .worker }

def catFromFile : Part :=
  { cat := some [], from_ := true, only := false, sh := false,
    base := .worker }

theorem old_bare_cat_gets_no_keys :
    keys bareCat = true ∧ old bareCat = .worker ∧ route bareCat = .spawn := by
  decide

theorem old_input_from_a_file_fails :
    old catFromFile = .worker ∧ route catFromFile = .spawn := by
  decide

end Tuned.AsyncEshellInput
