# `deftheorem`: one Lisp file, tested by Emacs and proved by Lean

Design document for the agents who will build it.
Status: M1 to M6 are built. Section 11 says what they showed.
Written 2026-12-22 against `tuned-emacs` commit `6aea164`.

## 1. The idea

A theorem is written in Emacs Lisp, next to the function it is about:

```elisp
(defun tuned-completion--wrap-index (index delta count)
  "Return INDEX moved by DELTA modulo COUNT, as the menu wraps."
  (mod (+ index delta) count))

(deftheorem tuned-completion-wrap-index-in-range
    ((index int) (delta int) (count int))
  "The wrapped index is always a valid position in the menu."
  :given (< 0 count)
  :by (lean "Tuned.Theorems.Completion")
  (let ((i (tuned-completion--wrap-index index delta count)))
    (and (<= 0 i) (< i count))))
```

The same form has three readings:

| Who reads it      | What it becomes                                               |
|-------------------|---------------------------------------------------------------|
| Emacs, normal use | Nothing. No code, no load time.                               |
| Emacs, test run   | An ERT property test on a few hundred generated inputs.       |
| Lean              | A proposition about all inputs, with a machine-checked proof. |

ERT tests the real function in the real Emacs, but only on some inputs.
Lean covers every input, but of a model of Emacs Lisp. Each covers what the
other cannot. If Lean proves a claim and ERT refutes it, the model of the
language is wrong, and that disagreement is itself a valuable result.

## 2. What this adds to `lean/`

Today a proof in `lean/` is about a model written by hand. The model is tied
to the Lisp by a fingerprint and a differential test. With `deftheorem` the
Lean definition is **generated from the Lisp source**, so for the functions
it covers there is no hand-written model to keep in step.

| | Hand-written model (today) | `deftheorem` |
|---|---|---|
| Lean definition | Written by an agent | Generated from the `defun` |
| Claim | Written in Lean | Written in Lisp, beside the code |
| Test of the claim | A separate ERT test | The same form |
| Good for | State machines, timers, windows, processes | Pure functions |

The two live side by side. Existing models, `model-manifest.el`,
`Tuned/Spec.lean` and `axioms.txt` keep working unchanged. Do not migrate a
model only for tidiness.

## 3. Goals and non-goals

Goals:

1. One source of truth: function, claim and test in one `.el` file.
2. Stock Emacs 30.1 or later runs the file. Lean is never needed to use it.
3. Zero cost at startup.
4. A proof cannot silently be about something other than the Lisp.
5. A failure tells an agent what to do next.

Non-goals for the first version:

- Buffers, windows, processes, timers, text properties, floats.
- Dynamic binding, global writes and mutation (`setcar`, `nreverse`, ...).
- Automatic proof of hard theorems. Agents write those in Lean.
- A Lisp runtime in Lean. That is a separate project; section 10 has the link.

## 4. The form

```
(deftheorem NAME ((VAR SORT) ...)
  [DOCSTRING]
  [:given CONDITION]
  [:by PROOF]
  CLAIM)
```

**Meaning.** For all values of the variables in their sorts, if CONDITION
evaluates to non-nil, then evaluating CLAIM **terminates, signals no error
and returns non-nil**. Both readings must implement exactly this sentence.
A claim about `(car xs)` therefore also claims that `xs` is a list.

**Sorts** in version 1:

| Sort          | Lisp values                                  | Lean type                  |
|---------------|----------------------------------------------|----------------------------|
| `int`         | integers, bignums included                   | `Int`                      |
| `nat`         | integers from 0                              | `Nat`                      |
| `bool`        | `t`, `nil`                                   | `Bool`                     |
| `string`      | strings without text properties or raw bytes | `String`                   |
| `(list SORT)` | proper lists                                 | `List` of the element type |
| `val`         | any value of the model                       | `Val`                      |

**`:given`** is an ordinary Lisp expression over the variables. If it signals
or does not terminate it does not hold, and the case is skipped.

**`:by`** says where the proof comes from. Emacs ignores it.

| Value             | Meaning                                                     |
|-------------------|-------------------------------------------------------------|
| absent            | Tested only. Reported as `tested`, never as proved.         |
| `auto`            | Lean closes it with the project tactic `elisp_auto`.        |
| `(lean "MODULE")` | The proof is in that Lean module, under the theorem's name. |

There is no Lisp tactic language. Agents already work well in real Lean
files, with goals and error messages, and `tuned-lean-lens` shows those goals.

Names are global. The ERT test is called `theorem/NAME`. The macro has the
short name because it is a language form; helpers use `tuned-theorem--`. If
this is ever published to MELPA, rename the macro to `tuned-deftheorem` there.

## 5. Architecture

```
                     lisp/tuned-foo.el
                 defun  +  deftheorem
                    /                \
        Emacs macro                    lean/theorem-export.el
             |                                  |
      ERT property test         lean/Tuned/Generated/Foo.lean
      on the real function       definitions + NAME.Statement
             |                                  |
             |                  lean/Tuned/Theorems/Foo.lean
             |                     proofs, written by agents
             |                                  |
             +---------- report and CI ---------+
```

| File                           | Role                                               |
|--------------------------------|----------------------------------------------------|
| `lisp/tuned-theorem.el`        | The macro, sorts, generators, shrinking            |
| `lean/theorem-export.el`       | Lisp to Lean translator, batch only                |
| `lean/Tuned/Elisp/Val.lean`    | Values, signals, `Res`, `Holds`                    |
| `lean/Tuned/Elisp/Prim.lean`   | The primitives: `car`, `mod`, `append`, ...        |
| `lean/Tuned/Elisp/Lemmas.lean` | Lemmas about them, and `elisp_auto`                |
| `lean/Tuned/Generated/*.lean`  | Generated and committed. Never edited.             |
| `lean/Tuned/Theorems/*.lean`   | Proofs by hand                                     |
| `tests/tuned-theorem-tests.el` | Tests of the macro; runs all theorems              |
| `tests/tuned-theorem-lean-tests.el` | The model and the exporter against Emacs     |

## 6. The Emacs side

`tuned-theorem-mode` decides the expansion:

- `nil`, the default: `deftheorem` expands to `nil`.
- `ert`: it expands to an `ert-deftest`.

A file that uses it starts with `(eval-when-compile (require 'tuned-theorem))`.
In the prototype, the compiled file then contains no trace of the theorem and
loads neither `tuned-theorem` nor `ert`.

The test runner binds the mode to `ert` and loads the `.el` source by its
full name. An `.elc` has its theorems already expanded to nothing, so loading
one would report success with zero tests. The runner must fail when it finds
fewer theorems than the source files contain.

Rules for the property test:

- **Reproducible.** Fixed seed, using the same generator as
  `tests/tuned-pure-model-tests.el`.
- **Small first.** Sizes grow from 0, so `nil`, `0` and `""` come early.
- **Not vacuous.** 200 cases must satisfy `:given`. If 2,000 attempts do not
  give 200, the test fails with `too-few-cases` rather than passing.
- **Errors are failures.** A signal inside CLAIM fails the test, and the
  report still names the inputs.
- **Inputs are protected.** Compare the arguments with a copy taken before
  the call. A function that changes its input is outside the subset.
- **Shrinking.** Before reporting, try smaller integers and shorter lists.

A failure prints data that can be pasted into a new test:

```
theorem/bad-claim: counterexample ((xs (0 1)))
```

## 7. The Lean side

### 7.1 Semantics

```lean
inductive Val where
  | int  (i : Int)
  | sym  (name : String)
  | str  (s : String)
  | cons (car cdr : Val)

inductive Signal where
  | wrongType (predicate : String) (v : Val)
  | arith
  | outOfRange (data : Val)
  | outside  -- not a signal: Emacs has a value here and the model has none

/-- `none`: does not terminate.  `some (.error e)`: signals `e`.
    `some (.ok v)`: returns `v`. -/
abbrev Res := ExceptT Signal Option

def Holds (r : Res Val) : Prop := ∃ v, r = pure v ∧ truthy v = true
```

This type carries the whole meaning from section 4: `Holds` is false for a
signal, for an endless loop and for `nil`.

Emacs has characters that are not in Unicode, such as raw bytes, and `concat`
can make a string of them. Lean's `String` cannot hold it, so the outcome is
`outside`. A claim that meets it is not proved. A `:given` that meets it counts
as true (`Assumed` in `Val.lean`), because in Emacs it may be: the theorem is
never let off an input that the model does not know.

Why these choices:

- **One untyped `Val`**, because Lisp is untyped. `nil` is one value,
  `.sym "nil"`: the symbol, false and the empty list at once.
- **Signals are modelled**, not replaced by a default value. `(car 5)` is an
  error in Emacs, so it must be one in Lean.
- **Recursion uses `partial_fixpoint`.** Lean accepts the definition without
  a termination proof and still gives an unfolding equation to prove with.
  Termination is then part of the theorem, for the inputs it covers. Never
  use `partial`: such a definition is opaque and nothing can be proved of it.

### 7.2 Translation

The exporter reads the form with Emacs's own `read` and prints Lean. A macro
it does not know is expanded one step at a time. `macroexpand-all` would also
apply compiler macros, which replace functions of the subset by others. Every
expression becomes a term of type `Res Val`. A variable or a literal has no
effect, so it is passed as it is.

| Lisp              | Lean                                 |
|-------------------|--------------------------------------|
| `x`               | `pure «x»`                           |
| `(f a b)`         | `(do Prim.f (← A) (← B))`            |
| `(if c a b)`      | `(do if truthy (← C) then A else B)` |
| `(let ((x e)) b)` | `(do let «x» ← E; B)`                |

Rules that matter:

1. **Every branch gets its own `do`.** `(← ...)` is lifted to the nearest
   `do`. A shared one would run a branch that Lisp never evaluates.
2. **Arguments run left to right**, so the first signal is the right one.
3. **`let` with several bindings is parallel.** Evaluate all values under
   fresh names before binding any of them. `let*` is nested `let`.
4. **An unknown form stops the export** with file, form and reason. Never
   guess and never emit an axiom or a placeholder.
5. **A free variable is an error**, except a `defconst` with a literal value.
6. Names are quoted, `«my-reverse»`, so they match the Lisp exactly.
7. Called functions are exported too, in dependency order.
8. Only a theorem with a `:by` is exported. One that is only tested may use all
   of Lisp.

**Assignments.** Lean has no variables that change. A form that assigns local
variables returns, beside its value, what they are now, and what follows binds
the same names again: `(setq x (cdr x))` becomes `let «x» ← Prim.cdr «x»`, and
an `if` that assigns `x` returns `(value, «x»)` from both branches. Arguments
are evaluated in order, so `(list x (setq x 1))` still sees the old `x` first.

**Loops.** A loop becomes a definition of its own, `«f».loop1`, a function of
the variables it reads and of those it assigns.

| Lisp      | Lean                              | Does it end?                |
|-----------|-----------------------------------|-----------------------------|
| `dolist`  | recursion on the list             | Lean sees that it does      |
| `dotimes` | recursion on the number of rounds | Lean sees that it does      |
| `while`   | `partial_fixpoint`                | That is part of the theorem |

`nreverse` is mutation, but the usual way to build a list is safe: a local
variable that starts as nil, is changed only by `push`, and is read once, by an
`nreverse` outside of any loop. Nothing else then has the conses it changes, so
it is `reverse`. Every other `nreverse` stops the export.

Also refused: a variable that hides one that is being assigned, and a function
that calls itself inside a loop.

The condition and the claim become definitions of their own, so they can be
run and compared with Emacs like any function. Generated for the example:

```lean
@[elisp] def «tuned-completion--wrap-index»
    («index» «delta» «count» : Val) : Res Val :=
  do Prim.mod (← Prim.add «index» «delta») «count»

@[elisp] def «tuned-completion-wrap-index-in-range».given
    («index» «delta» «count» : Val) : Res Val :=
  Prim.lt (Val.int 0) «count»

@[elisp] def «tuned-completion-wrap-index-in-range».claim ... := ...

@[elisp] def «tuned-completion-wrap-index-in-range».Statement : Prop :=
  ∀ («index» : Int) («delta» : Int) («count» : Int),
    Holds («tuned-completion-wrap-index-in-range».given (Val.int «index») ...) →
    Holds («tuned-completion-wrap-index-in-range».claim (Val.int «index») ...)
```

`Generated/Check.lean` then uses each proof as a proof of its statement, so a
missing proof, or one of something else, fails the build.

### 7.3 Proofs

A proof module proves the generated statement by name:

```lean
theorem «tuned-completion-wrap-index-in-range» :
    «tuned-completion-wrap-index-in-range».Statement := by
  ...
```

The claim is never retyped in Lean. A proof therefore cannot weaken it, and a
change to the Lisp changes the statement and breaks an outdated proof.

The usual shape of a proof: first show what the Lisp function computes on
well-formed input as a plain Lean function (`my-reverse` on a list is
`List.reverse`), then use Lean's own library. Put reusable facts about
primitives in `Lemmas.lean`.

### 7.4 The subset

Version 1: `if`, `cond`, `and`, `or`, `when`, `unless`, `not`, `let`, `let*`,
`progn`, `quote`, calls to exported functions, and

- lists: `cons` `car` `cdr` `list` `nth` `nthcdr` `length` `append`
  `reverse` `member` `assoc`
- numbers: `+` `-` `*` `/` `mod` `%` `1+` `1-` `<` `<=` `>` `>=` `=` `min` `max`
- tests: `null` `consp` `listp` `atom` `integerp` `stringp` `symbolp` `equal`

Details that are easy to get wrong:

- `mod` follows the sign of the divisor (`Int.fmod`); `%` and `/` truncate
  (`Int.tmod`, `Int.tdiv`). `(mod 1 -5)` is `-4`. A zero divisor signals
  `arith-error`.
- `(append '(1 . 2) '(3))` signals `wrong-type-argument listp 2`.
- `eq` is allowed only when one side is a literal symbol, `t`, `nil` or a
  character. Identity of other values is not in the model.

Strings, the first part of version 2: `concat` `substring` `aref` `string=`
`string-equal` `string-empty-p` `string-prefix-p` `string-suffix-p`
`make-string`, and `cadr` `cddr` `car-safe` `cdr-safe` for lists.

Its second part: `setq` of local variables, `push`, `pop`, `prog1`, `while`,
`dolist`, `dotimes`, and `nreverse` as described in section 7.2.

Its last part: `mapcar`, `seq-filter`, `seq-find` and `seq-some` with a function
written out there, a `lambda` of one argument or a quoted name. The `lambda` may
read the variables around it and not assign them.

A rough scan of `lisp/` finds that 48 of 1,518 functions already fit version 1
(it also counted some string functions), and 64 with loops and lambdas. That
is enough to start. Real growth comes from splitting a pure decision out of a
function with effects, as `tuned-completion--window` and
`tuned-dired--reveal-plan` already do. Do that where it makes the Lisp better,
not to raise the count.

## 8. What is trusted

A proved theorem holds if these are right:

| Trusted | How it is checked |
|---|---|
| Lean's kernel and three standard axioms | `verify-axioms.sh`, extended to every theorem here |
| `Prim.lean` matches Emacs | Conformance test: every primitive, random and wrong-typed arguments, same value **or same signal** as Emacs |
| The exporter | Generated definitions are executable: run them and the real functions on the same inputs |
| Emacs and its byte compiler | Not checked here |

It does not cover a function that was advised or redefined at run time, nor
running out of memory or passing `max-lisp-eval-depth`. Say so in the README.

## 9. Checks in CI

Added to `.github/workflows/tuned-lean.yml`, in this order:

1. **Fresh.** Export again; any difference from the committed
   `Tuned/Generated/` fails. Use Emacs 31.1 only, as the job does now, since
   macro expansion can differ between versions.
2. **Built.** `lake build`.
3. **Proved.** Each `:by` has a theorem whose type is its `.Statement`, and it
   uses only the whitelisted axioms.
4. **Tested.** All `theorem/` tests, plus the two conformance tests.
5. **Sensitive.** Mutation check: break a function, such as `<` for `<=` or
   dropping `mod`. The ERT theorem or the Lean build must turn red.

The other CI jobs run only the ERT side, on every platform.

A report command prints one line per theorem:

```
proved   tuned-completion-wrap-index-in-range   lisp/tuned-completion.el:402
tested   tuned-completion-window-shows-index    lisp/tuned-completion.el:484
```

What an agent does when something fails:

| ERT | Lean | Meaning | Action |
|---|---|---|---|
| fails | not proved | The claim or the code is wrong | Decide which. Do not add a `:given` just to silence it. |
| passes | not proved | Unknown | Work on the proof; look for a missing lemma or a rare counterexample. |
| fails | proved | The model is wrong | Stop. Fix `Prim.lean` or the exporter first, and record it in `FINDINGS.md`. |
| passes | proved | Done | |

## 10. Plan

Each milestone is useful alone and ends in a check.

**M1. The macro.** `tuned-theorem.el` with ERT expansion, sorts, generators
and shrinking. *Done when* a false claim gives a small counterexample, an
unsatisfiable `:given` fails, and a compiled file with a theorem loads neither
`ert` nor `tuned-theorem`.

**M2. The semantics.** `Val.lean`, `Prim.lean` and the conformance test.
*Done when* every version 1 primitive agrees with Emacs, signals included.

**M3. End to end.** The exporter, and `tuned-completion--wrap-index` proved
from its real source. *Done when* editing that `defun` breaks the build.

**M4. CI.** The five checks and the report. *Done when* each check has been
seen to fail for its own reason.

**M5. Five real functions.** Start with these two, which passed the prototype's
ERT check on the real code, and pick three more from the scan:

```elisp
(deftheorem tuned-completion-window-shows-index
    ((index nat) (height nat) (count nat))
  "The menu shows the selected candidate and stays inside the list."
  :given (and (< 0 height) (< index count))
  (let ((w (tuned-completion--window index height count)))
    (and (<= 0 (car w))
         (<= (car w) index)
         (< index (+ (car w) (cdr w)))
         (<= (+ (car w) (cdr w)) count))))
```

*Then stop and judge:* effort per theorem, bugs found, and whether the claims
read better than the hand-written models. Continue only if they do.

**M6. Version 2 of the subset.**

Later, each with its own design:

- **Advanced assert.** `(tuned-assert COND)` inside a function is a run-time
  check. When Lean proves it holds at every call site, the check is removed.
  It reuses this translation, with an assert as one more signal.
- **Status in the editor.** Show `proved` or `tested` beside each theorem.
- **The Lean-native Lisp.** The headless interpreter can start from `Val`,
  `Res` and `Prim.lean`, and these files become its first test suite. Keep
  `Tuned/Elisp/` free of any import from the rest of `Tuned` so it can move.

## 11. What the prototype showed

Run on Lean 4.36.0 and GNU Emacs 29.3:

- A 40-line exporter turned `wrap-index` and a recursive `my-reverse`, with
  their theorems, into Lean that compiles.
- Both theorems were proved against the generated statements, using only
  `propext`, `Classical.choice` and `Quot.sound`.
- `partial_fixpoint` accepts recursion in `ExceptT Signal Option`.
- The same Lisp forms passed as ERT tests. Two false claims were caught: one
  with a counterexample, one by a division by zero.

Not tried yet: loops, strings, shrinking, the conformance tests, Emacs 31.1,
and any function larger than a few lines.

The `wrap-index` proof, as a pattern for the first agents:

```lean
theorem «tuned-completion-wrap-index-in-range» :
    «tuned-completion-wrap-index-in-range».Statement := by
  intro index delta count
  simp only
  rintro ⟨v, hv, ht⟩
  have h : 0 < count := by
    apply Classical.byContradiction
    intro hn
    simp [lt, toInt, ofBool, hn] at hv
    have : v = nil := (Except.ok.inj (Option.some.inj hv)).symm
    subst this
    simp [truthy] at ht
  have h0 : count ≠ 0 := by omega
  have h1 := Int.fmod_nonneg_of_pos (index + delta) h
  have h2 := Int.fmod_lt_of_pos (index + delta) h
  have h3 : ¬ (index + delta).fmod count < 0 := by omega
  refine ⟨t, ?_, by decide⟩
  simp [«tuned-completion--wrap-index», add, mod, le, lt, toInt, h0, h2, h3,
    ofBool, truthy, t, nil]
```

Half of it only turns the Lisp `:given` into `0 < count`. That step belongs in
one lemma per comparison in `Lemmas.lean`, and is the first job of
`elisp_auto`.

### After M5

Run on Lean 4.36.0 and GNU Emacs 31.1, on macOS. Five theorems are proved:

| Function | What a user would notice | Proof |
|---|---|---|
| `tuned-completion--wrap-index` | Moving always selects a candidate | 4 lines |
| `tuned-completion--window` | The selected candidate is visible | `auto` |
| `tuned-completion--side` | The menu fits on its side | `auto` |
| `tuned-lean-lens--mark` | The mark stays in the line | `auto` |
| `tuned-markdown-math--merge-max` | A merged column fits both rows | 60 lines |

- **Effort.** Straight-line functions over integers cost nothing beyond the
  claim: `elisp_auto` closes them. A product or a divisor that is a variable
  needs a lemma or two by hand. Recursion needs a real proof, most of it about
  what the function computes, which later theorems can use again.
- **Bugs found.** None in the five functions. The conformance test found one
  thing about Emacs: byte code and the function `nth` signal with different
  data on a dotted list. No claim of the subset can tell them apart.
- **Reading.** The claims are in the words of the code, and there is no model
  to keep in step. A hand-written model still says more where the point is a
  sequence of events.
- **Subset.** The exporter takes the bodies of 85 of 1,535 functions as they
  are, not counting whether the functions they call fit too.

### After M6

Four more theorems, one for each thing the subset gained:

| Function | What a user would notice | New here | Proof |
|---|---|---|---|
| `tuned-modeline--parse-head` | The branch is named | strings | 8 lines |
| `tuned-lean--spinning-among` | Who shows the loader | `seq-filter` | 25 lines |
| `tuned-markdown-math--starts` | Columns do not overlap | `dolist` | 85 lines |
| `tuned-markdown-math--find` | The search ends, on a match | `while` | 105 lines |

- **Effort.** A loop costs a real proof. Its shape is always the same: say
  what the loop has done after the rest of its input, by induction, and read
  the claim off that. For a `while`, the induction is on what gets smaller.
- **Bugs found.** None in the four functions.
- **Subset.** The exporter takes the bodies of 120 of 1,535 functions, and 63
  of them together with all they call. What stops the most others now is
  `format`, `memq` and `plist-get`; the last two would be small additions.

Not tried yet: Emacs 30.1, Linux and Windows.

## 12. Prior art

- **ACL2** is the closest relative: a Lisp with `defun` and `defthm`. Its
  Cgen tool tests conjectures and prints counterexamples during a proof
  attempt. Read it for ideas on testing and proving together:
  <https://ar5iv.arxiv.org/html/1105.4394>. What differs here is the host.
  The claims are about ordinary Emacs Lisp, run in stock Emacs and checked by
  Lean, and errors are modelled instead of completed with default values.
- **propcheck** is property testing for Emacs Lisp, with shrinking. Study it
  for M1; do not depend on it: <https://github.com/wilfred/propcheck>.
- **Lean partial fixpoints**:
  <https://lean-lang.org/doc/reference/latest/Recursive-Definitions/Partial-Fixpoint-Recursion>

## 13. Rules for agents

1. The sentence in section 4 is the specification. If code and sentence
   disagree, the code is wrong.
2. Never weaken a claim to make a proof pass. Report it instead.
3. Never edit `Tuned/Generated/`. Fix the Lisp or the exporter.
4. No `sorry`, `admit`, `axiom` or `native_decide`.
5. Say "proved" only for what Lean checked. Everything else is "tested".
6. A claim should say something a user would notice, such as "the selected
   line is visible", and not repeat the function body.
7. One theorem per commit, with its proof and regenerated files.
8. When a proof or a test finds a bug, add it to `FINDINGS.md`.
