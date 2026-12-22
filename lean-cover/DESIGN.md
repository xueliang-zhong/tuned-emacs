# `lean-cover`: find every implicit assumption, cover it with a proof

Design document for the agents who will build it.
Status: M1 is built, M4 for variables and buffers, and part of M2: the ledger, the generator and
the workflow (`README.md`). Section 14 says what that showed.
Written 2026-12-22 against `tuned-emacs` commit `d928353` and GNU Emacs 31.1.

## 1. The idea

Code relies on things that nobody wrote down: this value is a list, this
buffer is still alive, this loop ends, this variable is set by now. Most bugs
are one of these being false.

`lean-cover` lists them **mechanically** and then has each one proved:

```
Emacs Lisp source
   v
Compiler front end: LIMPLE, before any optimisation
   v
Extraction: fixed rules, one per kind of instruction
   |                                   |
   v                                   v
Lean definitions                    Ledger: every implicit assumption,
(generated, never edited)           each with an id, a place and a status
   |                                   |
   +-----------------+-----------------+
                     v
AI agents: write contracts, invariants and Lean 4 proofs
                     v
Checker: every entry is proved, rests on a named axiom, is refuted or is open
```

The work is split by who is good at what:

| Step                  | Who      | Why                                      |
|-----------------------|----------|------------------------------------------|
| Find the assumptions  | Program  | Same input, same list; nothing forgotten |
| Prove them            | AI agent | Needs invention                          |
| Decide if it is right | Lean     | Needs no trust in the agent              |

An agent never decides *what* has to be proved. It cannot forget an
assumption, and it cannot drop a hard one quietly.

### An example

`tuned-markdown-math--find` contains this call:

```elisp
(aref s i)
```

It assumes that `s` is an array, that `i` is an integer, that `0 <= i`, and
that `i` is below the length of `s`. The surrounding `while` assumes that it
ends. The source mentions none of this. Each becomes a ledger entry, and one
theorem closes them all: *for every string and every start, the function
returns.*

## 2. Principles

1. **Extraction is deterministic.** No model, no sampling, no heuristics. The
   same source and the same Emacs give the same bytes.
2. **Extraction is total.** An instruction without a rule stops the build. It
   is never skipped, and code that is not read is listed as `unread`.
3. **Lisp is the input, not the frame.** Claims, contracts, invariants and
   abstractions are plain Lean, with any type that suits them. Nothing has to
   be expressible in Emacs Lisp, and the source carries no annotations.
4. **The border is an axiom.** Where the code enters C, a process or the
   window system, we state what we assume about it and go on. The border never
   stops the work.
5. **Every axiom is visible.** A result says which axioms it rests on.
6. **A compiler prediction is a candidate, not a fact.** Section 5.3 shows a
   false one.
7. **Refuted is a good result.** It is a bug found, with an input that shows it.

## 3. What is extracted

### 3.1 The instructions

The unoptimised LIMPLE of all 1,531 `defun`s in `lisp/` uses only 15 kinds of
instruction. Macros are expanded, and `while`, `dolist`, `cond`, `pcase` and
`setq` are gone: what is left is moves, calls and jumps.

| Instruction                                               | Sites  | Entries it creates       |
|-----------------------------------------------------------|--------|--------------------------|
| `set`, `setimm`                                           | 52,957 | none, unless it calls    |
| `call`, and `callref` inside `set`                        | (part) | by callee, section 3.2   |
| `jump`, `cond-jump`, `cond-jump-narg-leq`                 | 10,949 | termination, if backward |
| `return`                                                  | 4,291  | the result contract      |
| `push-handler`, `pop-handler`, `fetch-handler`            | 401    | `handled`                |
| `set-par-to-local`, the two `set-*args-to-local`, `inc-args` | 3,785 | arity                 |
| `comment`                                                 | 8,161  | none                     |

This small, closed list is what makes "all" a meaningful word here.

### 3.2 The rules

Each rule has an id. Entries refer to it.

| Rule        | Raised by                          | The assumption                                      |
|-------------|------------------------------------|-----------------------------------------------------|
| `domain`    | a primitive                        | its arguments have the types it accepts             |
| `range`     | `aref`, `substring`, `goto-char`   | the position exists                                 |
| `arith`     | `/`, `%`, `mod`                    | the divisor is not zero                             |
| `alive`     | `set-buffer`, window and process functions | the object has not been deleted             |
| `callee`    | a call by name                     | it is defined and takes this many arguments         |
| `requires`  | a call to a function with a contract | the contract of the callee holds here             |
| `computed`  | a call through a variable          | the value is a function; what it may do             |
| `bound`     | a variable read                    | the variable is bound and its value has the expected shape |
| `keeps`     | a variable write                   | the invariant of that variable still holds          |
| `owned`     | `setcar`, `nreverse`, `aset`, ...  | nobody else holds this structure                    |
| `identity`  | `eq`                               | identity and equality agree for these values        |
| `ends`      | a loop, a call that can come back  | it happens finitely often                           |
| `quit`      | `comp-maybe-gc-or-quit`            | the state is consistent if `C-g` arrives now        |
| `yields`    | `sit-for`, `accept-process-output`, ... | what we knew before still holds after          |
| `handled`   | `push-handler`                     | only the errors that are meant are caught           |
| `raises`    | `error`, `user-error`, `throw`     | this signal is meant to reach the caller            |
| `match`     | `match-string`, ...                | the last search succeeded, and none came since      |
| `current`   | `point`, `insert`, ...             | the current buffer is the one that is meant         |
| `writable`  | `insert`, `delete-region`, ...     | the buffer may be changed                           |
| `captured`  | `make-closure`                     | what it captured is still valid when it runs        |
| `outside`   | a function that no table knows     | everything: it may signal, change or run anything   |
| `predicted` | the inferred type of the result    | the compiler's inference is true                    |
| `unread`    | top-level and `interactive` code   | this code is not analysed                           |

The byte compiler guarantees that bindings and handlers are undone on every way
out, so there is no rule for that. An `assume` of the compiler only repeats a
test or a `domain`, so it has none either.

`quit` needs no analysis: the compiler already places `comp-maybe-gc-or-quit`
on every loop's way back. `ends` comes from the graph of blocks and of calls.

`yields` and `captured` matter most in this repository. Timers, sentinels and
lazy panels run later, in a world that has moved on. Nothing in the source
shows that, and tests rarely reach it.

### 3.3 How many

Over the 51 compiled files of `lisp/`, whole and with their macros: 2,395
functions, closures included, and 31,651 entries.

| Rule        | Entries | Rule       | Entries | Rule        | Entries |
|-------------|---------|------------|---------|-------------|---------|
| `domain`    | 9,288   | `alive`    | 538     | `raises`    | 317     |
| `callee`    | 7,801   | `identity` | 472     | `captured`  | 317     |
| `requires`  | 2,642   | `owned`    | 423     | `current`   | 228     |
| `bound`     | 2,479   | `unread`   | 400     | `handled`   | 179     |
| `outside`   | 2,020   | `ends`     | 398     | `writable`  | 152     |
| `keeps`     | 1,276   | `quit`     | 391     | `match`     | 49      |
| `computed`  | 898     |            |         | `yields`    | 28      |
| `predicted` | 699     | `range`    | 643     | `arith`     | 13      |

7,725 of the `callee` entries are settled without a proof, by looking up the
function. Nobody has to cover the rest. `cover.sh next` orders the work by how
much an assumption of its kind matters when it is false.

### 3.4 What "all" means

**Promise:** every way in which an instruction can fail, not end, or depend on
state outside the function, as far as the rules describe it, has an entry.

**Not promised:** intent. No rule can know that *the selected candidate must be
visible*. For this the ledger has a section `intent`, empty at first. An agent
proposes entries, in Lean, and the user accepts them. They are proved like the
others and reported separately.

Out of scope: running out of memory, passing `max-lisp-eval-depth`, and a
function advised or redefined at run time unless the advice is in `lisp/`.

If a bug shows a missing rule, the rule is added and the ledger regenerated.
The gap then closes for all functions at once.

## 4. From IR to Lean

### 4.1 Which IR

LIMPLE right after the pass `comp--limplify`, before type propagation, so that
no inference can leak into a definition. `comp-dry-run` keeps the compiler
from writing native code. Inferences come from the last pass and only ever
become `predicted` entries.

The program that writes the definitions uses the compiler's own data
structures, not its printed log.

These are internals of Emacs. The generator therefore runs on one fixed
version, 31.1, and its output is committed. Users of `lisp/` need neither
native compilation nor Lean.

### 4.2 One definition per block

A basic block becomes a function of the slots that are live when it starts. A
jump becomes a call:

```lean
mutual
def find.bb_1 (m0 m1 m3 m4 m5 : Val) : Res Val :=
  if m5 = Val.nil then find.bb_2 m0 m1 m3 m4 m5 else find.bb_3 m5
partial_fixpoint
def find.bb_2 (m0 m1 m3 m4 m5 : Val) : Res Val := do
  let m6 ← Prim.lt m3 m4
  if m6 = Val.nil then find.bb_3 m5 else find.bb_4 m0 m1 m3 m4 m5
partial_fixpoint
...
end
```

- `partial_fixpoint` lets Lean accept a loop before anyone proved that it ends.
- Only blocks on a cycle need to be mutual. A block with one predecessor may be
  inlined, to give smaller proofs.
- Code under a handler is a computation of its own. It returns the number of the
  block where it left the handler, with the values that block needs.
- A handler sees local variables as they are when the error comes. Here it gets
  them as they were at the start, so a function that changes one in between, if
  the handler uses it, is refused. There are three in `lisp/`.
- A block that several others jump to stays a definition. It is proved once
  and used at each jump.
- Constant callees sit in slots, so `funcall` is resolved by following
  constants inside the block. What stays unresolved is a `computed` entry.

### 4.3 Values

`Val` must contain **every** Lisp value, or "for all inputs" is false. The
types we do not look into are opaque:

```lean
inductive Val where
  | int (i : Int) | sym (name : String) | str (s : String)
  | cons (car cdr : Val)
  | ref (address : Nat)              -- mutable: conses that are changed, vectors
  | object (kind : Kind) (id : Nat)  -- float, marker, buffer, window, process, ...
```

A proof about "any value" then covers a float too, and learns that `aref`
rejects it. Strings need a case for characters outside Unicode.

### 4.4 State

A function without state has the type `Res Val`. The others have `Act Val`: they
take and return a `World`, and a change made before a signal stays. The
generator tries the first and falls back to the second, so pure functions stay
easy.

`World` has the variables, with their buffer-local values, and the buffers:
which exist, which are alive, which one is current, and what a `let` or
`save-current-buffer` has to put back. The text, the windows and all else are
one opaque part. Lists do not change: `setcar` and its like are refused, and the
rule `owned` lists every place that changes one.

A function that somebody else calls later, a closure or one that was given away,
gets a stricter statement: its `pre` **cannot mention the state**. Whatever was
true when the timer was set may not be when it runs. This is a matter of the
type, so no agent can forget it.

A function with state treats the other functions with state as unknown (section
6), unless its proof module asks for a definition with `-- model: NAME`.

Agents need not reason about `World` directly. They may define their own
abstraction, such as "a queue with one running job", prove once that the code
follows it, and prove the rest there.

## 5. Discharging an entry

### 5.1 One theorem per function

For every function an agent provides a contract and one theorem:

```lean
def f.pre  (a b : Val) : Prop                 -- what callers must ensure
def f.post (a b : Val) (result : Val) : Prop  -- what they get

theorem f.covered : f.Covered f.pre f.post
```

`f.Covered` is generated. It says that for all arguments that satisfy `pre`, `f`
ends and returns something `post` allows. (`requires` and `ensures` would be
better names, but they are keywords of Lean.) With M4 both get the state as
well, and a third part, `raises`, says which signals are intended. It does not hold for an endless loop or for
an unplanned `wrong-type-argument`. So `f.covered` closes all entries of the
rules `domain`, `range`, `arith`, `requires` and `ends` in `f` at once. The other
rules generate a statement of their own.

Two more theorems keep a contract honest: `f.example` shows that some arguments
satisfy `pre`, and `f.total`, where it is true, that all do.

`user-error` belongs in `raises`: it is meant for the user. `wrong-type-argument`
may not be put there without the user's consent.

### 5.2 Assumptions move to the callers

If `f` cannot show that `s` is a string, that goes into `f.pre`. It
does not disappear: every caller now has a `requires` entry. Assumptions move
up the call graph until they reach a **root**:

| Root                                  | What may be assumed                    |
|---------------------------------------|----------------------------------------|
| Interactive command                   | what its `interactive` form guarantees |
| Hook, timer, sentinel, filter, advice | what Emacs passes, and nothing about the time |
| Function given away as a value        | what the receiver's contract says      |
| Function without a caller in `lisp/`  | nothing, until the user says otherwise |

At a root there is nobody left to blame. The `pre` of a root is generated,
not written by the agent. Whatever is not provable there is a bug or a missing
check in the Lisp.

This also stops the easy way out. An agent that writes `pre := False` has
a one-line proof of `f` and an impossible task at every caller.

### 5.3 Predictions

Emacs 31.1 declares that `mod` never returns a negative number, so the
compiler infers "0 or more, or a float" for `tuned-completion--wrap-index`.
But `(mod 1 -5)` is `-4`. As a `predicted` entry it is refuted in under a
millisecond of random testing. With `0 < count` added it is true, and that
condition is itself useful: it is what every caller must ensure.

### 5.4 Test before proving

Not built yet; until then agents look for a counterexample themselves.

Before an agent sees an entry, a cheap filter tries small random inputs in the
real Emacs, in a process of its own. A counterexample settles the entry
without any proof. Functions with side effects beyond buffers are not run.

Then automation tries: `simp` with the lemma library, `omega`, `grind`. Only
what is left goes to an agent.

## 6. The border

674 functions outside `lisp/` are called there. The 100 most used make up 73%
of the calls, the 200 most used 85%. For each, take the first that works:

1. **Define it.** `car`, `aref`, `mod`: plain Lean. No axiom.
2. **Extract it.** `string-trim`, `seq-filter`: they are Lisp too, so run them
   through the same pipeline.
3. **Unknown.** `kill-buffer`, `process-send-string`, a function of a package:
   the call may return anything, signal anything and change any state, within
   the limits below. An unknown function never blocks the build. It only makes
   less provable.
4. **Axiom.** Where a proof needs a law about an unknown function. None has been
   needed so far.

**How the unknown is modelled.** Every definition with state takes a parameter
`E : Emacs`, a function that says what each unknown call does, and a theorem is
for **all** `E`. This is stronger than an axiom and cannot contradict itself.
The limits are built into the definition of a call (`Emacs.run`):

- a buffer that was killed stays dead, and a new buffer is a new object;
- the current buffer is alive;
- a variable with a default value keeps one;
- the caller's `let` bindings are still there;
- the call comes back.

These five are what we believe about code that we cannot see. The last one is the
weakest: it failed once, for `accept-process-output` on a dead process (see
`FINDINGS.md`), and that call has an entry `ends` of its own since. So a proof that
a function ends does not replace measuring one that waits. A signal from such
a call is not the function's fault, so a theorem allows it, and the entry of
that call stays `open`. A function that, by the rules, changes no variable and
no buffer is asked with `Emacs.ask`, which leaves them alone.

**Errors.** A signal is a value that `State.handle` can catch. An error of Emacs
itself, or one that `lisp/` raises, is matched against the conditions by name.
Whether a handler takes a signal of an unknown call is unknown too: it may be
`C-g` or a `throw`, which `error` does not catch. So a proof has to be right in
both cases. What the model does not know at all, `outside`, is never caught;
else `ignore-errors` would hide a hole in the model.

### 6.1 Axioms that cannot contradict each other

An axiom that is wrong can prove everything. The compiler's belief about `mod`,
taken as an axiom, gives this in Lean:

```lean
axiom mod_nonneg : ∀ a b, 0 ≤ lmod a b
theorem anything : (1 : Nat) = 2 := absurd (mod_nonneg 1 (-5)) (by decide)
```

So the laws of one area form a structure, with a toy model and **one** axiom:

```lean
structure BufferBorder where
  World : Type
  live : World → Nat → Bool
  kill : World → Nat → World
  live_kill : ∀ w b, live (kill w b) b = false
  live_kill_other : ∀ w b c, c ≠ b → live (kill w b) c = live w c

def BufferBorder.toy : BufferBorder := ...   -- the laws are consistent

axiom emacsBuffers : BufferBorder
```

If the laws contradict each other, `toy` cannot be written and the build
fails. The toy is not Emacs; it only shows that the laws can hold together.

### 6.2 Rules for axioms

1. They are allowed only in `Cover/Border/`. The checker rejects them elsewhere.
2. Each structure has a toy model that uses no border axiom.
3. Each law has a test against the real Emacs, or a written reason why it
   cannot have one. A law can be consistent and still false of Emacs.
4. A law says as little as the proofs need.
5. `#print axioms` lists the areas behind each theorem, and the report shows
   them: `proved` and `proved, given emacsBuffers` are different lines.
6. A new law or a stronger one is listed in the report for the user to review.
7. Never an axiom about a function in `lisp/`. That is what we are proving.

## 7. The ledger

The ledger is made again whenever `lisp/` changes, in about 10 seconds, and is
not committed: it would change with every edit. What is committed is what
somebody covers: the generated Lean of those functions, their proofs, and
`covered.txt`, the list of what may not get lost.

`cover.sh show` prints it for people and agents. `cover.sh export` writes it as
Lisp data, which is read and never evaluated:

```elisp
(function tuned-markdown-math--find
 :parameters (close s from)
 :callers (...)
 :root nil
 :facts ((loop bb_1 :blocks (bb_1 bb_2 ...) :changes (v3 v5)))
 :entries
 (("domain-a47752" domain bb_6 (aref s v3))
  ("range-d1d8b3" range bb_6 (aref s v3))
  ("ends-83e495" ends bb_1 (loop bb_1))
  ...))
```

- **Expressions** come from the def-use chains. `v3` is what slot 3 holds where
  the paths before the block meet.
- **Facts** say what changes in a loop. They suggest invariants.
- **Ids** are derived from the function, the rule and the instruction's
  content, not from a running number. An edit elsewhere does not rename them.
- **The status is not in the file.** The checker computes it from Lean, so
  nobody can write `proved` by hand.

| Status           | Meaning                                                 |
|------------------|---------------------------------------------------------|
| `checked`        | Settled without a proof, for the rule `callee`          |
| `proved`         | By Lean, for all arguments                              |
| `given`          | By Lean, for the arguments that satisfy `pre`           |
| `proved given B` | Later, M4: resting on the border `B`                    |
| `refuted`        | Later, M3: an input shows it is false, in Emacs         |
| `open`           | Everything else                                         |

## 8. The agent's job

An agent gets one function, or a group that calls each other: its ledger
entry, its source, its generated Lean, and the contracts of its callees.

1. Read the entries. Look for one that is false before trying to prove any.
2. Choose the abstraction. Any Lean type is fine.
3. Write the contract, the loop invariants and the proof.
4. If something about the border is missing, propose a law with its test.
5. If an entry is false, give the input. Do not add to `pre` to hide it.

Rules:

- Never edit `Generated/` or `ledger/`. Fix the Lisp or the generator.
- No `sorry`, `admit` or `native_decide`, and no axiom outside the border.
- Do not weaken a contract that callers already use to finish a proof.
- `open`, with a note on what is missing, is an honest result.

Order of work: callees before callers, so that contracts exist when needed.
Functions of the same level can be done in parallel.

## 9. What is checked, and what is trusted

CI, in this order:

1. **Fresh.** Generate again; any difference fails.
2. **Complete.** Every instruction has a rule. Every entry has a statement.
3. **Built.** `lake build`.
4. **Honest.** `#print axioms` for each theorem: only the standard axioms and
   the registered borders. Axioms only under `Border/`.
5. **Faithful.** Run the generated Lean and the real function on the same
   inputs: same value or same signal. The border laws run against Emacs.
6. **Sensitive.** Break the Lisp on purpose; the check must turn red.
7. **No step back.** An entry that was proved may not become open unnoticed.

| Trusted                           | Why, or how it is tested                   |
|-----------------------------------|--------------------------------------------|
| Lean's kernel and standard axioms | the usual base                             |
| The front end of the compiler     | the code that runs went through it as well |
| The generator, IR to Lean         | step 5, and it is small: 15 instructions   |
| The definitions of primitives     | tested against Emacs, signals included     |
| The border                        | toy models and tests, section 6            |
| The rules of section 3.2          | reviewed by people; bugs show the gaps     |

## 10. Files

```
lean-cover/
  README.md                 the guide for agents
  cover.sh                  the commands
  emacs/cover-rules.el      the rules
  emacs/cover-worker.el     LIMPLE of one file as data; knows comp.el
  emacs/cover-ir.el         runs the workers; graph, loops, live slots
  emacs/cover-ledger.el     applies the rules
  emacs/cover-lean.el       IR to Lean
  emacs/cover.el            status, next, show, start, check, ...
  covered.txt               what may not get lost
  Cover/Semantics/          Val, Res, Runs, primitives, lemmas
  Cover/Border/             later: laws, toy models, axioms
  Cover/Generated/          generated, for functions with a proof
  Cover/Proofs/             contracts and proofs, by agents
  Cover/Report.lean         what a proof really shows
  test/                     of the tool, and of the model against Emacs
```

It is a Lake project of its own. `lean/verify-axioms.sh` rejects any `axiom`
under `lean/`, which is right for the models there and wrong here.

`Cover/Semantics/` starts as a copy of `lean/Tuned/Elisp/` (`Val`, `Prim`,
`Lemmas`), which is tested against Emacs already, and grows from there.

## 11. Replacing `deftheorem`

`lean-cover` is meant to replace it:

| `deftheorem` today                       | Here                                    |
|------------------------------------------|-----------------------------------------|
| A person picks a claim                   | Rules find the assumptions; claims of intent on top |
| The claim is Lisp, over six sorts        | The claim is Lean, over anything        |
| The exporter takes 120 of 1,535 bodies   | The IR of all 1,531 analysed is readable |
| An unknown function stops the export     | It is `unknown`, or gets a law          |
| Pure functions                           | State, buffers and timers as well       |
| Forms in `lisp/`                         | The source stays clean                  |

It can go when all of these hold:

1. The nine existing theorems are proved here as `intent`, at least as strong.
2. At least three functions that `deftheorem` cannot express are covered.
3. The mutation check catches what it catches today.

Then remove `lisp/tuned-theorem.el`, the nine forms and the
`eval-when-compile` lines in `lisp/`, `lean/theorem-export.el`,
`lean/Tuned/Generated/`, `lean/Tuned/Theorems/`, `lean/Tuned/Elisp/`, their
tests and CI steps. The user decides when. Until then both exist side by side.

## 12. Plan

Each milestone ends in a check and is useful alone.

**M1. The ledger and the workflow.** *Built.* All of `lisp/`, compiled as whole
files with the project's macros loaded, and the commands of `README.md`. It
does not aim to cover `lisp/`: agents do that over time.
*Done when* two runs give identical files, removing any one rule stops the
build, and five functions checked by hand miss nothing.

**M2. Pure functions, end to end.** *The generator is built; three functions
are covered, none of the other `deftheorem` claims yet.* Generated Lean and `covered` theorems for
`tuned-completion--window` and `tuned-markdown-math--find`, then the other seven
functions that have a `deftheorem`. This also needs closures and `seq-filter`.
*Done when* the nine theorems are proved here and a changed `defun` turns the
build red.

**M3. Contracts across calls.** `requires` entries, roots, and the report.
*Done when* one interactive command is covered from the root down.

**M4. State and the border.** *Built for variables and buffers.*
*Done when* one timer callback of `lisp/` is proved to survive its buffer being
killed, or is refuted: 18 of the 32 are proved. Errors, handlers and `throw` are
in the model as well. Still to do: windows and processes, and what is always
true of a variable, such as "a list or nil", which now stops the most callbacks.

**M5. Scale.** Agents in parallel, callees first.
*Then stop and judge* by the numbers of section 13.

**M6. Remove `deftheorem`**, if section 11 is met and the user agrees.

## 13. How we know it works

| Number                                    | Why it matters                     |
|-------------------------------------------|------------------------------------|
| Entries closed without an agent           | decides how far agents can get     |
| Entries refuted, and real bugs among them | the direct value                   |
| Agent effort for each remaining function  | the cost                           |
| Laws in the border, and those untested    | the size of what we believe        |

After M2, look at the first one before building more. If automation closes
only a small part, improve lemmas and block inlining first.

### Risks

| Risk                                   | Answer                                            |
|----------------------------------------|---------------------------------------------------|
| Too many trivial entries               | automation first; report by function, not by entry |
| Proofs on blocks are hard to read      | facts name the source variables; inline blocks    |
| Contracts of roots are too weak to prove anything | that is the finding: a check is missing in the Lisp |
| `World` makes every proof heavy        | the smallest type that fits; agents' abstractions |
| IR changes with a new Emacs            | fixed version; regenerate, and see which proofs break |
| Border laws are wrong                  | consistency by toy model, truth by test           |

### Open questions

- How to turn a slot back into the name of its variable. LIMPLE keeps only
  slot numbers; the parameters are known, local variables may have to be
  matched against the source.
- Which invariants a global variable has, and who states them. Two timer
  callbacks wait for this. A first version
  can take the `:type` of a `defcustom` and the writes seen in `lisp/`.
- Whether `quit` deserves an entry at every loop or only where state was
  changed before it. Start with the second reading only if M1 shows noise.

## 14. What was tried

On macOS, GNU Emacs 31.1 and Lean 4.36.0. Not tried: Linux, Windows, CI.

### Before building

- **Unoptimised LIMPLE is reachable** without writing native code.
- **A loop is provable on blocks.** `find` took 55 lines and the lemma
  `find_piece` from `lean/`; the same part of the `deftheorem` proof has 78.
  The existing proof was the guide, so blocks are not worse; whether they are
  cheaper is not known.
- **Predictions say little.** They cover none of the nine `deftheorem` claims in
  full. The rules are the main source of entries, not the compiler's inferences.
- **As an axiom, the false prediction about `mod` proves `1 = 2`.** One axiom for
  a structure with a toy model works as in section 6.1.

### Building M1

Five things would have made the ledger or the proofs wrong without a sign. Each
now has a test or stops the tool:

| Found                                                  | By                       |
|--------------------------------------------------------|--------------------------|
| A captured variable looks like a number in LIMPLE      | reading the IR of a closure |
| Closures with equal byte code but other constants were mixed up, in 26 places | checking five functions by hand |
| Emacs declares `buffer-size` free of errors, and `(buffer-size t)` signals | calling with every type |
| What Emacs declares about functions depends on whether `byte-opt` is loaded | comparing counts |
| Floats, markers and vectors were not in `Val`, so "all values" was not true | section 4.3      |

- **Coverage.** Three functions, as a trial of the workflow: one automatic, one
  with arithmetic and an intent, one loop. No bug in `lisp/` was found.
- **The check was attacked** with a `sorry`, an axiom, an empty contract, a
  theorem of the right name on another statement, a deleted proof and a changed
  function in `lisp/`. It refused each.

### Building M4

- **Reach.** 1,795 of the 2,395 functions can be written as Lean, 274 of them
  without state. Before, it was 56. Errors that are handled or raised, and
  functions that change a list, stop most of the others.
- **Timers.** 32 functions are given to a timer. 11 cannot be written yet, for the
  reasons above. Of the 21 others, 15 are covered by the automation alone and one
  by hand, because of a loop. No bug was found.
- **The five that are stuck** are not bugs, as far as reading them shows. Three
  rely on the shape of a variable, or of what a function returned. One relies on
  a package being loaded, and one has a loop over such a result.
- **Emacs corrected the model once.** While a `let` holds the default value of a
  variable that becomes local when set, `setq` does not make it local. The model
  did. The test compares 297 runs, dead buffers and `let` across buffers included.
- **The automation refuses what it should**: a callback that does not check its
  buffer, one that checks and then runs other code first, and the same through a
  variable.

### Adding errors

- **Reach.** 2,066 of 2,395 functions, 271 more than before.
- **Timers.** 31 of the 32 callbacks can be written, and 19 are covered, with the
  reaper after its fix.
- **One finding**, in `FINDINGS.md`, now fixed: a child of a finished task could
  block Emacs. The entry of the rule `ends` was the only one in the reaper that
  the automation could not close. The first fix was proved and did not work,
  because one of the five beliefs of section 6 was wrong there.
- **The test was tested.** With the model broken in three places, the comparison
  with Emacs missed one: no function in it went past the end of a string under a
  handler. Now one does. It has 26 functions and 702 runs.
