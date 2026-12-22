# `lean-cover`

Lists what the code in `../lisp/` takes for granted, and lets agents cover it
with Lean 4 proofs, a function at a time. The list is made by a program: the
same source gives the same list. The design is in `DESIGN.md`.

Nothing has to be covered. What is not says `open`, and work goes on from
what matters most.

You need Emacs 31.1 with native compilation, and `lake` for the proofs.

## Commands

| `lean-cover/cover.sh ...`     | What it does                                       |
|-------------------------------|----------------------------------------------------|
| `status [FILE\|FUNCTION]`     | How much is covered                                |
| `next [N] [--rule RULE] [--file FILE] [--any]` | What is most worth covering       |
| `show FUNCTION`               | Its assumptions, callers, loops and source         |
| `start FUNCTION`              | Writes its Lean and an empty proof                 |
| `try [--keep] FUNCTION...\|--timers` | What the automation covers by itself      |
| `sync`                        | Writes the Lean again after a change to `lisp/`    |
| `check`                       | Fails if something covered no longer is            |
| `record`                      | Writes what is covered now to `covered.txt`        |
| `export DIRECTORY`            | The whole ledger as Lisp data                      |
| `test`                        | Tests this tool, in about a minute                 |

After a change to `lisp/` the first command takes about 10 seconds longer.

## Covering a function

1. **Choose.** `cover.sh next`, or `cover.sh next --file tuned-foo.el`.
   `cover.sh try FUNCTION` says whether the automation is enough; with `--keep`
   it writes the proof. That it got stuck does not mean there is a bug.
2. **Read.** `cover.sh show FUNCTION`. For each entry, ask first whether it
   could be false. If it can, you have found a bug: show it in a real Emacs, add
   it to `FINDINGS.md`, and stop. Do not ask it of the callers just to be rid of it.
3. **Start.** `cover.sh start FUNCTION`.
4. **Prove.** Fill in `Cover/Proofs/FUNCTION.lean`:

   | Name             | What it says                                                 |
   |------------------|--------------------------------------------------------------|
   | `f.pre`          | What a caller has to ensure. As little as possible.          |
   | `f.post`         | What the function returns. As much as a caller can use.      |
   | `f.covered`      | It ends, signals nothing and returns that.                   |
   | `f.example`      | Some arguments satisfy `f.pre`.                              |
   | `f.total`        | All arguments do. Delete it when that is not true.           |
   | `f.intent_NAME`  | Optional: what the user is promised, in any form Lean has.   |

5. **Check.** `cover.sh check`, then `cover.sh record`.
6. **Commit** the proof, `Cover/Generated/`, `Cover.lean` and `covered.txt`
   together.

Proofs to learn from, in `Cover/Proofs/`:

| File                              | Shows                                        |
|-----------------------------------|----------------------------------------------|
| `tuned-git-core--label.lean`      | Nothing asked of callers, automatic          |
| `tuned-completion--window.lean`   | Arithmetic, and an `intent`                  |
| `tuned-markdown-math--find.lean`  | A loop, by induction on what is left         |

| `tuned-gblame--after-change+1.lean` | A timer whose buffer may be dead           |
| `tuned-spinner--slot-hide.lean`   | State, and a loop over a fixed list          |

A `/` in the name of a closure is a `+` in the name of its file.

`simp [elisp]` evaluates code that is not in a loop. For a block in a loop,
`rw [f.bb_1]` unfolds it once.

## Functions with state

`f.pre` and `f.post` also get the `World`: variables, buffers, and which one is
current. For a closure, or a function that is given to a timer or a hook,
`f.pre` gets no world: it runs later, when anything may have changed.

`cover_state` goes through the code step by step. Calls to functions that are
not modelled can do anything (`E.run`), except bring a dead buffer back. So a
buffer has to be checked again after such a call. To use the definition of
another function of `lisp/` instead, write `-- model: NAME` in the proof module
and run `cover.sh sync`.

`proved` means that the function itself does nothing wrong. What it calls has
entries of its own, and those stay open. It also means that the function ends *if
each unknown call comes back*: when one waits for a process, measure it as well.

The definition of a function with state is not unfolded in the proofs of its
callers. Prove a lemma about it like `«tuned-async--drain».step`, and use that.

## Rules

- Never edit `Cover/Generated/` or `Cover.lean`. Change the Lisp or the tool.
- No `sorry`, no `native_decide`, no axiom outside `Cover/Border/`.
- Do not weaken a contract to make a proof pass. Leave the entry open and say
  what is missing.
- `cover.sh record --lose` gives up something that was covered. Only the user
  decides that.

## What the words mean

| Status    | Meaning                                                         |
|-----------|-----------------------------------------------------------------|
| `checked` | Settled without a proof: the function exists and takes that many arguments |
| `proved`  | Holds for all arguments                                         |
| `given`   | Holds when the caller ensures `f.pre`                           |
| `open`    | Everything else                                                 |

`given` is not the end: each caller still has to ensure `f.pre`. When a caller
is covered itself, Lean checks that, because the caller's Lean calls this one.

`cover.sh show` prints the rule behind every entry. The rules are in
`emacs/cover-rules.el`, the one file to review with care.

## When the Lisp changes

`cover.sh check` says that generated files are out of date. Run `cover.sh sync`
and build again. If the proof still passes, the change kept the promise. If it
fails, either the change is wrong or the promise has to change: decide which.

## What it cannot do yet

- **Changed lists.** Functions that change a list cannot be written as Lean, nor
  those with a `&rest` argument. `show` says what is in the way.
- **The shape of variables.** That a variable is always a list, say, cannot be
  stated yet. The text, windows and processes are not modelled.
- **Code outside functions**, and in `interactive` forms, is not read. Each such
  piece is an entry of the rule `unread`.
- **A new version of Emacs** has another compiler. The tool stops on any but
  31.1.
