# lemacs

Emacs Lisp from the command line, written from scratch in Lean 4. It takes the options of
Emacs, starts with a quarter of the instructions Emacs needs, and with `-nw` it is an editor in
the terminal.

```sh
cd lemacs && lake build
.lake/build/bin/lemacs                          # read, evaluate and print
.lake/build/bin/lemacs script.el a b            # run a file; arguments in command-line-args-left
.lake/build/bin/lemacs -Q --batch -L lisp -l foo.el -f main --eval '(princ 1)'
.lake/build/bin/lemacs -nw file                 # edit in the terminal
```

## The editor

`lemacs -nw` has the keys of Emacs, the minibuffer with completion, incremental search,
`query-replace`, undo, keyboard macros, prefix arguments, several windows and faces. evil works with
its own source:

```sh
lemacs -nw -L ~/.emacs.d/elpa/evil-1.15.0 --eval "(progn (require 'evil) (evil-mode 1))" file
```

Text is colored by font lock, whose keywords and variables are those of Emacs. Emacs Lisp has its colors
built in; other languages use the modes of an installed Emacs. For Python, shell, C, JavaScript, CSS,
HTML, Org, diffs, makefiles, Perl, Ruby and configuration files the samples in `tests/faces/` get the
same faces as in Emacs. Only lines on the screen are colored. A line keeps its colors until the text or the
way the line begins (in a string, in a comment) changes. `font-lock-ensure` works in batch too.

Init files are read as in Emacs: `early-init.el`, packages and `init.el`, from `--init-directory` if it is
given, and none of them with `-Q`. The terminal configuration of this repository starts with evil, its theme,
its mode line, leader keys with which-key, ivy and swiper. The mouse sets point, drags a region and scrolls
after `xterm-mouse-mode`.

Magit's status buffer looks as in Emacs; commits have not been tried.

`C-z` gives the terminal back to the shell and `fg` returns to the editor. Files are saved by Emacs's own
`basic-save-buffer`, with backups and questions about changes from outside; without Emacs installed there is only
a plain way to save, without backups.

Latin-1, bytes that are no text, and ends of line of Windows are kept. Changed text goes to `#file#` after a pause, every few hundred keys and when the terminal goes away, and
`recover-this-file` brings it back.

Files that are being changed are locked with `.#file`, so Emacs and lemacs know of each other.

Not there yet: menus, a server for `emacsclient`. The commands are in
`lisp/edit.el`, which a program without `-nw` does not index; `Lemacs/Screen.lean` lays out the lines.

## Definitions borrowed from Emacs

lemacs runs without Emacs. Where Emacs is installed (or `EMACSLOADPATH` names its directories), its
libraries can be loaded, and what a bare Emacs has from its own Lisp files is there too: a function that
lemacs lacks stands for its definition in those files, and that one form is read when it is first used.
The functions of a file are compiled when they are first called, and a library that a file needs only for
compiling is loaded when one of its macros or variables turns up.
`tables/preloaded.txt` says which name is in which file; `tests/preloaded.el` writes it.

## Byte code

`load` takes `.elc` files first, as Emacs does. `Lemacs/ByteCode.lean` translates the byte code of a function into
instructions of the machine when the function is first called. Where paths meet, the stack must have the same
layout on each; the translator inserts instructions to make it so, and gives up on code for which it cannot.
A file with an object that cannot be read is loaded from its source.

## The implementation is the proof

A function returns its result in a type that says what the result is, so the body of the function
is the proof. A `Heap` is data together with its invariant; a `car` that is not `car` cannot be
written down. What the types and theorems state:

| Part | Statement | Where |
|---|---|---|
| Integers | `add`, `sub`, `mul`, `lt` return the exact result; unboxed values are exactly the fixnums of Emacs | `Val.lean` |
| Collector | allocation, writes, marking, sweeping keep the tri-colour invariant; a freed slot was out of reach (`freed_unreachable`) | `Heap.lean` |
| Machine | after every instruction, all that the program holds is safe from the collector | `Machine.lean` |
| Fast loop | equals the plain interpreter as a function (`loopP_eq`); Lean compiles it instead because of that | `Fast.lean` |
| Skipped calls | the plain interpreter arrives at the same machine (`advance`) | `Pure.lean`, `Skip.lean`, `Table.lean` |
| Byte code | each translated step fits the stack layout that was worked out for it (`sound_step`) | `ByteCode.lean` |
| Regexps | a match that is reported comes with its derivation | `Regex.lean` |
| Buffers | the text after an insertion, a deletion or a move of the gap | `Buffer.lean` |
| Syntax | every step over a token moves ahead and stays within the bound; away from the bound it does not depend on it (`step_bound`) | `Syntax.lean` |
| Reader | makes progress and stays in the text, which is why it terminates | `Read.lean` |
| Sorting | by `<` or `>` on integers: the result is in order and has the same elements | `PrimData.lean` |
| Hash tables | a value found belongs to a key equal to the one sought | `Hash.lean` |

There is no `sorry`; the theorems use only `propext`, `Classical.choice` and `Quot.sound`.

**Not proved:** that the compiler (`Compile.lean`) keeps the meaning of a form, that a regexp
search finds a match whenever there is one, that a collection ends, and the many primitives that
only guarantee safety. These rest on the tests. Trusted besides Lean's kernel: its compiler and
runtime, and `Driver.lean`, which
connects the machine to the outside and has the only two `partial` functions.

## Optimizations that a proof permits

* **Calls answered from a table.** A function on integers that calls itself more than once is
  read back from its instructions into an expression, with evidence, and evaluated with a table
  of proved facts. `(fib 300)` returns at once. An ordinary compiler cannot do this: it does not
  know that the call has no effect, returns, stays within the stack, and meets no redefinition.
  Here these are the hypotheses of `call_ok`, and they are checked or proved for each call.
* **No checks for a safe reference** (`getSafe`), and **no barrier for a write without
  references** (`barrier_int`).
* **Fused instructions and calls in one step**, each proved equal to the sequence it replaces.

## Speed

Instructions executed, in millions, which other programs on the computer do not change; Emacs 31.1
interprets the same scripts. Startup is included.

| | lemacs | Emacs |
|---|---|---|
| Startup (`python3`: 125) | 231 | 892 |
| Coloring 2,000 lines of Lisp | 5857 | 1992 |
| Opening and coloring a small Python file | 1903 | 1442 |
| The same for C | 3940 | 1474 |
| The same for Org | 13097 | 3927 |
| `(fib 27)`, answered from the table | 229 | 4083 |
| Build, reverse and sum lists of 100,000, 20 times | 8477 | 14428 |
| 100,000 insertions into a hash table | 2187 | 1903 |
| Sort 100,000 integers | 1489 | 2009 |
| 20,000 regexp matches in a buffer | 1515 | 1489 |

Byte-compiled code in Emacs calls functions about twice as fast as this machine. Memory is 13 to
45 MB where Emacs takes 52 to 74.

### As the child of `tuned-async-evaluate`

The child there is `emacs -Q --batch` and evaluates a form it reads, so that form is interpreted.
lemacs speaks the same protocol, and gave the same bytes for three requests: small forms (239
against 889), counting words (1855 against 2113), and searching all files of `lisp/`
(1592 against 1063: reading files is slower here). It is off by default; to use it, set

```elisp
(setq tuned-async-evaluate-fast-program "/path/to/lemacs/.lake/build/bin/lemacs")
```

Then a form runs here only when every function and special variable in it, quoted or called, is on
`tuned-async-evaluate--fast-names`; it may define functions with `defun` under new names. Files,
processes, text that is not ASCII, a profile or
a `:load-path` keep Emacs. `tests/tuned-async-evaluate-tests.el` uses each name on the list in both
programs and compares the values.
A request that defines `fib` and a tree walk took 239 against 1668.

One thing differs still: recursion deeper than `max-lisp-eval-depth`, where Emacs signals an error
and lemacs goes on. A form whose value is itself a function gives the same text as in Emacs, which
can be read back.

## The collector

It marks and sweeps in slices between two instructions. Work is proportional to what the program
allocated since the last slice, so no pause grows with the heap, with two exceptions: one object
is scanned at once, and the end of marking looks at the whole stack.

```elisp
(gc-status)                                 ; phase, live objects, cycles, settings
(gc-tune :slice 2048 :effort 3)             ; smaller slices, less work per allocation
(gc-step 10000)                             ; collect a little now
(garbage-collect)                           ; everything
```

## Timelines

`LEMACS_TRACE=out.json lemacs script.el` writes a trace for <https://ui.perfetto.dev>, in the
format of `lisp/tuned-perf-trace.el`; from Lisp, use `perf-trace-start` and `perf-trace-stop`.
Functions are seen by looking at the stack every `LEMACS_TRACE_PERIOD` instructions (20000), so
shorter calls can be missed; slices of the collector, files and processes are timed one by one.
Each event has the number of instructions executed, which other work on the computer does not
change. Without a trace nothing is recorded.

## Differences from Emacs

* There is one frame with a tree of windows. Without `-nw` it is 80 by 25, nothing is drawn, a line of
  text takes one row, and faces have no attributes. Functions for some of these exist and
  do nothing, so that libraries load. `make-thread` runs its function to the end at once.
* Processes are connected by pipes, never by a terminal. Lean ignores SIGPIPE, and a process inherits
  that; asynchronous processes and shells are therefore started through zsh or Perl, which undo it,
  where one of them is installed. Idle timers never run, as in Emacs without a keyboard.
* `process-environment` lists only what the program changed; `getenv` finds the rest.
* `set` does not make a variable local by itself, as `setq` does after `defvar-local`.
* Bignums with the same value are `eq`. Functions of the library print as `#<function ...>`;
  those of the program keep their source and print as in Emacs.
* The limit for recursion is the size of the stack, about a million calls, not
  `max-lisp-eval-depth`.
* Abbrevs do not expand. `\N{...}` knows code points, letters, ideographs and some punctuation, not every name.
* After an error in batch mode only the message is printed, without a backtrace.

## Tests

| | Compares with Emacs |
|---|---|
| `tests/diff.sh` | values of forms: data, `cl-lib`, buffers, local variables, text properties, recursion, keys, functions as data, classes, timers and processes, windows, char-tables, hooks, keymaps, undo, syntax (random texts under five tables) |
| `tests/bytecode.sh` | values of the same forms, compiled by Emacs |
| `tests/corpus.sh` | reading and printing every form of this repository |
| `tests/cli.sh` | output and exit status of command lines |
| `tests/keys.py` | the saved file, point, kill ring, windows and evil state after typing the same keys into `emacs -nw` and `lemacs -nw`: plain, with evil, and with a whole profile (`tuned`, `PROFILE=dir`) |
| `tests/save.py` | texts, backups and permissions after saving files in several situations |
| `tests/faces.sh` | the faces of files, part by part |
| `tests/ert.sh` | the ERT tests of this repository, one by one |
| `lemacs tests/stress.el`, `stress-props.el` | (alone) the collector during mutation, with tiny slices |
| `lemacs tests/owner.el` | (alone) no primitive copies the heap, which would be right but slow |
| `lemacs tests/recolor.el` | (alone) coloring after random edits is coloring from scratch |

Of the 799 ERT tests outside `tuned-pure-model-tests.el` that pass in Emacs, 758 pass here; all files
load. (`tuned-pure-model-tests.el`, 135 tests, takes too long to be run each time; 75 passed when it was
last run.)

## Working on the Lean code

A heap must have one owner when it changes, or Lean copies the whole table. Take what you need
from `h` before the change, never use an older heap in a later branch, and build errors only in
the branch that raises them. If something is slow, look for `lean_copy_expand_array` in a profile.
