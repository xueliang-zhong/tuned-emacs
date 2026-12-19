# lean-elc

Formal semantics and verification pipeline for Emacs Lisp bytecode (Emacs 31).
The design document is in `docs/lean-elc.md`.

## Layout

- `LeanElc/Semantics/`: values, bytecode objects, heap, state, step semantics,
  non-local exit helpers, and the fuel-bounded runner.
- `LeanElc/Prim/`: modeled primitives (lists, sequences, arithmetic, strings,
  hash-free symbol cells, errors, closures).
- `LeanElc/Loader.lean`: `.elcj` JSON loader, heap allocator and canonical
  re-serializer for round-trip validation.
- `LeanElc/WF/`: structural well-formedness checker plus its soundness proof
  and the single-step stack-safety theorem.
- `LeanElc/Lift/` and `LeanElc/Spec/`: lifted-result relation, abstractions
  (`IsList`, `IsAlist`, `IsStringAt`) and weakest-precondition helpers.
- `LeanElc/Equiv/`: translation-validation relation and bounded checker.
- `Proofs/Examples/`: worked lifting/specification proofs (my-len, integer sum
  loops, max2, and compiler-generated straight-line arithmetic functions
  lifted automatically via `SymExec`).
- `gen/Opcodes.lean`: opcode table generated from Emacs' `bytecomp.el` by
  `emacs/lean-elc-gen-opcodes.el`.
- `emacs/lean-elc-export.el`: canonical `.elcj` exporter and round-trip
  graph verifier.
- `emacs/lean-elc-oracle.el`: Emacs-side differential oracle reconstructing
  bytecode/input graphs from `.elcj`.
- `test/`: deterministic differential smoke tests (`test/run-smoke.sh`).

## Build and test

```sh
cd lean-elc
lake build
sh test/run-smoke.sh
```

`lean-elc-run` has the following forms:

```sh
.lake/build/bin/lean-elc-run PROGRAM.elcj CASES.json        # differential run
.lake/build/bin/lean-elc-run roundtrip PROGRAM.elcj OUT.elcj
.lake/build/bin/lean-elc-run wf PROGRAM.elcj                # structural check
.lake/build/bin/lean-elc-run tv                            # parameterized TV checks
```

Regenerate the opcode table from the installed Emacs source:

```sh
emacs --batch -l emacs/lean-elc-gen-opcodes.el
```

## Implemented milestones

- M0: exporter, JSON graph loader with sharing, canonical re-serializer and
  Emacs graph-isomorphism round-trip check; generated opcode table.
- M1: pure stack/control flow/list/integer/call semantics, primitive models,
  Lean and Emacs differential oracles, deterministic smoke corpus (72 cases).
- M2: dynamic binding, `catch`/`throw`, `condition-case`, `unwind-protect`,
  destructive list/vector operations, sequence/string operations and error
  paths (101 differential cases).
- M3: decidable WF checker, `checkWF_sound` proven in Lean, and
  `wf_no_stack_stuck` single-step stack safety theorem; fuel-mode lift proofs
  for `my-len`, integer `sum`, and `max2` examples.
- Fuel-mode symbolic straight-line lifter (`LeanElc/Lift/SymExec.lean`):
  symbolic execution over integer opcodes, integer constants, `stack-set`,
  integer comparisons and conditional branches with path merging and a
  generic simulation soundness theorem; 11 compiled functions in
  `Proofs/Examples/Auto.lean` get `lift_ok` proofs automatically, and the
  `auto` smoke corpus adds 57 differential cases (plus the `heap` corpus).
- M4 foundations: weakest-precondition rules for primitive conditionals
  (`wp_ite`), conditional lifting (`elc_wp` tactic), bind/result
  monotonicity lemmas, and a well-founded recursion rule (`wp_wf_fix`);
  `Proofs/Examples/Wp.lean` proves a lifted `abs` postcondition and a
  fuel-free well-founded list-sum implementation. Heap separation and frame
  foundations live in `LeanElc/Spec/HeapSep.lean` (`Footprint`, `Disjoint`,
  `Frame`, `frame_set!`, `frame_push`, `frame_alloc`, disjoint read and
  composition laws); `Proofs/Examples/Heap.lean` proves a two-cell heap-tier
  `setcar`/`car` example using them. `Proofs/Examples/HeapBytecode.lean`
  proves the compiled `heap-write-then-read` bytecode end-to-end: exact
  fuel-7 result, `run_bc_rel`, frame preservation for the modified cell, and
  unchanged car for a disjoint cell; the `heap` smoke corpus adds 7
  differential cases.
- TV/rewrite foundations: `LeanElc/Equiv/Rewrite.lean` proves the concrete
  peephole rule `dup; ret ⟶ ret` on the compiled two-argument `and`
  bytecode (`and_peephole_refines : Refines andOrigCode andOptCode A`) and a
  bounded-checker agreement theorem (`and_peephole_boundedCheck`).
  `LeanElc/Equiv/ConstFold.lean` proves arithmetic constant folding
  `(+ 2 3) ⟶ 5` on compiled bytecode (`constFold_peephole_refines :
  Refines constFoldOrigCode constFoldOptCode A`, plus
  `constFold_boundedCheck`). `LeanElc/Equiv/Pass.lean` packages these into
  the parameterized `RewriteRule` family (short-circuit `and`/`or` and
  constant folding over `plus/diff/mult/max/min` with arbitrary integer
  operands), with `RewriteRule.refines` covering every instance; the
  `lean-elc-run tv` subcommand and `test/check_rewrite.lean` exercise the
  resulting TV checks in the smoke suite. `LeanElc/Equiv/Context.lean`
  replaces the same-length algebraic rule `add1; negate ⟶ negate; sub1`
  at any safe instruction boundary of an arbitrary bytecode context
  (retargeting no PCs), proves the primitive refinement rule and wires a
  reusable bounded contextual check into `lean-elc-run tv` and a real
  compiled straight-line context fixture.
- M6 foundation: `LeanElc/Core.lean` defines a source-level `Core.Expr`
  language with arithmetic, de Bruijn variables, `letBind` and `ifZero`
  conditionals, big-step semantics `Core.Expr.eval env`, a bytecode compiler
  `compileProgram` (with u8 stack-ref and u16 jump bounds), and proves
  `compile_correct_run : ∃ fuel, run_bc fuel code env.reverse σ =
  .ret (.int (e.eval env)) (coreFinalState σ)` for every successfully
  compiled expression. It also adds a fuel-indexed `whileIter`/`whileEval`
  loop semantics and `compileWhileProgram`, compiling real backward `goto`
  loops with a forward `gotoIfNotNil` exit branch, and proves
  `compileWhile_correct_run` via the local simulation theorem
  `whileLoop_reaches`; `test/check_core.lean` exercises variables,
  let-binding, both conditional branches and compiled `while` loops (closed
  countdown and loop with captured environment), and is run in the smoke
  suite. A further Core layer `LispExpr` adds Lisp truthiness and symbol
  conditions (`nil`, `t`, and integer expressions), lowering truthiness
  branches to `gotoIfNil` over real `Val`s and proving
  `compileLisp_correct_run`; smoke tests check `nil` being false, `t` and
  nonzero integers being true, and Lisp's rule that even integer `0` is
  truthy.
- L7/L8 foundations: `LResult`, `run_bc_rel`, heap list/string/alist
  abstractions, weakest-precondition helpers, `Refines` relation and bounded
  differential checker.

Still future work: extending the symbolic lifter to loops, assignments and
the heap tier; automatic Lean source emission from `.elcj`; full
source-level `Core` view, separation logic for the heap tier, and integration
with tuned-elisp-compile / compiler v2.
