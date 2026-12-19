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
- `Proofs/Examples/`: worked lifting/specification proofs (including my-len
  and integer sum loops).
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
```

Regenerate the opcode table from the installed Emacs source:

```sh
emacs --batch -l emacs/lean-elc-gen-opcodes.el
```
