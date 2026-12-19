#!/bin/sh
# End-to-end checks: Lean proofs, export, round-trip verification, WF check,
# and Emacs/Lean differential execution.
set -eu
cd "$(dirname "$0")/.."
mkdir -p build/test
lake build >/dev/null
lake build lean-elc-run >/dev/null
lake env lean test/check_rewrite.lean
./.lake/build/bin/lean-elc-run tv
echo "rewrite/const-fold TV checks passed"
lake env lean test/check_core.lean
echo "Core compile/semantics check passed"
for suite in m1 m2 auto heap; do
  echo "== $suite =="
  emacs --batch -l emacs/lean-elc-export.el -- "test/corpus/$suite.el" -o "build/test/$suite.elcj"
  ./.lake/build/bin/lean-elc-run roundtrip "build/test/$suite.elcj" "build/test/$suite.rt.elcj"
  emacs --batch -l emacs/lean-elc-export.el -- --verify "build/test/$suite.elcj" "build/test/$suite.rt.elcj"
  ./.lake/build/bin/lean-elc-run wf "build/test/$suite.elcj" >/dev/null
  python3 "test/gen_${suite}_cases.py" "build/test/$suite.cases.json"
  emacs --batch -l emacs/lean-elc-oracle.el -- run "build/test/$suite.elcj" "build/test/$suite.cases.json" "build/test/$suite.emacs.out"
  ./.lake/build/bin/lean-elc-run "build/test/$suite.elcj" "build/test/$suite.cases.json" > "build/test/$suite.lean.out"
  diff -u "build/test/$suite.emacs.out" "build/test/$suite.lean.out"
done
echo "smoke test passed"
