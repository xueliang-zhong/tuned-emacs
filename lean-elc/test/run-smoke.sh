#!/bin/sh
# End-to-end smoke test: export, round-trip verify, Emacs/Lean differential.
set -eu
cd "$(dirname "$0")/.."
mkdir -p build/test
lake build lean-elc-run >/dev/null
for suite in m1 m2; do
  echo "== $suite =="
  emacs --batch -l emacs/lean-elc-export.el -- "test/corpus/$suite.el" -o "build/test/$suite.elcj"
  ./.lake/build/bin/lean-elc-run roundtrip "build/test/$suite.elcj" "build/test/$suite.rt.elcj"
  emacs --batch -l emacs/lean-elc-export.el -- --verify "build/test/$suite.elcj" "build/test/$suite.rt.elcj"
  python3 "test/gen_${suite}_cases.py" "build/test/$suite.cases.json"
  emacs --batch -l emacs/lean-elc-oracle.el -- run "build/test/$suite.elcj" "build/test/$suite.cases.json" "build/test/$suite.emacs.out"
  ./.lake/build/bin/lean-elc-run "build/test/$suite.elcj" "build/test/$suite.cases.json" > "build/test/$suite.lean.out"
  diff -u "build/test/$suite.emacs.out" "build/test/$suite.lean.out"
done
echo "smoke test passed"
