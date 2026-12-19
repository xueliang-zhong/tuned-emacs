#!/bin/sh
# End-to-end smoke test: export, round-trip verify, Emacs/Lean differential.
set -eu
cd "$(dirname "$0")/.."
mkdir -p build/test
lake build lean-elc-run >/dev/null
emacs --batch -l emacs/lean-elc-export.el -- test/corpus/m1.el -o build/test/m1.elcj
./.lake/build/bin/lean-elc-run roundtrip build/test/m1.elcj build/test/m1.rt.elcj
emacs --batch -l emacs/lean-elc-export.el -- --verify build/test/m1.elcj build/test/m1.rt.elcj
python3 test/gen_m1_cases.py build/test/m1.cases.json
emacs --batch -l emacs/lean-elc-oracle.el -- run build/test/m1.elcj build/test/m1.cases.json build/test/m1.emacs.out
./.lake/build/bin/lean-elc-run build/test/m1.elcj build/test/m1.cases.json > build/test/m1.lean.out
if diff -u build/test/m1.emacs.out build/test/m1.lean.out; then
  echo "smoke test passed"
else
  echo "smoke test FAILED" >&2
  exit 1
fi
