#!/bin/sh
# Emacs compiles the forms of the suites in diff/, and Emacs and lemacs run the byte code.
cd "$(dirname "$0")/bytecode" || exit 2
bin=${BIN:-../../.lake/build/bin/lemacs}
emacs=${EMACS:-emacs}
out=$(mktemp -d); bad=0
export LC_ALL=en_US.UTF-8
for f in ${*:-data cl buffer recursion keys width locals props closures classes windows tables hooks keymaps undo syntax bytes}; do
  "$emacs" -Q --batch -l compile.el "../diff/$f.el" >"$out/$f.bc" 2>"$out/err0"
  "$emacs" -Q --batch -l run.el "$out/$f.bc" >"$out/$f.emacs" 2>"$out/err1"
  "$bin" -Q --batch -l run.el "$out/$f.bc" >"$out/$f.lemacs" 2>"$out/err2"
  # The names of two errors differ: the limit for recursion, and a primitive that is called with too few arguments.
  sed -i.b -e '/^7: error$/d;/^7: excessive-lisp-nesting$/d;/^20: ((wrong-number/d' "$out/$f.emacs" "$out/$f.lemacs"
  total=$(grep -a -c '^[0-9]*: ' "$out/$f.emacs")
  if diff -a "$out/$f.emacs" "$out/$f.lemacs" >"$out/$f.diff"; then echo "$f: $total compiled forms agree"
  else bad=1; echo "$f: of $total compiled forms $(grep -a -c '^< ' "$out/$f.diff") lines differ (< Emacs, > lemacs)"; head -${LINES_SHOWN:-40} "$out/$f.diff"; tail -3 "$out/err2"; fi
done
rm -rf "$out"
exit $bad
