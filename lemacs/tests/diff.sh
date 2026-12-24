#!/bin/sh
# One program at a time, to leave the computer to others.
# Evaluate the same forms with Emacs and with lemacs, and show where the values differ.
cd "$(dirname "$0")/diff" || exit 2
bin=../../.lake/build/bin/lemacs
emacs=${EMACS:-emacs}
out=$(mktemp -d)
bad=0
suites=${*:-data cl buffer recursion keys width locals props closures classes processes windows tables hooks keymaps undo syntax bytes}
for f in $suites; do
  LC_ALL=en_US.UTF-8 "$emacs" -Q --batch -l run.el "$f.el" >"$out/$f.emacs" 2>"$out/$f.err1"
  LC_ALL=en_US.UTF-8 "$bin" -Q --batch -l run.el "$f.el" >"$out/$f.lemacs" 2>"$out/$f.err2"
done
for f in $suites; do
  total=$(grep -a -c '^[0-9]*: ' "$out/$f.emacs")
  if diff -a "$out/$f.emacs" "$out/$f.lemacs" >"$out/$f.diff"; then echo "$f: $total forms agree"
  else bad=1; echo "$f: of $total forms $(grep -a -c '^<' "$out/$f.diff") lines differ (< Emacs, > lemacs)"; cat "$out/$f.diff" "$out/$f.err2"; fi
done
rm -rf "$out"
exit $bad
