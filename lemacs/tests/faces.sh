#!/bin/sh
# Color files with Emacs and with lemacs, and show where the faces differ.  Two files at a time.
cd "$(dirname "$0")/../.." || exit 2
bin=${BIN:-lemacs/.lake/build/bin/lemacs}
emacs=${EMACS:-emacs}
out=$(mktemp -d)
export LC_ALL=en_US.UTF-8
mode() {
  case $1 in
    *.el) echo emacs-lisp-mode;; *.py) echo python-mode;; *.sh) echo sh-mode;; *.mk) echo makefile-gmake-mode;; *.pl) echo perl-mode;;
    *.rb) echo ruby-mode;; *.*) echo "${1##*.}-mode";;
  esac
}
one() {
  k=$(echo "$1" | tr / _); m=$(mode "$1")
  "$emacs" -Q --batch -l lemacs/tests/faces.el "$1" "$m" >"$out/$k.emacs" 2>/dev/null
  "$bin" -Q --batch -l lemacs/tests/faces.el "$1" "$m" >"$out/$k.lemacs" 2>"$out/$k.err"
  if [ -s "$out/$k.emacs" ] && diff "$out/$k.emacs" "$out/$k.lemacs" >"$out/$k.diff"; then echo "$1: $(wc -l <"$out/$k.emacs" | tr -d ' ') parts agree"
  else echo "$1: differs in $(grep -c '^[<>]' "$out/$k.diff") lines (< Emacs, > lemacs)"; head -${LINES_SHOWN:-12} "$out/$k.diff"; head -3 "$out/$k.err"; fi
}
[ $# = 0 ] && set -- lisp/tuned-perf-trace.el lisp/tuned-async-evaluate.el lisp/tuned-context.el lisp/tuned-autoloads.el lisp/tuned-lean.el tests/tuned-async-evaluate-tests.el lemacs/lisp/core.el lemacs/tests/diff/data.el lemacs/tests/faces/sample.*
while [ $# -gt 0 ]; do
  one "$1" >"$out/1" & [ $# -gt 1 ] && one "$2" >"$out/2" &
  wait; cat "$out/1"; [ $# -gt 1 ] && { cat "$out/2"; shift; }
  shift
done | tee "$out/all"
grep -q differs "$out/all" && bad=1 || bad=0
rm -rf "$out"
exit $bad
