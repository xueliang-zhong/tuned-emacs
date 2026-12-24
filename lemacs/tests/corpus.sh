#!/bin/sh
# Read and print every form of the Lisp in this repository with Emacs and with lemacs.
cd "$(dirname "$0")/.." || exit 2
out=$(mktemp -d); bin=$PWD/.lake/build/bin/lemacs; files=$(ls "$PWD"/../lisp/*.el "$PWD"/../tests/*.el "$PWD"/../configs/*.el 2>/dev/null)
# shellcheck disable=SC2086
LC_ALL=en_US.UTF-8 "${EMACS:-emacs}" -Q --batch -l tests/diff/forms.el $files >"$out/e" 2>"$out/e.err" &
# shellcheck disable=SC2086
LC_ALL=en_US.UTF-8 "$bin" -Q --batch -l tests/diff/forms.el $files >"$out/l" 2>"$out/l.err" || echo "lemacs ended with status $?"
wait
n=$(wc -l <"$out/e")
if cmp -s "$out/e" "$out/l"; then echo "corpus: $n forms of $(echo "$files" | wc -l) files read and print the same"; s=0
else echo "corpus: $(diff "$out/e" "$out/l" | grep -c '^<') of $n forms differ"; diff "$out/e" "$out/l" | head -${SHOW:-20}; head -5 "$out/l.err"; s=1; fi
rm -rf "$out"; exit $s
