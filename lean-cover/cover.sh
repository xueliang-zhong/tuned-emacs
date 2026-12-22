#!/usr/bin/env bash
# Find what lisp/ takes for granted and cover it with proofs: see README.md.
set -euo pipefail

here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
emacs="${EMACS:-emacs}"

# Byte code makes this several times as fast.  It goes to .build/, so no .elc
# is ever left beside a source.
elc="$here/.build/elc"
modules=(cover-rules cover-ir cover-ledger cover-lean cover)
fresh=1
for module in "${modules[@]}"; do
    [[ "$elc/$module.elc" -nt "$here/emacs/$module.el" ]] || fresh=0
done
if [[ "$fresh" = 0 ]]; then
    new="$here/.build/elc-$$"
    mkdir -p "$new"
    trap 'rm -rf "$new"' EXIT
    files=()
    for module in "${modules[@]}"; do
        cp "$here/emacs/$module.el" "$new/"
        files+=("$new/$module.el")
    done
    "$emacs" -Q --batch -L "$new" --eval '(setq byte-compile-error-on-warn t)' \
        -f batch-byte-compile "${files[@]}"
    rm -rf "$elc"
    mv "$new" "$elc"
    trap - EXIT
fi

# The tests that take long run side by side, each in an Emacs of its own.
if [[ "${1:-}" = test ]]; then
    logs="$(mktemp -d)"
    trap 'rm -rf "$logs"' EXIT
    tests=(cover-two-runs-are-identical cover-every-rule-is-needed
           cover-primitives-agree-with-emacs
           cover-generated-functions-agree-with-the-lisp
           cover-state-agrees-with-emacs
           cover-try-tells-safe-callbacks-from-unsafe-ones
           cover-check-refuses-a-false-proof
           cover-check-notices-a-change-of-the-lisp)
    rest="(not (member $(printf '%s ' "${tests[@]}")))"
    (cd "$here" && lake build >/dev/null 2>&1) || true
    # The tests must not see or change the files of the user's own Emacs.
    export ELAN_HOME="${ELAN_HOME:-$HOME/.elan}" HOME="$logs/home"
    mkdir -p "$HOME"
    pids=()
    for selector in "${tests[@]}" "$rest"; do
        "$emacs" -Q --batch --eval "(defvar cover-dir \"$here/\")" -L "$elc" \
            -l "$here/test/cover-lean-tests.el" \
            --eval "(ert-run-tests-batch-and-exit '$selector)" \
            >"$logs/${#pids[@]}" 2>&1 &
        pids+=($!)
    done
    failed=0
    for i in "${!pids[@]}"; do
        if wait "${pids[$i]}"; then
            grep -E '^ +passed|^ +skipped' "$logs/$i" || true
        else
            failed=1
            cat "$logs/$i"
        fi
    done
    exit "$failed"
fi
exec "$emacs" -Q --batch --eval "(setq native-comp-jit-compilation nil)" \
    --eval "(defvar cover-dir \"$here/\")" -L "$elc" -l cover -f cover-main -- "$@"
