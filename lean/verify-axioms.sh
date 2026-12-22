#!/usr/bin/env bash
# Check the spec theorems, and those stated in lisp/ with `deftheorem', against
# an axiom whitelist.  A `sorry` shows up as
# `sorryAx`; a new axiom (or a changed statement that needs one) fails here.
set -euo pipefail

cd "$(dirname "${BASH_SOURCE[0]}")"

# A `sorry`, `admit`, new axiom or `native_decide` is not allowed even if the
# spec theorems happen not to use it.
if grep -rnE '\b(sorry|admit)\b|^[[:space:]]*axiom[[:space:]]|\bnative_decide\b' \
    --include='*.lean' --exclude-dir=.lake .; then
    echo "forbidden proof escape found in the Lean sources" >&2
    exit 1
fi

tmp=$(mktemp "${TMPDIR:-/tmp}/tuned-axioms.XXXXXX")
trap 'rm -f "$tmp"' EXIT

{
    echo "import Tuned"
    while IFS= read -r name; do
        case "$name" in
            "" | "#"*) continue ;;
        esac
        echo "#print axioms $name"
    done < <(cat axioms.txt Tuned/Generated/theorems.txt)
} >"$tmp"

# After a long name Lean breaks the list of axioms; a line that starts with a
# space goes on from the one before it.
raw=$(lake env lean "$tmp") || {
    printf '%s\nLean could not read the theorems\n' "$raw" >&2
    exit 1
}
output=$(printf '%s\n' "$raw" |
    awk 'NR > 1 && !/^ / { print "" } { printf "%s", $0 } END { print "" }')
printf '%s\n' "$output"

# `#print axioms` prints either "does not depend on any axioms" or
# "depends on axioms: [a, b, ...]".  Only the three standard Lean axioms may
# appear.
bad=$(printf '%s\n' "$output" |
    grep -E "depends on axioms" |
    grep -vE "\[(propext|Classical.choice|Quot.sound)(, (propext|Classical.choice|Quot.sound))*\]" || true)

if [ -n "$bad" ]; then
    echo "unexpected axiom in the spec theorems:" >&2
    printf '%s\n' "$bad" >&2
    exit 1
fi

if printf '%s\n' "$output" | grep -q "sorryAx"; then
    echo "sorryAx found in the spec theorems" >&2
    exit 1
fi

echo "axiom whitelist ok ($(cat axioms.txt Tuned/Generated/theorems.txt |
    grep -cvE '^[[:space:]]*(#|$)') theorems)"
