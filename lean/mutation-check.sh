#!/usr/bin/env bash
# Mutation check: break the Lisp in a way the model should notice, and fail
# unless the differential test written for it fails.  Each mutation runs that
# one test, not the whole file.
#
# The Lisp under test is a source-only copy of lisp/ (no .elc), so the check
# also exercises the "load source" rule.  Run from anywhere; the Lean
# executables must already be built (`cd lean && lake build`).
set -euo pipefail

repo=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd -P)
emacs=${EMACS:-emacs}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/tuned-mutation.XXXXXX")
trap 'rm -rf "$tmp"' EXIT

reset_lisp() {
    rm -rf "$tmp/lisp"
    mkdir -p "$tmp/lisp"
    cp "$repo"/lisp/*.el "$tmp/lisp/"
    # tuned-core, which tuned-home loads, reads the version beside lisp/.
    cp "$repo/VERSION" "$tmp/"
    # The Lean programs that write the tables are found beside lisp/.
    rm -rf "$tmp/scripts"
    cp -R "$repo/scripts" "$tmp/scripts"
}

# run_test FILE [NAME]: all the tests of FILE, or only the test NAME.
run_test() {
    local file=$1 selector=t
    if [ $# -gt 1 ]; then selector="\"^$2\$\""; fi
    TUNED_REQUIRE_LEAN=1 "$emacs" -Q --batch \
        -L "$tmp/lisp" -L "$repo/tests" \
        -l "$repo/tests/$file" \
        --eval "(ert-run-tests-batch-and-exit $selector)"
}

# expect_caught DESCRIPTION FILE NAME
expect_caught() {
    local description=$1 file=$2 name=$3
    if run_test "$file" "$name" >"$tmp/log" 2>&1; then
        echo "mutation survived: $description" >&2
        cat "$tmp/log" >&2
        exit 1
    fi
    # A load error or a misspelt name also fails: ask for this test's failure.
    if ! grep -q "FAILED .* $name " "$tmp/log"; then
        echo "$name did not fail: $description" >&2
        cat "$tmp/log" >&2
        exit 1
    fi
    echo "caught: $description"
}

reset_lisp

# The unmutated copy must pass, otherwise the check proves nothing.
run_test tuned-async-queue-model-tests.el >"$tmp/log" 2>&1 || {
    echo "baseline queue test failed" >&2
    cat "$tmp/log" >&2
    exit 1
}
run_test tuned-pure-model-tests.el >"$tmp/log" 2>&1 || {
    echo "baseline pure test failed" >&2
    cat "$tmp/log" >&2
    exit 1
}

# 1. The zero-width guard in tuned-jobs--truncate: width 0 must keep "".
python3 - "$tmp/lisp/tuned-jobs.el" <<'PY'
import sys
path = sys.argv[1]
text = open(path, encoding="utf-8").read()
old = '((<= width 0) "")'
new = '((< width 0) "")'
assert old in text, "truncate guard not found"
open(path, "w", encoding="utf-8").write(text.replace(old, new, 1))
PY
expect_caught "truncate loses its zero-width guard" tuned-pure-model-tests.el \
    tuned-pure-model-truncate-agrees
reset_lisp

# 2. The NUL clause in tuned-dired-preview--binary-text-p.
python3 - "$tmp/lisp/tuned-dired.el" <<'PY'
import sys
path = sys.argv[1]
text = open(path, encoding="utf-8").read()
old = '(or (and (string-search "\\0" text) t)'
new = '(or (and nil t)'
assert old in text, "binary NUL clause not found"
open(path, "w", encoding="utf-8").write(text.replace(old, new, 1))
PY
expect_caught "binary loses its NUL clause" tuned-pure-model-tests.el \
    tuned-pure-model-binary-agrees
reset_lisp

# 3. The skipping of dead files in tuned-home--recent-files.
python3 - "$tmp/lisp/tuned-home.el" <<'PY'
import sys
path = sys.argv[1]
text = open(path, encoding="utf-8").read()
old = '(when (and (recentf-include-p full) (recentf-keep-p full))'
new = '(when full'
assert old in text, "recent files filter not found"
open(path, "w", encoding="utf-8").write(text.replace(old, new, 1))
PY
expect_caught "home lists dead files" tuned-pure-model-tests.el \
    tuned-pure-model-recent-agrees
reset_lisp

# 4. The polite-stop guard in tuned-async--queue-start.
python3 - "$tmp/lisp/tuned-async.el" <<'PY'
import sys
path = sys.argv[1]
text = open(path, encoding="utf-8").read()
old = '((assoc key tuned-async--queue-stopping) nil)'
new = '((and nil (assoc key tuned-async--queue-stopping)) nil)'
assert old in text, "queue stopping guard not found"
open(path, "w", encoding="utf-8").write(text.replace(old, new, 1))
PY
expect_caught "queue starts during a polite stop" tuned-async-queue-model-tests.el \
    tuned-async-queue-model-agrees-with-the-lisp
reset_lisp

# 5. The guard that keeps unsaved edits in tuned-tmux--stale-p.
python3 - "$tmp/lisp/tuned-tmux-terminal.el" <<'PY'
import sys
path = sys.argv[1]
text = open(path, encoding="utf-8").read()
old = '(not (buffer-modified-p))'
new = 't'
assert old in text, "modified-buffer guard not found"
open(path, "w", encoding="utf-8").write(text.replace(old, new, 1))
PY
expect_caught "a changed file overwrites unsaved edits" tuned-pure-model-tests.el \
    tuned-pure-model-tmux-stale-agrees
reset_lisp

# 6. The save before leaving for a tmux pane.
python3 - "$tmp/lisp/tuned-tmux-terminal.el" <<'PY'
import sys
path = sys.argv[1]
text = open(path, encoding="utf-8").read()
old = '(save-some-buffers t)'
new = 'nil'
assert old in text, "save on switch not found"
open(path, "w", encoding="utf-8").write(text.replace(old, new, 1))
PY
expect_caught "leaving for tmux no longer saves" tuned-pure-model-tests.el \
    tuned-pure-model-tmux-move-agrees
reset_lisp

# 7. The slot given back to a running loader when the mode line changes.
python3 - "$tmp/lisp/tuned-modeline.el" <<'PY'
import sys
path = sys.argv[1]
text = open(path, encoding="utf-8").read()
old = '(when (or tuned-spinner--slot tuned-spinner-mode-line)'
new = '(when nil'
assert old in text, "loader reinstall not found"
open(path, "w", encoding="utf-8").write(text.replace(old, new, 1))
PY
expect_caught "turning the mode line off loses a loader" tuned-pure-model-tests.el \
    tuned-pure-model-modeline-slot-agrees
reset_lisp

# 8. The length of the prefix cut from a HEAD line.
python3 - "$tmp/lisp/tuned-modeline.el" <<'PY'
import sys
path = sys.argv[1]
text = open(path, encoding="utf-8").read()
old = '(substring head 16)'
new = '(substring head 15)'
assert old in text, "branch prefix cut not found"
open(path, "w", encoding="utf-8").write(text.replace(old, new, 1))
PY
expect_caught "the branch keeps a slash" tuned-pure-model-tests.el \
    tuned-pure-model-modeline-head-agrees
reset_lisp

# The configuration parity check: a difference must not pass unlisted.
python3 - "$tmp/lisp/tuned-parity.el" <<'PY'
import sys
path = sys.argv[1]
text = open(path, encoding="utf-8").read()
old = '(if (member (cons a b) allowed)'
new = '(if t'
assert old in text, "parity allowance test not found"
open(path, "w", encoding="utf-8").write(text.replace(old, new, 1))
PY
expect_caught "an unlisted configuration difference passes" tuned-pure-model-tests.el \
    tuned-pure-model-parity-agrees
reset_lisp

# A new window must not be split off the frame root while an editing window
# exists.
python3 - "$tmp/lisp/tuned-windows.el" <<'PY'
import sys
path = sys.argv[1]
text = open(path, encoding="utf-8").read()
old = "(tuned-windows--most-recent-window #'tuned-windows--ordinary-p)\n        (frame-root-window))))"
new = "(frame-root-window))))"
assert old in text, "split parent fallback not found"
open(path, "w", encoding="utf-8").write(text.replace(old, new, 1))
PY
expect_caught "a new window is split off the whole frame" tuned-pure-model-tests.el \
    tuned-pure-model-open-window-agrees
reset_lisp

# A tool left behind in an editing window must not replace a panel's view.
python3 - "$tmp/lisp/tuned-panel.el" <<'PY'
import sys
path = sys.argv[1]
text = open(path, encoding="utf-8").read()
old = "(when (or selected\n"
new = "(when (or t selected\n"
assert old in text, "adoption rule not found"
open(path, "w", encoding="utf-8").write(text.replace(old, new, 1))
PY
expect_caught "a stray tool replaces what a panel shows" tuned-pure-model-tests.el \
    tuned-pure-model-panel-adopt-agrees
reset_lisp

# A window left with nothing to show must close, not hold a placeholder.
python3 - "$tmp/lisp/tuned-panel.el" <<'PY'
import sys
path = sys.argv[1]
text = open(path, encoding="utf-8").read()
old = "(if (tuned-panel--editing-window-besides window)"
new = "(if nil"
assert old in text, "hole closing not found"
open(path, "w", encoding="utf-8").write(text.replace(old, new, 1))
PY
expect_caught "a placeholder window is left behind" tuned-pure-model-tests.el \
    tuned-pure-model-panel-leftover-agrees
reset_lisp

# The quoted search in the quickfix buffer's name, which swiper reads back.
python3 - "$tmp/lisp/tuned-quickfix.el" <<'PY'
import sys
path = sys.argv[1]
text = open(path, encoding="utf-8").read()
old = '(format "*quickfix \\"%s\\"*" search)'
new = '(format "*quickfix %s*" search)'
assert old in text, "quickfix name format not found"
open(path, "w", encoding="utf-8").write(text.replace(old, new, 1))
PY
expect_caught "the quickfix name loses its quotes" tuned-pure-model-tests.el \
    tuned-pure-model-quickfix-name-agrees
reset_lisp

# :cclose on a maximized panel must put the panels back first.
python3 - "$tmp/lisp/tuned-quickfix.el" <<'PY'
import sys
path = sys.argv[1]
text = open(path, encoding="utf-8").read()
old = "(tuned-panel-restore-buffer buffer))"
new = "nil)"
assert old in text, "panel restore not found"
open(path, "w", encoding="utf-8").write(text.replace(old, new, 1))
PY
expect_caught ":cclose leaves a maximized list" tuned-pure-model-tests.el \
    tuned-pure-model-quickfix-windows-agree
reset_lisp

# The padding must reach the requested width, not one column less.
python3 - "$tmp/lisp/tuned-git-commands.el" <<'PY'
import sys
path = sys.argv[1]
text = open(path, encoding="utf-8").read()
old = '(max 0 (- width (string-width text)))'
new = '(max 0 (- (1- width) (string-width text)))'
assert old in text, "blame padding not found"
open(path, "w", encoding="utf-8").write(text.replace(old, new, 1))
PY
expect_caught "blame padding stops one column short" tuned-pure-model-tests.el \
    tuned-pure-model-gblame-pad-agrees
reset_lisp

# A content line with no header must not become a record.
python3 - "$tmp/lisp/tuned-git-commands.el" <<'PY'
import sys
path = sys.argv[1]
text = open(path, encoding="utf-8").read()
old = '((and hash (string-prefix-p "\\t" text))'
new = '((string-prefix-p "\\t" text)'
assert old in text, "blame content guard not found"
open(path, "w", encoding="utf-8").write(text.replace(old, new, 1))
PY
expect_caught "blame invents a record without a header" tuned-pure-model-tests.el \
    tuned-pure-model-gblame-parse-agrees
reset_lisp

# A trailing newline is not an extra result line.
python3 - "$tmp/lisp/tuned-org-babel-async.el" <<'PY'
import sys
path = sys.argv[1]
text = open(path, encoding="utf-8").read()
old = '(when (and (> end (point-min)) (eq (char-before end) ?\\n))'
new = '(when nil'
assert old in text, "org tail newline trim not found"
open(path, "w", encoding="utf-8").write(text.replace(old, new, 1))
PY
expect_caught "org tail counts the trailing newline" tuned-pure-model-tests.el \
    tuned-pure-model-org-tail-agrees
reset_lisp

# A row with a relative path must not enter the cache.
python3 - "$tmp/lisp/tuned-completion.el" <<'PY'
import sys
path = sys.argv[1]
text = open(path, encoding="utf-8").read()
old = r'(truncate-string-to-width text column 0 ?\s)'
assert old in text, "mutation site not found"
open(path, "w", encoding="utf-8").write(text.replace(old, '(truncate-string-to-width text column)', 1))
PY
expect_caught "a covered line loses its menu column" tuned-pure-model-tests.el \
    tuned-pure-model-compose-agrees
reset_lisp

python3 - "$tmp/lisp/tuned-completion.el" <<'PY'
import sys
path = sys.argv[1]
text = open(path, encoding="utf-8").read()
old = '(if (bolp) 0 (current-column))'
assert old in text, "mutation site not found"
open(path, "w", encoding="utf-8").write(text.replace(old, '0', 1))
PY
expect_caught "a continued line counts tab stops from the screen line" tuned-pure-model-tests.el \
    tuned-pure-model-expand-agrees
reset_lisp

python3 - "$tmp/lisp/tuned-worker.el" <<'PY'
import sys
path = sys.argv[1]
text = open(path, encoding="utf-8").read()
old = '(file-name-absolute-p (nth 2 row))'
new = 't'
assert old in text, "worker absolute-path check not found"
open(path, "w", encoding="utf-8").write(text.replace(old, new, 1))
PY
expect_caught "worker accepts a relative path" tuned-pure-model-tests.el \
    tuned-pure-model-worker-row-agrees
reset_lisp

# A space is not a printable help key.
python3 - "$tmp/lisp/tuned-help.el" <<'PY'
import sys
path = sys.argv[1]
text = open(path, encoding="utf-8").read()
old = '(and (integerp event) (<= 33 event 126))'
new = '(and (integerp event) (<= 32 event 126))'
assert old in text, "help printable range not found"
open(path, "w", encoding="utf-8").write(text.replace(old, new, 1))
PY
expect_caught "help shows a non-printable key" tuned-pure-model-tests.el \
    tuned-pure-model-help-printable-agrees
reset_lisp

python3 - "$tmp/lisp/tuned-git-commands.el" <<'PY'
import sys
path = sys.argv[1]
text = open(path, encoding="utf-8").read()
old = '(max 0 (- width (string-width text)))'
assert old in text, "mutation site not found"
open(path, "w", encoding="utf-8").write(text.replace(old, '(max 0 (- width (length text)))', 1))
PY
expect_caught "blame padding counts characters, not columns" tuned-pure-model-tests.el \
    tuned-pure-model-gblame-pad-agrees
reset_lisp

python3 - "$tmp/lisp/tuned-worker.el" <<'PY'
import sys
path = sys.argv[1]
text = open(path, encoding="utf-8").read()
old = '(not (gethash symbol cache))'
assert old in text, "mutation site not found"
open(path, "w", encoding="utf-8").write(text.replace(old, 't', 1))
PY
expect_caught "seeding overwrites a cached doc" tuned-pure-model-tests.el \
    tuned-pure-model-worker-seed-agrees
reset_lisp

python3 - "$tmp/lisp/tuned-help.el" <<'PY'
import sys
path = sys.argv[1]
text = open(path, encoding="utf-8").read()
old = '(gethash key seen)'
assert old in text, "mutation site not found"
open(path, "w", encoding="utf-8").write(text.replace(old, 'nil', 1))
PY
expect_caught "help lists a key twice" tuned-pure-model-tests.el \
    tuned-pure-model-help-collect-agrees
reset_lisp

python3 - "$tmp/lisp/tuned-spinner.el" <<'PY'
import sys
path = sys.argv[1]
text = open(path, encoding="utf-8").read()
old = "(when shown (tuned-spinner-stop nil #'tuned-spinner--slot-draw))"
assert old in text, "mutation site not found"
open(path, "w", encoding="utf-8").write(text.replace(old, '(ignore shown)', 1))
PY
expect_caught "a hidden loader keeps its clock" tuned-pure-model-tests.el \
    tuned-pure-model-loader-agrees
reset_lisp

python3 - "$tmp/lisp/tuned-modeline.el" <<'PY'
import sys
path = sys.argv[1]
text = open(path, encoding="utf-8").read()
old = '(max 12 (/ width 2))'
assert old in text, "mutation site not found"
open(path, "w", encoding="utf-8").write(text.replace(old, '(max 12 (/ width 3))', 1))
PY
expect_caught "the buffer name is cut shorter" tuned-pure-model-tests.el \
    tuned-pure-model-modeline-columns-agree
reset_lisp

python3 - "$tmp/lisp/tuned-async.el" <<'PY'
import sys
path = sys.argv[1]
text = open(path, encoding="utf-8").read()
old = '      (tuned-async-abort old))'
assert old in text, "mutation site not found"
open(path, "w", encoding="utf-8").write(text.replace(old, '      (ignore old))', 1))
PY
expect_caught "a newer run leaves the older one running" tuned-pure-model-tests.el \
    tuned-pure-model-results-agree
reset_lisp

python3 - "$tmp/lisp/tuned-async.el" <<'PY'
import sys
path = sys.argv[1]
text = open(path, encoding="utf-8").read()
old = "  (eq (tuned-async-status proc) 'running))"
assert old in text, "mutation site not found"
open(path, "w", encoding="utf-8").write(text.replace(old, '  (process-live-p proc))', 1))
PY
expect_caught "an exited task is taken for finished" tuned-pure-model-tests.el \
    tuned-pure-model-results-agree
reset_lisp

# A render during a write must name the queue again.
python3 - "$tmp/lisp/tuned-git-status.el" <<'PY'
import sys
path = sys.argv[1]
text = open(path, encoding="utf-8").read()
old = "(tuned-spinner-mode-line-label (tuned-git-status--queue-label))"
assert old in text, "relabel not found"
open(path, "w", encoding="utf-8").write(text.replace(old, "(ignore)", 1))
PY
expect_caught "a refresh leaves the wrong label on a busy queue" tuned-pure-model-tests.el \
    tuned-pure-model-git-label-flow-agrees
reset_lisp

# Leaving a filled frame keeps the file visited in it.
python3 - "$tmp/lisp/tuned-panel.el" <<'PY'
import sys
path = sys.argv[1]
text = open(path, encoding="utf-8").read()
old = "(cond ((not (tuned-panel--tab-p buffer)) buffer)"
assert old in text, "visited buffer not found"
open(path, "w", encoding="utf-8").write(text.replace(old, "(cond (nil buffer)", 1))
PY
expect_caught "leaving a filled frame drops the visited file" tuned-pure-model-tests.el \
    tuned-pure-model-panel-fill-agrees

reset_lisp

# A tag name that changed must be drawn.
python3 - "$tmp/lisp/tuned-tagbar.el" <<'PY'
import sys
path = sys.argv[1]
text = open(path, encoding="utf-8").read()
old = '''(list (substring-no-properties name)
'''
assert old in text, "the tagbar keeps the text of old tag names: text not found"
open(path, "w", encoding="utf-8").write(text.replace(old, '''(list 0
''', 1))
PY
expect_caught "the tagbar keeps the text of old tag names" tuned-pure-model-tests.el \
    tuned-pure-model-tagbar-refresh-agrees

# A saved buffer must be read again, however large.
python3 - "$tmp/lisp/tuned-tagbar.el" <<'PY'
import sys
path = sys.argv[1]
text = open(path, encoding="utf-8").read()
old = "(not (buffer-modified-p))"
assert old in text, "a saved large buffer keeps its old tags: text not found"
open(path, "w", encoding="utf-8").write(text.replace(old, "nil", 1))
PY
expect_caught "a saved large buffer keeps its old tags" tuned-pure-model-tests.el \
    tuned-pure-model-tagbar-index-agrees

# Another tool must not take the only source window.
python3 - "$tmp/lisp/tuned-panel.el" <<'PY'
import sys
path = sys.argv[1]
text = open(path, encoding="utf-8").read()
old = "(tuned-panel-buffer-p (window-buffer window)))"
assert old in text, "a tool stays in the only source window: text not found"
open(path, "w", encoding="utf-8").write(text.replace(old, "nil)", 1))
PY
expect_caught "a tool stays in the only source window" tuned-pure-model-tests.el \
    tuned-pure-model-panel-settle-agrees

# Moving in the GBlame window must lead.
python3 - "$tmp/lisp/tuned-git-commands.el" <<'PY'
import sys
path = sys.argv[1]
text = open(path, encoding="utf-8").read()
old = "(blame-moved 'blame)"
assert old in text, "the source ignores its blame window: text not found"
open(path, "w", encoding="utf-8").write(text.replace(old, "(blame-moved nil)", 1))
PY
expect_caught "the source ignores its blame window" tuned-pure-model-tests.el \
    tuned-pure-model-gblame-leader-agrees
reset_lisp

# A commit's details reach its other lines.
python3 - "$tmp/lisp/tuned-git-commands.el" <<'PY'
import sys
path = sys.argv[1]
text = open(path, encoding="utf-8").read()
old = '''(setcdr (cdr record) (list (nth 0 details) (nth 1 details)))'''
assert old in text, "blame lines lose their author and date: text not found"
open(path, "w", encoding="utf-8").write(text.replace(old, '''(ignore details)''', 1))
PY
expect_caught "blame lines lose their author and date" tuned-pure-model-tests.el \
    tuned-pure-model-gblame-complete-agrees

reset_lisp

# A diff inserted later moves the sections after it.
python3 - "$tmp/lisp/tuned-git-status.el" <<'PY'
import sys
path = sys.argv[1]
text = open(path, encoding="utf-8").read()
old = '''(tuned-git-status--shift start length)'''
assert old in text, "section shift not found"
open(path, "w", encoding="utf-8").write(text.replace(old, "(ignore)", 1))
PY
expect_caught "a late diff leaves the later sections where they were" tuned-pure-model-tests.el \
    tuned-pure-model-status-lazy-agrees

reset_lisp

# A deletion at the end of the buffer must mark the last line, not the one
# after it.
python3 - "$tmp/lisp/tuned-git-gutter.el" <<'PY'
import sys
path = sys.argv[1]
text = open(path, encoding="utf-8").read()
old = '''(max 0 (min start (1- lines)))'''
assert old in text, "deletion clamp not found"
open(path, "w", encoding="utf-8").write(text.replace(old, "start", 1))
PY
expect_caught "a deletion at the end marks a line that is not there" tuned-pure-model-tests.el \
    tuned-pure-model-gutter-agrees

reset_lisp

# SPC g d aims at the unstaged diff, not the staged one.
python3 - "$tmp/lisp/tuned-git-status.el" <<'PY'
import sys
path = sys.argv[1]
text = open(path, encoding="utf-8").read()
old = '''(eq (plist-get section :status) 'unstaged)'''
assert old in text, "aim status not found"
open(path, "w", encoding="utf-8").write(text.replace(old, '''(eq (plist-get section :status) 'staged)''', 1))
PY
expect_caught "the file diff goes to the staged changes first" tuned-pure-model-tests.el \
    tuned-pure-model-land-agrees

reset_lisp

# A deletion mark does not glue the change below it.
python3 - "$tmp/lisp/tuned-git-gutter.el" <<'PY'
import sys
path = sys.argv[1]
text = open(path, encoding="utf-8").read()
old = '''(not (eq (overlay-get last 'tuned-git-gutter-kind) 'delete))'''
assert old in text, "deletion rule not found"
open(path, "w", encoding="utf-8").write(text.replace(old, "t", 1))
PY
expect_caught "next-hunk skips the change after a deletion" tuned-pure-model-tests.el \
    tuned-pure-model-next-hunk-agrees

reset_lisp

# An older run must not write into the new log.
python3 - "$tmp/lisp/tuned-git-log.el" <<'PY'
import sys
path = sys.argv[1]
text = open(path, encoding="utf-8").read()
old = '''(= run tuned-git-log--run)'''
assert old in text, "run check not found"
open(path, "w", encoding="utf-8").write(text.replace(old, "run", 1))
PY
expect_caught "an older run writes into the new log" tuned-pure-model-tests.el \
    tuned-pure-model-git-log-agrees

reset_lisp

# The half line at the end of a chunk must be kept for the next one.
python3 - "$tmp/lisp/tuned-git-log.el" <<'PY'
import sys
path = sys.argv[1]
text = open(path, encoding="utf-8").read()
old = '''(cons (butlast parts) rest)'''
assert old in text, "kept half line not found"
open(path, "w", encoding="utf-8").write(text.replace(old, '''(cons (butlast parts) "")''', 1))
PY
expect_caught "a line cut by the pipe loses its first half" tuned-pure-model-tests.el \
    tuned-pure-model-git-log-agrees

reset_lisp

# The log takes the bottom window, not one beside it.
python3 - "$tmp/lisp/tuned-git-log.el" <<'PY'
import sys
path = sys.argv[1]
text = open(path, encoding="utf-8").read()
old = '''(slot . 0)'''
assert old in text, "slot not found"
open(path, "w", encoding="utf-8").write(text.replace(old, "(slot . 1)", 1))
PY
expect_caught "the log opens beside the quickfix list" tuned-pure-model-tests.el \
    tuned-pure-model-git-log-place-agrees

reset_lisp

# A wait that is open must not be opened again.
python3 - "$tmp/lisp/tuned-perf-probes.el" <<'PY'
import sys
path = sys.argv[1]
text = open(path, encoding="utf-8").read()
old = '''(not (assq buffer tuned-perf--gutter-waits))'''
assert old in text, "open guard not found"
open(path, "w", encoding="utf-8").write(text.replace(old, "t", 1))
PY
expect_caught "a second edit opens a second wait" tuned-pure-model-tests.el \
    tuned-pure-model-gutter-waits-agree

reset_lisp

# A slow buffer must arm the timer again.
python3 - "$tmp/lisp/tuned-git-gutter.el" <<'PY'
import sys
path = sys.argv[1]
text = open(path, encoding="utf-8").read()
old = '''(<= delay tuned-git-gutter--armed)'''
assert old in text, "armed check not found"
open(path, "w", encoding="utf-8").write(text.replace(old, "t", 1))
PY
expect_caught "a slow buffer is looked at early" tuned-pure-model-tests.el \
    tuned-pure-model-gutter-timer-agrees

reset_lisp

# Each jump must ask for less indentation than the last hit.
python3 - "$tmp/lisp/tuned-context.el" <<'PY'
import sys
path = sys.argv[1]
text = open(path, encoding="utf-8").read()
old = '''(setq bound (current-indentation))'''
assert old in text, "bound update not found"
open(path, "w", encoding="utf-8").write(text.replace(old, "nil", 1))
PY
expect_caught "a sibling is taken for an enclosing block" tuned-pure-model-tests.el \
    tuned-pure-model-context-agrees

reset_lisp

# A header is carried only past an edit below what it read.
python3 - "$tmp/lisp/tuned-context.el" <<'PY'
import sys
path = sys.argv[1]
text = open(path, encoding="utf-8").read()
old = '''((> beg (nth 2 kept))))'''
assert old in text, "reach check not found"
open(path, "w", encoding="utf-8").write(text.replace(old, "((> beg 0)))", 1))
PY
expect_caught "a header outlives an edit it had read" tuned-pure-model-tests.el \
    tuned-pure-model-context-kept-agrees

# What the window says of a `rw', a `simp' and an `omega'.
python3 - "$tmp/lisp/tuned-lean-lens.el" <<'PY'
import sys
path = sys.argv[1]
text = open(path, encoding="utf-8").read()
old = '(concat (if (< (car term) 0) " - " " + ")'
assert old in text, "sign of a term not found"
open(path, "w", encoding="utf-8").write(
    text.replace(old, '(concat (if (< (car term) 0) " + " " + ")', 1))
PY
expect_caught "a negative term is written as a positive one" \
    tuned-pure-model-tests.el tuned-pure-model-lean-lens-linear
reset_lisp

python3 - "$tmp/lisp/tuned-lean-lens.el" <<'PY'
import sys
path = sys.argv[1]
text = open(path, encoding="utf-8").read()
old = "(apply #'append (or new groups))))"
assert old in text, "fallback of differing not found"
open(path, "w", encoding="utf-8").write(
    text.replace(old, "(apply #'append new)))", 1))
PY
expect_caught "a step that changed no line shows nothing" \
    tuned-pure-model-tests.el tuned-pure-model-lean-lens-differing
reset_lisp

python3 - "$tmp/lisp/tuned-lean-lens.el" <<'PY'
import sys
path = sys.argv[1]
text = open(path, encoding="utf-8").read()
old = """(setq facts (seq-take facts (cdr (car stack)))
          stack (cdr stack)))"""
assert old in text, "forgetting the facts of a case not found"
open(path, "w", encoding="utf-8").write(
    text.replace(old, "(setq stack (cdr stack)))", 1))
PY
expect_caught "a case keeps the facts it added" \
    tuned-pure-model-tests.el tuned-pure-model-lean-lens-omega
reset_lisp

python3 - "$tmp/lisp/tuned-lean-lens.el" <<'PY'
import sys
path = sys.argv[1]
text = open(path, encoding="utf-8").read()
old = "(_ (append stp sug '(after)))"
assert old in text, "order of the parts not found"
open(path, "w", encoding="utf-8").write(
    text.replace(old, "(_ (append sug stp '(after)))", 1))
PY
expect_caught "the words of Lean come before the steps of a rw" \
    tuned-pure-model-tests.el tuned-pure-model-lean-lens-layout-all
reset_lisp

echo "all mutations caught"
