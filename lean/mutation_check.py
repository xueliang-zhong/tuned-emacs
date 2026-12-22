#!/usr/bin/env python3
"""Mutation check: break the Lisp in a way the model should notice, and fail
unless the differential test written for it fails.

Each mutation edits its own source-only copy of lisp/ (no .elc) and runs one
test there, so mutations cannot affect each other, run in parallel (but for
the few marked `alone'), and also exercise the "load source" rule.  Run from anywhere; the Lean executables must
already be built (`cd lean && lake build`).

EMACS names the Emacs to use, and TUNED_MUTATION_JOBS how many run at once.
"""

import os
import shutil
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from typing import NamedTuple

REPO = Path(__file__).resolve().parent.parent
EMACS = os.environ.get("EMACS", "emacs")
JOBS = int(os.environ.get("TUNED_MUTATION_JOBS", 0)) or max(
    1, min(4, (os.cpu_count() or 2) // 2))

PURE = "tuned-pure-model-tests.el"
QUEUE = "tuned-async-queue-model-tests.el"
THEOREM = "tuned-theorem-tests.el"


class Mutation(NamedTuple):
    """Replace the first OLD in lisp/FILE by NEW: TEST, in SUITE, must fail."""

    breaks: str  # what goes wrong, for the report
    file: str
    old: str
    new: str
    test: str
    suite: str = PURE
    alone: bool = False  # the test needs an idle machine to see a race


MUTATIONS = [
    # The zero-width guard in tuned-jobs--truncate: width 0 must keep "".
    Mutation("truncate loses its zero-width guard",
             "tuned-jobs.el",
             '((<= width 0) "")',
             '((< width 0) "")',
             "tuned-pure-model-truncate-agrees"),
    # The NUL clause in tuned-dired-preview--binary-text-p.
    Mutation("binary loses its NUL clause",
             "tuned-dired.el",
             r'(or (and (string-search "\0" text) t)',
             "(or (and nil t)",
             "tuned-pure-model-binary-agrees"),
    # The skipping of dead files in tuned-home--recent-files.
    Mutation("home lists dead files",
             "tuned-home.el",
             "(when (and (recentf-include-p full) (recentf-keep-p full))",
             "(when full",
             "tuned-pure-model-recent-agrees"),
    # The polite-stop guard in tuned-async--queue-start.
    Mutation("queue starts during a polite stop",
             "tuned-async.el",
             "((assoc key tuned-async--queue-stopping) nil)",
             "((and nil (assoc key tuned-async--queue-stopping)) nil)",
             "tuned-async-queue-model-agrees-with-the-lisp",
             QUEUE),
    # The guard that keeps unsaved edits in tuned-tmux--stale-p.
    Mutation("a changed file overwrites unsaved edits",
             "tuned-tmux-terminal.el",
             "(not (buffer-modified-p))",
             "t",
             "tuned-pure-model-tmux-stale-agrees"),
    # The save before leaving for a tmux pane.
    Mutation("leaving for tmux no longer saves",
             "tuned-tmux-terminal.el",
             "(save-some-buffers t)",
             "nil",
             "tuned-pure-model-tmux-move-agrees"),
    # The slot given back to a running loader when the mode line changes.
    Mutation("turning the mode line off loses a loader",
             "tuned-modeline.el",
             "(when (or tuned-spinner--slot tuned-spinner-mode-line)",
             "(when nil",
             "tuned-pure-model-modeline-slot-agrees"),
    # The length of the prefix cut from a HEAD line.
    Mutation("the branch keeps a slash",
             "tuned-modeline.el",
             "(substring head 16)",
             "(substring head 15)",
             "tuned-pure-model-modeline-head-agrees"),
    # The configuration parity check: a difference must not pass unlisted.
    Mutation("an unlisted configuration difference passes",
             "tuned-parity.el",
             "(if (member (cons a b) allowed)",
             "(if t",
             "tuned-pure-model-parity-agrees"),
    # A new window must not be split off the frame root while an editing window
    # exists.
    Mutation("a new window is split off the whole frame",
             "tuned-windows.el",
             """(tuned-windows--most-recent-window #'tuned-windows--ordinary-p)
        (frame-root-window))))""",
             "(frame-root-window))))",
             "tuned-pure-model-open-window-agrees"),
    # A tool left behind in an editing window must not replace a panel's view.
    Mutation("a stray tool replaces what a panel shows",
             "tuned-panel.el",
             "(when (or selected\n",
             "(when (or t selected\n",
             "tuned-pure-model-panel-adopt-agrees"),
    # A window left with nothing to show must close, not hold a placeholder.
    Mutation("a placeholder window is left behind",
             "tuned-panel.el",
             "(if (tuned-panel--editing-window-besides window)",
             "(if nil",
             "tuned-pure-model-panel-leftover-agrees"),
    # The quoted search in the quickfix buffer's name, which swiper reads back.
    Mutation("the quickfix name loses its quotes",
             "tuned-quickfix.el",
             r'(format "*quickfix \"%s\"*" search)',
             '(format "*quickfix %s*" search)',
             "tuned-pure-model-quickfix-name-agrees"),
    # :cclose on a maximized panel must put the panels back first.
    Mutation(":cclose leaves a maximized list",
             "tuned-quickfix.el",
             "(tuned-panel-restore-buffer buffer))",
             "nil)",
             "tuned-pure-model-quickfix-windows-agree"),
    # The padding must reach the requested width, not one column less.
    Mutation("blame padding stops one column short",
             "tuned-git-commands.el",
             "(max 0 (- width (string-width text)))",
             "(max 0 (- (1- width) (string-width text)))",
             "tuned-pure-model-gblame-pad-agrees"),
    # A content line with no header must not become a record.
    Mutation("blame invents a record without a header",
             "tuned-git-commands.el",
             r'((and hash (string-prefix-p "\t" text))',
             r'((string-prefix-p "\t" text)',
             "tuned-pure-model-gblame-parse-agrees"),
    # A trailing newline is not an extra result line.
    Mutation("org tail counts the trailing newline",
             "tuned-org-babel-async.el",
             r'(when (and (> end (point-min)) (eq (char-before end) ?\n))',
             "(when nil",
             "tuned-pure-model-org-tail-agrees"),
    # A row with a relative path must not enter the cache.
    Mutation("a covered line loses its menu column",
             "tuned-completion.el",
             r'(truncate-string-to-width text column 0 ?\s)',
             "(truncate-string-to-width text column)",
             "tuned-pure-model-compose-agrees"),
    Mutation("a continued line counts tab stops from the screen line",
             "tuned-completion.el",
             "(if (bolp) 0 (current-column))",
             "0",
             "tuned-pure-model-expand-agrees"),
    Mutation("worker accepts a relative path",
             "tuned-worker.el",
             "(file-name-absolute-p (nth 2 row))",
             "t",
             "tuned-pure-model-worker-row-agrees"),
    # A space is not a printable help key.
    Mutation("help shows a non-printable key",
             "tuned-help.el",
             "(and (integerp event) (<= 33 event 126))",
             "(and (integerp event) (<= 32 event 126))",
             "tuned-pure-model-help-printable-agrees"),
    Mutation("blame padding counts characters, not columns",
             "tuned-git-commands.el",
             "(max 0 (- width (string-width text)))",
             "(max 0 (- width (length text)))",
             "tuned-pure-model-gblame-pad-agrees"),
    Mutation("seeding overwrites a cached doc",
             "tuned-worker.el",
             "(not (gethash symbol cache))",
             "t",
             "tuned-pure-model-worker-seed-agrees"),
    Mutation("help lists a key twice",
             "tuned-help.el",
             "(gethash key seen)",
             "nil",
             "tuned-pure-model-help-collect-agrees"),
    Mutation("a hidden loader keeps its clock",
             "tuned-spinner.el",
             "(when shown (tuned-spinner-stop nil #'tuned-spinner--slot-draw))",
             "(ignore shown)",
             "tuned-pure-model-loader-agrees"),
    Mutation("the buffer name is cut shorter",
             "tuned-modeline.el",
             "(max 12 (/ width 2))",
             "(max 12 (/ width 3))",
             "tuned-pure-model-modeline-columns-agree"),
    Mutation("a newer run leaves the older one running",
             "tuned-async.el",
             "      (tuned-async-abort old))",
             "      (ignore old))",
             "tuned-pure-model-results-agree"),
    Mutation("an exited task is taken for finished",
             "tuned-async.el",
             "  (eq (tuned-async-status proc) 'running))",
             "  (process-live-p proc))",
             "tuned-pure-model-results-agree",
             alone=True),
    # A render during a write must name the queue again.
    Mutation("a refresh leaves the wrong label on a busy queue",
             "tuned-git-status.el",
             "(tuned-spinner-mode-line-label (tuned-git-status--queue-label))",
             "(ignore)",
             "tuned-pure-model-git-label-flow-agrees"),
    # Leaving a filled frame keeps the file visited in it.
    Mutation("leaving a filled frame drops the visited file",
             "tuned-panel.el",
             "(cond ((not (tuned-panel--tab-p buffer)) buffer)",
             "(cond (nil buffer)",
             "tuned-pure-model-panel-fill-agrees"),
    # A tag name that changed must be drawn.
    Mutation("the tagbar keeps the text of old tag names",
             "tuned-tagbar.el",
             "(list (substring-no-properties name)\n",
             "(list 0\n",
             "tuned-pure-model-tagbar-refresh-agrees"),
    # A saved buffer must be read again, however large.
    Mutation("a saved large buffer keeps its old tags",
             "tuned-tagbar.el",
             "(not (buffer-modified-p))",
             "nil",
             "tuned-pure-model-tagbar-index-agrees"),
    # Another tool must not take the only source window.
    Mutation("a tool stays in the only source window",
             "tuned-panel.el",
             "(tuned-panel-buffer-p (window-buffer window)))",
             "nil)",
             "tuned-pure-model-panel-settle-agrees"),
    # Moving in the GBlame window must lead.
    Mutation("the source ignores its blame window",
             "tuned-git-commands.el",
             "(blame-moved 'blame)",
             "(blame-moved nil)",
             "tuned-pure-model-gblame-leader-agrees"),
    # A commit's details reach its other lines.
    Mutation("blame lines lose their author and date",
             "tuned-git-commands.el",
             "(setcdr (cdr record) (list (nth 0 details) (nth 1 details)))",
             "(ignore details)",
             "tuned-pure-model-gblame-complete-agrees"),
    # A diff inserted later moves the sections after it.
    Mutation("a late diff leaves the later sections where they were",
             "tuned-git-status.el",
             "(tuned-git-status--shift start length)",
             "(ignore)",
             "tuned-pure-model-status-lazy-agrees"),
    # A deletion at the end of the buffer must mark the last line, not the one
    # after it.
    Mutation("a deletion at the end marks a line that is not there",
             "tuned-git-gutter.el",
             "(max 0 (min start (1- lines)))",
             "start",
             "tuned-pure-model-gutter-agrees"),
    # SPC g d aims at the unstaged diff, not the staged one.
    Mutation("the file diff goes to the staged changes first",
             "tuned-git-status.el",
             "(eq (plist-get section :status) 'unstaged)",
             "(eq (plist-get section :status) 'staged)",
             "tuned-pure-model-land-agrees"),
    # A deletion mark does not glue the change below it.
    Mutation("next-hunk skips the change after a deletion",
             "tuned-git-gutter.el",
             "(not (eq (overlay-get last 'tuned-git-gutter-kind) 'delete))",
             "t",
             "tuned-pure-model-next-hunk-agrees"),
    # An older run must not write into the new log.
    Mutation("an older run writes into the new log",
             "tuned-git-log.el",
             "(= run tuned-git-log--run)",
             "run",
             "tuned-pure-model-git-log-agrees"),
    # The half line at the end of a chunk must be kept for the next one.
    Mutation("a line cut by the pipe loses its first half",
             "tuned-git-log.el",
             "(cons (butlast parts) rest)",
             '(cons (butlast parts) "")',
             "tuned-pure-model-git-log-agrees"),
    # The log takes the bottom window, not one beside it.
    Mutation("the log opens beside the quickfix list",
             "tuned-git-log.el",
             "(slot . 0)",
             "(slot . 1)",
             "tuned-pure-model-git-log-place-agrees"),
    # A wait that is open must not be opened again.
    Mutation("a second edit opens a second wait",
             "tuned-perf-probes.el",
             "(not (assq buffer tuned-perf--gutter-waits))",
             "t",
             "tuned-pure-model-gutter-waits-agree"),
    # A slow buffer must arm the timer again.
    Mutation("a slow buffer is looked at early",
             "tuned-git-gutter.el",
             "(<= delay tuned-git-gutter--armed)",
             "t",
             "tuned-pure-model-gutter-timer-agrees"),
    # Each jump must ask for less indentation than the last hit.
    Mutation("a sibling is taken for an enclosing block",
             "tuned-context.el",
             "(setq bound (current-indentation))",
             "nil",
             "tuned-pure-model-context-agrees"),
    # A header is carried only past an edit below what it read.
    Mutation("a header outlives an edit it had read",
             "tuned-context.el",
             "((> beg (nth 2 kept))))",
             "((> beg 0)))",
             "tuned-pure-model-context-kept-agrees"),
    # What the window says of a `rw', a `simp' and an `omega'.
    Mutation("a negative term is written as a positive one",
             "tuned-lean-lens.el",
             '(concat (if (< (car term) 0) " - " " + ")',
             '(concat (if (< (car term) 0) " + " " + ")',
             "tuned-pure-model-lean-lens-linear"),
    Mutation("a step that changed no line shows nothing",
             "tuned-lean-lens.el",
             "(apply #'append (or new groups))))",
             "(apply #'append new)))",
             "tuned-pure-model-lean-lens-differing"),
    Mutation("a case keeps the facts it added",
             "tuned-lean-lens.el",
             """(setq facts (seq-take facts (cdr (car stack)))
          stack (cdr stack)))""",
             "(setq stack (cdr stack)))",
             "tuned-pure-model-lean-lens-omega"),
    Mutation("the words of Lean come before the steps of a rw",
             "tuned-lean-lens.el",
             "(_ (append stp sug '(after)))",
             "(_ (append sug stp '(after)))",
             "tuned-pure-model-lean-lens-layout-all"),
    Mutation("a name in another case is taken for a tool",
             "tuned-windows.el",
             "(case-fold-search nil)",
             "(case-fold-search t)",
             "tuned-pure-model-window-role-agrees"),
    Mutation("the loader of a blank window is off its middle row",
             "tuned-spinner.el",
             "(rows (/ (window-body-height window) 2))",
             "(rows (/ (window-body-height window) 3))",
             "tuned-pure-model-center-loader-agrees"),
    # A claim made with `deftheorem' must fail when its function is wrong.
    Mutation("the menu no longer wraps",
             "tuned-completion.el",
             "(mod (+ index delta) count)",
             "(+ index delta)",
             "theorem/tuned-completion-wrap-index-in-range",
             THEOREM),
    Mutation("the menu wraps to a negative index",
             "tuned-completion.el",
             "(mod (+ index delta) count)",
             "(% (+ index delta) count)",
             "theorem/tuned-completion-wrap-index-in-range",
             THEOREM),
    Mutation("the menu scrolls past the selected candidate",
             "tuned-completion.el",
             "(- index (/ rows 2))",
             "(- index rows)",
             "theorem/tuned-completion-window-shows-index",
             THEOREM),
    Mutation("the menu is higher than the room on its side",
             "tuned-completion.el",
             "(max 1 (min wanted (if above row below)))",
             "(max 1 wanted)",
             "theorem/tuned-completion-side-fits",
             THEOREM),
    Mutation("a tactic is marked past the end of its line",
             "tuned-lean-lens.el",
             "(max from (min (max 0 (- stop indent)) width))",
             "(max from (max 0 (- stop indent)))",
             "theorem/tuned-lean-lens-mark-is-in-the-line",
             THEOREM),
    Mutation("a shorter row of a table cuts the longer one",
             "tuned-markdown-math.el",
             "((null b) a)",
             "((null b) nil)",
             "theorem/tuned-markdown-math-merge-max-fits-both",
             THEOREM),
    Mutation("the mode line cuts the first letter off the branch",
             "tuned-modeline.el",
             "(substring head 16)",
             "(substring head 17)",
             "theorem/tuned-modeline-parse-head-names-the-branch",
             THEOREM),
    Mutation("an idle buffer that asked for it shows the loader",
             "tuned-lean.el",
             "(seq-filter (lambda (buffer) (member buffer busy)) requested)",
             "(seq-filter (lambda (buffer) (or buffer busy)) requested)",
             "theorem/tuned-lean-spinning-among-is-busy-and-asked",
             THEOREM),
    Mutation("a column starts inside the one before it",
             "tuned-markdown-math.el",
             "(setq at (+ at width (tuned-markdown-math--gap i))",
             "(setq at (+ at (tuned-markdown-math--gap i))",
             "theorem/tuned-markdown-math-starts-leave-room",
             THEOREM),
    Mutation("the search for a delimiter runs past the end",
             "tuned-markdown-math.el",
             "(<= (+ i (length close)) length)",
             "(<= i length)",
             "theorem/tuned-markdown-math-find-is-a-match",
             THEOREM),
]


def copy_lisp(root):
    """Copy to ROOT the sources the tests load: lisp/ and what lies beside it."""
    (root / "lisp").mkdir()
    for source in (REPO / "lisp").glob("*.el"):
        shutil.copy(source, root / "lisp")
    # tuned-core, which tuned-home loads, reads the version beside lisp/.
    shutil.copy(REPO / "VERSION", root)
    # The Lean programs that write the tables are found beside lisp/.
    shutil.copytree(REPO / "scripts", root / "scripts")


def run_test(root, suite, test=None):
    """Run TEST of SUITE, or all of it, on the Lisp in ROOT."""
    selector = f'"^{test}$"' if test else "t"
    return subprocess.run(
        [EMACS, "-Q", "--batch",
         "-L", str(root / "lisp"), "-L", str(REPO / "tests"),
         "-l", str(REPO / "tests" / suite),
         "--eval", f"(ert-run-tests-batch-and-exit {selector})"],
        env={**os.environ, "TUNED_REQUIRE_LEAN": "1"},
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
        text=True, encoding="utf-8", errors="replace", check=False)


def check_baseline(suite):
    """Return a problem unless SUITE passes on the unmutated copy."""
    with tempfile.TemporaryDirectory(prefix="tuned-mutation.") as tmp:
        root = Path(tmp)
        copy_lisp(root)
        result = run_test(root, suite)
    if result.returncode:
        return f"baseline failed: {suite}\n{result.stdout}"
    return None


def check_mutation(mutation):
    """Return a problem unless MUTATION makes its test fail."""
    with tempfile.TemporaryDirectory(prefix="tuned-mutation.") as tmp:
        root = Path(tmp)
        copy_lisp(root)
        path = root / "lisp" / mutation.file
        text = path.read_text(encoding="utf-8")
        if mutation.old not in text:
            return (f"mutation site not found in {mutation.file}: "
                    f"{mutation.breaks}")
        path.write_text(text.replace(mutation.old, mutation.new, 1),
                        encoding="utf-8")
        result = run_test(root, mutation.suite, mutation.test)
    if result.returncode == 0:
        return f"mutation survived: {mutation.breaks}\n{result.stdout}"
    # A load error or a misspelt name also fails: ask for this test's failure.
    if not any("FAILED" in line and f" {mutation.test} " in line
               for line in result.stdout.splitlines()):
        return (f"{mutation.test} did not fail: {mutation.breaks}\n"
                f"{result.stdout}")
    return None


def report(mutation, problem, problems):
    """Say that MUTATION was caught, or add its PROBLEM to PROBLEMS."""
    if problem:
        problems.append(problem)
    else:
        print(f"caught: {mutation.breaks}", flush=True)


def main():
    problems = []
    with ThreadPoolExecutor(JOBS) as pool:
        # An unmutated copy must pass, otherwise the check proves nothing.
        baselines = pool.map(check_baseline, (PURE, QUEUE, THEOREM))
        together = [m for m in MUTATIONS if not m.alone]
        for mutation, problem in zip(
                together, pool.map(check_mutation, together)):
            report(mutation, problem, problems)
        problems += filter(None, baselines)
    for mutation in MUTATIONS:
        if mutation.alone:
            report(mutation, check_mutation(mutation), problems)
    if problems:
        sys.exit("\n".join(problems))
    print(f"all {len(MUTATIONS)} mutations caught")


if __name__ == "__main__":
    main()
