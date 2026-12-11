# Lean 4 models of `tuned-emacs`

This directory contains Lean 4 proofs about the pure parts of the Emacs
Lisp features in `../lisp/`.  The proofs are not a re-implementation used at
runtime: they are small, executable models of the algorithms, connected to
the Lisp by the function names in the module headers and in the table below.

## Build

```sh
cd lean
lake build
```

The project uses Lean 4.36 (`lean/lean-toolchain`) and has no external
dependencies.

## Modules

| Module | Lisp feature | What is proved |
| --- | --- | --- |
| `Tuned.Spinner` | `tuned-spinner-start/tick`, `tuned-spinner.el` | The frame index is always in bounds; no-limit animation is modular and periodic; the exact stop tick of `:limit`; the initial frame of `:limit 0`; `mapcar` normalizes every empty frame input so the start guard rejects it. |
| `Tuned.SpinnerTiming` | `tuned-spinner-mode-line-start/stop` | Show and hide delays; the `left = 0` boundary; visibility is never shorter than `tuned-spinner-min-duration`; hide time is `max now deadline`. |
| `Tuned.SpinnerModeLine` | `tuned-spinner--slot-draw`, `--pad-frame` | The label area never shrinks across labels; padding makes every frame the width of the widest frame; `%` escaping produces only `%%` pairs. |
| `Tuned.RingBuffer` | `tuned-perf--record`, `--events`, `--dropped` | Capacity is never exceeded; event count is `min(total, capacity)`; the oldest-first order; the write index stays in `[0, capacity)`; the index after `n` writes is `n % capacity`; overwrite count. |
| `Tuned.AsyncAttempts` | `tuned-async-attempts` | First zero exit short-circuits, non-zero exits and failed starts fall through, the last attempt always finishes, `on-done` runs exactly once (including no thunks), and at most one attempt is invoked per offered thunk. |
| `Tuned.AsyncQueue` | `tuned-async--queue-start/push/clear` | FIFO service order (`served` is a prefix of the enqueue order); no duplicate service with distinct jobs; at most one running job; a drain only when empty; at most one drain; a cleared queue has nothing left to start. |
| `Tuned.TextWidth` | `tuned-jobs--truncate`, `tuned-completion--pad-right`, `tuned-gblame--pad` | A positive target is respected; the zero-width counterexample; padding never truncates and is a lower bound; the original text is a prefix. |
| `Tuned.WrapIndex` | `tuned-completion--move`, `tuned-panel--step` | The wrapped index is in `[0, count)`; previous/next wrap boundaries; repeated moves compose; one-element and full-turn boundaries. |
| `Tuned.DiredPreview` | `tuned-dired-preview--clip` | At most `limit` lines survive; short text is unchanged; long text keeps exactly `limit` lines; only the last kept line gets the ellipsis; the first `limit - 1` lines are untouched. |
| `Tuned.OrgIndent` | `tuned-org-indent--text-wrap` | A cache hit equals the pure wrap; a miss inserts the pure wrap and preserves the cache invariant; the `>= 160` bypass is still pure; a sequence of inserts preserves the invariant. |
| `Tuned.GitShow` | `tuned-git-show--split-diff` | The header and hunks partition the input; the header has no `@@` line; every hunk group is non-empty and starts with an `@@` line. |
| `Tuned.JobsAge` | `tuned-jobs--format-age` | The unit switch of a task's age: the old rule printed `60.0s` and `60m` one unit early (both pinned by theorems); the rule now switches at 59.95 s and 3570 s, seconds stay below 60.0, minutes stay in 1..59, hours start at 1.0, and the rest is unchanged. |
| `Tuned.GitPorcelain` | `tuned-git-core-entries`, `tuned-git-core-subject` | The old-path record of a rename never contributes, even when it looks like `?? a`; one record adds at most two entries; `UU` is listed in both sections; ignored files add nothing; the old `--oneline --decorate` line cannot be parsed back (two different commits print the same line, pinned by a theorem), so the status view reads a tab-separated format whose parser provably returns what was written, `(WIP)` subjects included. |
| `Tuned.DiredProbe` | `tuned-dired--probe` | The probe accepts exactly the folders of at most `max` entries (`.` and `..` accounted for), refuses `max + 1`, accepts an empty folder, accepts nothing at `max = 0`, and reads at most `max + 3` names. |
| `Tuned.DiredBinary` | `tuned-dired-preview--binary-text-p` | "Binary" is exactly "more than one control character in twenty": the floor in `total / 20` loses nothing, stopping the count early does not change the verdict, and exactly 5 % is still text. |
| `Tuned.GitDiffPath` | `tuned-git-show--diff-path` | Every non-empty path round-trips through `a/X b/X`, spaces and `b/` included; what is returned is always the path named twice; differing names and the empty path give none. |
| `Tuned.CompletionWindow` | `tuned-completion--show` | Every drawn row is a candidate; the selected candidate is always drawn; a list that fits starts at row 0; the first and the last candidate are at the top and bottom; the window moves by at most one row per step. |
| `Tuned.FetchJobs` | `tuned-fetch--run` | The rounds cover every job; the old launch guard started nothing at a limit of 0 (budget `count + 1` timeouts); the new guard starts the first job for every setting and never runs more than `max 1 jobs`. |
| `Tuned.OrgIndentRuns` | `tuned-org-indent-add-properties` | The runs of equal line pairs expand back to exactly the lines (none lost, duplicated or reordered); no run is empty; never more calls than lines; two slices flushed at their boundary cover the same lines as one pass. |
| `Tuned.SpellLocate` | `tuned-spell--locate-words` | A found position is in range and the word is really there; the next search starts after the match; the old plain-text fallback found `foo` inside an earlier `snafoo` instead of in `foo-bar` (pinned by a theorem); the rule now tries the symbol, then the word, then plain text, and keeps every symbol match the old rule found. |
| `Tuned.LookupClean` | `tuned-lookup--clean`, `tuned-lookup--trim-tail` | The old trailing-punctuation regexp cut `g++` to `g` and `gtk+` to `gtk`; the new trim keeps a run of `+` that follows a word character, drops a stray one after a space, is the old trim whenever the text has no `+`, never touches the inside of a topic (the result is a prefix) and is idempotent. |
| `Tuned.DoctorVersion` | `tuned-doctor--version-string` | An empty VERSION file passed the check with a blank version (`or` keeps `""`); the new rule reads it as `unknown`, never returns an empty version, and agrees with the old one whenever that gave a real version. |
| `Tuned.TagbarFlatten` | `tuned-tagbar--flatten-imenu` | The old flattening appended a section to a list that is reversed at the end, so `A`, `x y`, `B` came out as `y x A B` and two sections came out fully reversed (both pinned by theorems); it was right only without sections and lost no tag. The new one returns the tags in index order at every depth (`new_is_in_order`). |
| `Tuned.IvyOrderless` | `tuned-ivy-orderless-re-builder` | The ivy adapter keeps only the regexps of a compiled pattern, so orderless's `!` (a predicate) vanished: `"foo !bar"` accepted `foo-bar` (pinned). The wrapper compiles the word without the bang and emits ivy's negative matcher, so `!` works at either end, a lone `!` adds nothing, and plain words are unchanged; permuting the words cannot change the answer, while `ivy--regex-plus` did not match out of order. |

## Modeling notes

* Strings are `List Char`.  `string-width` is modelled as one column per
  character where a width is needed; this is enough for the truncation upper
  bound, and the zero-width counterexample is exact.
* Sessions, buffers, processes and timers are abstracted away.  The models
  keep the state that changes the answer: frame count, tick count, queue
  lists, ring capacity, cache key, and so on.
* A few Lean arithmetic operations are total where Emacs Lisp signals:
  `Nat`/`Int` `% 0` does not divide by zero.  The relevant callers guard the
  zero case; the module headers say where that matters.

## Findings

See `FINDINGS.md` for the boundaries the proofs exposed, including the
zero-width truncation bug and the `:limit` documentation mismatch.
