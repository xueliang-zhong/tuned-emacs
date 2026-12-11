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
