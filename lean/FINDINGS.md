# Findings from the Lean 4 models

This file records what the models proved, with the theorem that pins each
boundary down.  Module paths are relative to `lean/`.

## 1. `tuned-jobs--truncate` exceeds a zero width

`Tuned.TextWidth.truncate_zero_violates_bound`:

```lean
theorem truncate_zero_violates_bound :
    ¬ (truncate ['a', 'b', 'c'] 0).length ≤ 0
```

The Lisp was

```elisp
(concat (truncate-string-to-width text (max 0 (1- width))) "…")
```

For `width = 0` (or any negative width), `(max 0 (1- width))` is 0, so the
result is `"…"`: one column, while the docstring promises "cut to WIDTH
columns".  `(string-width (tuned-jobs--truncate "abcdef" 0))` is 1 in Emacs.

The current callers use widths 38, 82 and similar, so this is a latent
boundary rather than a user-visible bug.  It is fixed in
`lisp/tuned-jobs.el`: a non-positive width now returns `""`, and the ERT test
`tuned-jobs-truncate-keeps-the-width` covers 0 and a negative width.

The Lean model also proves the positive-width contract:
`truncate_length_le` and `truncate_long_length`, plus the `max target 1`
bound `truncate_length_le_max`.

## 2. `:limit` counts ticks, not frames

`Tuned.Spinner.limit_draws_one_more_than_the_docstring`:

```lean
theorem limit_draws_one_more_than_the_docstring (limit : Nat) :
    ((State.start 3 (some limit)).draws limit).length = limit + 1
```

`tuned-spinner-start` draws the initial frame before starting the timer, and
`tuned-spinner-tick` stops only when `(1+ ticks) > limit`.  Therefore
`:limit L` draws `L + 1` frames and stops on tick `L + 1`.  The ERT test
already encodes this ("The limit stops the loader on the next tick"), so the
behavior is intentional; only the docstring said "stop after this many
frames".  The docstring now says "stop after this many ticks" and spells out
`:limit 0` and `:limit 1`.

The exact boundaries are also proved:

* `limit_zero_draws_one_frame` — `:limit 0` still shows the initial frame;
* `limit_one_draws_two_frames` — `:limit 1` draws frames 0 and 1;
* `run_limit_stops_at` — running after `n` ticks is exactly `n ≤ limit`;
* `run_limit_stopped_after` — every later tick is stopped.

## 3. The empty-frame guard is correct

An early suspicion was that an empty vector could bypass
`(unless frames ...)` because an empty vector is truthy in Emacs Lisp.  The
sound version of that model is `Tuned.Spinner`'s `FrameInput`: the frames are
first passed through `mapcar`, which accepts lists, vectors and strings and
returns a list, so `[]`, `[]` (vector) and `""` all become `nil` before the
guard.  The module proves `empty_list_is_rejected`, `empty_vector_is_rejected`
and `empty_string_is_rejected`; **this is not a bug**.

## 4. No bug found in the other boundaries

The models also cover, without finding a counterexample:

* the mode-line slot never narrows, and every frame is padded to the widest
  frame (`Tuned.SpinnerModeLine.slot_never_narrows`,
  `padded_frame_width`);
* the mode-line loader is visible for at least
  `tuned-spinner-min-duration`, with the exact `left = 0` boundary
  (`Tuned.SpinnerTiming.hideAt_eq_max`, `stop_at_deadline`,
  `stop_one_before_deadline`);
* the trace ring keeps exactly `min(total, capacity)` events, oldest first,
  and the write index is always a valid slot (`Tuned.RingBuffer.events_length`,
  `advanceN_from_zero`, `nextIndex_lt`);
* the async fallback chain calls `on-done` exactly once and never invokes
  more thunks than it was given (`Tuned.AsyncAttempts.finishCount_eq_one`,
  `attemptsTried_le_length`);
* the async queue runs FIFO, never starts two jobs at once, drains only when
  empty, and drains at most once (`Tuned.AsyncQueue.served_is_prefix`,
  `drained_queue_is_empty`, `drain_count_at_most_once`,
  `clear_is_terminal`);
* completion/panel wrapping stays in range for negative deltas and wraps at
  both ends (`Tuned.WrapIndex.wrap_bounds`, `previous_from_zero`,
  `next_from_last`);
* the Dired preview clip never exceeds its line limit and only touches the
  last kept line (`Tuned.DiredPreview.clip_length_le`,
  `clip_keeps_prefix`, `clip_last_line_has_ellipsis`);
* the org-indent cache always returns the pure wrap string, including the
  >= 160 bypass and repeated inserts (`Tuned.OrgIndent.wrapEntry_correct`,
  `fold_wrapEntry_correct`);
* the git-show split loses no line and each hunk starts with `@@`
  (`Tuned.GitShow.splitDiff_partition`,
  `splitDiff_hunk_starts_with_hunk`).
