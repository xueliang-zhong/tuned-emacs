# Findings from the Lean 4 models

This file records what the models proved, with the theorem that pins each
boundary down.  Module paths are relative to `lean/`.

## 1. `tuned-jobs--truncate` exceeds a zero width

`Tuned.TextWidth.old_truncate_zero_violates_bound`:

```lean
theorem old_truncate_zero_violates_bound :
    ¬ textWidth (oldTruncate ['a', 'b', 'c'] 0) ≤ 0
```

The old Lisp was

```elisp
(concat (truncate-string-to-width text (max 0 (1- width))) "…")
```

For `width = 0` (or any negative width), `(max 0 (1- width))` is 0, so the
result is `"…"`: one column, while the docstring promises "cut to WIDTH
columns".  `(string-width (tuned-jobs--truncate "abcdef" 0))` was 1 in Emacs.

The current callers use widths 38, 82 and similar, so this is a latent
boundary rather than a user-visible bug.  It is fixed in
`lisp/tuned-jobs.el`: a non-positive width now returns `""`, and the ERT test
`tuned-jobs-truncate-keeps-the-width` covers 0 and a negative width.  The
model's fixed version is `truncate`, with `truncate_zero_empty` and the
positive-width bound `truncate_width_le`.

The model counts display width, not `length`: `charWidth` gives CJK
characters two columns.  The exact “cut to `target` columns” rule is therefore
only proved for narrow text (`truncate_narrow_long_width`).  It is false in
general: `(tuned-jobs--truncate "中文中文中文" 6)` is `"中文…"`, 5 columns, and
`truncate_cjk_six_width` proves the same for the model.  The “at most
`target` columns” bound holds for all text.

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
* the async queue runs FIFO, never has two live processes for one key, and a
  push during a polite stop waits for the old process
  (`Tuned.AsyncQueue.served_sublist`, `at_most_one_live_process`,
  `start_impossible_while_stopping`, `no_drain_twice`); the synchronous
  reference queue observes the same order (`ref_observation`);
* completion/panel wrapping stays in range for negative deltas and wraps at
  both ends (`Tuned.WrapIndex.wrap_bounds`, `previous_from_zero`,
  `next_from_last`);
* the Dired preview clip never exceeds its line limit and only touches the
  last kept line (now proved in `lisp/tuned-dired.el`:
  `clip-lines-length`, `clip-lines-keeps-prefix`, `clip-lines-examples`);
* the org-indent cache always returns the pure wrap string, including the
  >= 160 bypass and repeated inserts (`Tuned.OrgIndent.wrapEntry_correct`,
  `fold_wrapEntry_correct`);
* the git-show split loses no line and each hunk starts with `@@`
  (`Tuned.GitShow.splitDiff_partition`,
  `splitDiff_hunk_starts_with_hunk`).

## 5. The age column prints a number one unit too big

`Tuned.JobsAge.old_shows_sixty_seconds` and `old_shows_sixty_minutes`:

```lean
theorem old_shows_sixty_seconds : ageShown 59950 = .seconds 600
theorem old_shows_sixty_minutes : ageShown 3570000 = .minutes 60
```

`tuned-jobs--age-string` chose the unit with the exact age (`< 60`,
`< 3600`) but printed the rounded number, so an age from 59.95 s to 59.999 s
showed `60.0s` and one from 3570 s to 3599.999 s showed `60m`, where `1m` and
`1.0h` were meant.  `old_sixty_seconds_range` and `old_sixty_minutes_range`
give the whole windows.  Cosmetic, and fixed in `lisp/tuned-jobs.el`: the unit
now changes at 59.95 s and 3570 s (`tuned-jobs--format-age`).  The new rule is
proved to keep seconds below 60.0, minutes in 1..59 and hours from 1.0
(`fixed_seconds_below_sixty`, `fixed_minutes_in_range`,
`fixed_hours_at_least_one`) and to agree with the old one outside the two
windows (`fixed_agrees_outside_the_windows`).  The ERT test
`tuned-jobs-age-switches-unit-where-rounding-carries` covers it.

## 6. A subject that starts with `(WIP)` loses it

`Tuned.GitPorcelain.old_subject_loses_a_leading_parenthesis`:

```lean
theorem old_subject_loses_a_leading_parenthesis :
    subject "abc1 (WIP) fix".toList = "fix".toList
```

`tuned-git-core-subject` skipped an optional `(refs) ` group with
`([^)]*) `, which cannot tell the decoration of a commit from a subject that
starts with a parenthesised word.  The newest commit is HEAD, whose
decoration always starts with `(HEAD`, so a decorated line is read right
(`old_subject_with_decoration`); a line without a decoration (decorations
filtered by `log.excludeDecoration`, say) lost its first word.  The regexp now
requires `(HEAD`, which `fixed_subject_without_decoration`,
`fixed_subject_with_decoration`, `fixed_subject_detached` and
`fixed_subject_plain` pin down.  Latent rather than visible, fixed in
`lisp/tuned-git-core.el`, ERT test `tuned-git-core-subject-keeps-a-leading-parenthesis`.
This fix was a heuristic and is replaced by the delimited format of section 13.

## 7. A job limit of 0 made the package fetch wait out its whole deadline

`Tuned.FetchJobs.old_guard_blocks_at_zero` and `old_budget_at_zero`:

```lean
theorem old_guard_blocks_at_zero (running queued : Nat) :
    mayStart 0 running queued = false
theorem old_budget_at_zero (count : Nat) : budget count 0 = count + 1
```

`tuned-fetch--run` computed its deadline from `(max 1 tuned-fetch-max-jobs)`
but started a job only while `running < tuned-fetch-max-jobs`.  With the
variable set to 0 (or below) no job ever started and the install waited
`count + 1` timeouts, over three hours for 90 packages at the default 120 s.
The guard now uses `(max 1 ...)` too (`new_guard_starts_first_job`,
`new_guard_bounded`, `guards_agree` for every sensible setting).  The ERT test
`tuned-fetch-run-with-no-job-limit-still-runs` fails on the old code after the
full 15 s deadline and passes now in milliseconds.  The variable is a plain
`defvar`, so this needs a user to set it; still a hang by configuration.

## 8. New models that found no bug

* `Tuned.DiredProbe`: the in-process listing is chosen for exactly the folders
  of at most `max` entries, with no off-by-one for `.` and `..`
  (`accepts_iff`, `full_folder_accepted`, `one_over_refused`,
  `empty_folder_accepted`), and a limit of 0 disables it
  (`zero_limit_accepts_nothing`).
* `Tuned.DiredBinary`: a NUL byte is binary (`nul_is_binary`), and otherwise
  "more than one control character in twenty" is exactly `total < 20 * found`
  (`binary_iff_more_than_five_percent`); exactly five percent is text
  (`exactly_five_percent_is_text`) and the early stop of the count does not
  change the verdict (`early_stop_is_sound`).  `binary_text_iff` is the whole
  predicate, NUL clause included.
* `Tuned.GitDiffPath` (now proved in `lisp/tuned-git-show.el`):
  `diff-path-header-roundtrip` proves every non-empty path round trips,
  spaces and `b/` included, and `diff-path-header-sound` that the result is
  always the path named twice.
* `Tuned.CompletionWindow`: the selected candidate is always among the drawn
  rows, every drawn row exists, and the window moves by at most one row
  (`selected_is_drawn`, `rows_in_range`, `scroll_step_at_most_one`).
* `Tuned.OrgIndentRuns`: the run grouping of `tuned-org-indent` covers every
  line exactly once with no empty range and at most as many calls as lines,
  also across an interrupt and resume (`runs_expand`, `runs_nonempty`,
  `runs_length_le`, `slices_cover`).
* `Tuned.GitPorcelain` also proves `rename_ignores_old_path` (an old path
  that looks like `?? a` adds nothing) and `entries_bounded`.  One observation
  that is not changed: a conflicted file (`UU`) is listed in both the staged
  and the unstaged section (`unmerged_is_listed_twice`).

## 9. A misspelled word is located inside another word

`Tuned.SpellLocate.old_rule_picks_a_substring_of_another_word`:

```lean
theorem old_rule_picks_a_substring_of_another_word :
    locateOld "snafoo foo-bar".toList "foo".toList 0 14 = some 3
theorem fixed_rule_finds_the_word :
    locateFixed "snafoo foo-bar".toList "foo".toList 0 14 = some 7
```

`tuned-spell--locate-words` looked for each word as a whole symbol and, when
that failed, as plain text.  The plain search was written for words of
punctuation only, but it runs for every word the first search misses.  In a
Lisp buffer `-` is part of a symbol, so the checker's `foo` from `foo-bar` is
not a whole symbol, and the plain search found `foo` inside the earlier
`snafoo`: the entry points at the wrong place and the next word is searched
from there.  The search now tries the whole word (`\<foo\>`) between the two
(`fixed_rule_finds_the_word`), keeps the plain search for punctuation
(`fixed_rule_keeps_the_plain_search`), and never changes what the symbol search
found (`fixed_keeps_symbol_matches`).  `search_sound` and `next_start_is_after`
prove a found position is in range, really holds the word, and that positions
advance.  The ERT test
`tuned-spell-locate-finds-the-word-not-a-substring-of-another` fails on the old
code.

A second, plain defect was found while reading the same function, with no
model needed: `(line-number-at-pos pos)` counts from the start of a narrowing,
so a narrowed buffer listed `file:2:` for its fourth line.  It now passes
ABSOLUTE.  The ERT test `tuned-spell-locate-reports-the-lines-of-a-narrowed-buffer`
fails on the old code.

## 10. `g++` is looked up as `g`

`Tuned.LookupClean.old_cuts_gplusplus`:

```lean
theorem old_cuts_gplusplus : trimOld "g++".toList = "g".toList
theorem new_keeps_gplusplus : trimNew "g++".toList = "g++".toList
```

The topic characters of `tuned-lookup` include `+`, so that `g++`, `c++filt`
and `gtk+` can be looked up, but `tuned-lookup--clean` then removed every
trailing character that is not a letter, digit or `_`: the `+` of `g++` went
with the sentence punctuation, and the man page asked for was `g`.  A `+` in
the middle (`c++filt`) survived, which hid it.  `tuned-lookup--trim-tail` keeps
a run of `+` that follows a word character (`new_keeps_gtkplus_before_a_dot`,
`new_keeps_plus_before_a_comma`), drops one after a space
(`new_drops_a_stray_plus`), and is the old trim whenever the text has no `+`
(`new_agrees_without_plus`).  It only removes a tail
(`trimNew_is_a_prefix`) and trimming twice is trimming once
(`trimNew_idempotent`).  ERT tests `tuned-lookup-clean-keeps-a-plus-that-ends-a-name`
and `tuned-lookup-word-at-point-keeps-gplusplus` fail on the old code.

## 11. An empty VERSION file passes the doctor

`Tuned.DoctorVersion.old_passes_with_a_blank_version`:

```lean
theorem old_passes_with_a_blank_version :
    passes (versionOld none (some [])) = true ∧ versionOld none (some []) = []
```

`tuned-doctor--version-string` is an `or` whose second branch gives the
trimmed text of the VERSION file, and the empty string is not nil: an empty or
blank file gave `""`, which is not `"unknown"`, so `tuned-doctor--check-version`
reported `ok` with a blank version.  The version is now `unknown` when it is
empty (`new_fails_on_an_empty_file`, `new_is_never_empty`) and unchanged
otherwise (`new_agrees_when_not_empty`).  The new
`tests/tuned-doctor-tests.el` covers an empty, a blank and a missing file, and
fails on the old code.

## 12. The tagbar lists a section's tags backwards

`Tuned.TagbarFlatten.old_puts_a_section_first_and_backwards` and
`old_reverses_two_sections`:

```lean
theorem old_puts_a_section_first_and_backwards :
    oldFlat [.tag 1, .section 0 [.tag 2, .tag 3], .tag 4] = [3, 2, 1, 4]
theorem old_reverses_two_sections :
    oldFlat [.section 0 [.tag 1, .tag 2], .section 1 [.tag 3, .tag 4]] = [4, 3, 2, 1]
```

`tuned-tagbar--flatten-imenu` builds its list newest first with `push` and
ends with `nreverse`.  A section was added with `append`, in index order, to
that reversed list, so the final `nreverse` turned the section around and put
it ahead of the tags before it.  An index of only sections (what most modes
give: `Variables`, `Functions`, ...) came out entirely reversed, and nothing
sorts it afterwards: `tuned-tagbar--grouped` keeps the order it is given.  The
old rule was right without sections (`old_is_right_without_sections`), which
is why it went unnoticed, and it lost no tag (`old_loses_no_tag`).  The test
`tuned-tagbar-imenu-items-come-from-the-index` only checked that names were
present.

The section's tags are now pushed one by one, and `new_is_in_order` proves the
result is the index read left to right with sections opened in place, at every
depth.  The ERT test `tuned-tagbar-flatten-keeps-the-order-of-the-index`
covers plain, mixed, two-section and nested indexes and fails on the old code.

## 13. The recent-commits list cuts a subject that starts with `(...)`

`Tuned.GitPorcelain.old_format_is_ambiguous`:

```lean
theorem old_format_is_ambiguous :
    renderOld "abc1".toList "WIP".toList "fix".toList =
        renderOld "abc1".toList [] "(WIP) fix".toList ∧ ...
```

Section 6 fixed the subject of the *newest* commit with a rule that only a
`(HEAD` decoration is skipped.  Reading `tuned-git-show-insert-commit`, which
draws every line of the "Recent commits" list, showed the same regexp with no
such rule: the other nine commits have no HEAD, and a subject like `(WIP) fix`
was drawn as a *ref* named `WIP` followed by `fix`, parentheses gone.  The
theorem shows why no regexp can be right: a commit with the ref `WIP` and the
subject `fix` and a commit with no refs and the subject `(WIP) fix` print the
same `--oneline --decorate` line.

The status view now asks git for `--format=%h%x09%D%x09%s` (hash, ref names,
subject, separated by tabs; `tuned-git-core-log-format`), and
`tuned-git-core-log-fields` reads it.  `fields_round_trip` proves that any hex
hash, any refs without a tab and any subject (a tab in the subject is fine)
read back exactly, and `wip_subject_is_a_subject`, `refs_and_wip_subject`,
`subject_may_hold_tabs` pin the cases.  `tuned-git-core-subject` and
`tuned-git-show-insert-commit` both use it.  ERT tests:
`tuned-git-core-log-fields-are-unambiguous`,
`tuned-git-core-log-format-reads-a-real-log` (runs real `git log`) and
`tuned-git-show-keeps-a-parenthesis-that-starts-a-subject`.

## 14. A `!` in an ivy query matched everything

`Tuned.IvyOrderless.old_accepts_the_excluded_word`:

```lean
theorem old_accepts_the_excluded_word :
    satisfies (compileOld ["foo", "!bar"]) "foo-bar" = true
```

`orderless-ivy-re-builder` is
`(mapcar (lambda (x) (cons x t)) (cdr (orderless-compile str)))`.  orderless
1.8's `!` dispatcher is `orderless-not`, which returns a *predicate*, and the
adapter keeps only the regexps: `!bar` compiled to nothing, so `"foo !bar"`
accepted `"foo-bar"`.  The old `ivy--regex-plus` did negate with `!`, so this
would have been a regression hidden by the adapter's silence.

The wrapper compiles a word without its `!` and emits ivy's negative matcher,
`(RE . nil)`.  `ivy--re-filter` applies it to a whole candidate and
`swiper-isearch` applies it to one line, so the negation works in both.
`orderless-without-literal` was the first attempt, but its regexp is anchored
to the whole string (`\`` ... `\'`), so it can never match a line of a swiper
buffer; the model and the ERT test pin the negative-matcher shape instead.
`new_rejects_the_excluded_word` and `new_keeps_the_others` pin the two
outcomes, and `new_negation_is_literal` proves the negated condition is exactly
"the candidate does not contain the word".

A lone `!` adds no condition (`lone_bang_adds_no_condition`), a trailing `!`
negates as well (`suffix_bang_also_negates`), and without a bang the wrapper
and the raw adapter agree (`new_agrees_on_plain_words`).  An escaped space
stays inside one word, as orderless splits it, so `"foo\ bar"` matches the
literal `"foo bar"` (ERT test `tuned-ivy-a-backslash-quotes-a-space`).

The same change moved the lists from `ivy--regex-plus` to orderless.  The old
comment claimed the words matched in any order, but `ivy--regex-plus` joins
them with `.*`: `regex_plus_rejects_out_of_order` proves `"fo ba"` did not find
`"bar-foo"`.  `new_order_independent` proves that permuting the words cannot
change the answer now.

ERT: `tests/tuned-ivy-tests.el` covers the builder, the negations, the
dispatchers, the highlighting and the swiper line filter.  The suite is run by
`emacs -Q`, so it activates the profile's `elpa-MAJOR.MINOR` directory first.

## 15. A push during a polite stop started a second process

`Tuned.AsyncQueue.start_impossible_while_stopping` and
`push_after_polite_clear_waits`:

```lean
theorem start_impossible_while_stopping {s s' : State α} {j : α}
    (hstopping : s.stopping = some j) (h : Step .start s s') : False
```

A polite clear (`tuned-async-queue-clear KEY t`) removes the queue entry at
once, so `tuned-async--queue-busy-p` still reports the key busy through
`tuned-async--queue-stopping`, but `tuned-async-queue-push` did not consult
that list: it recreated the entry and `tuned-async--queue-start` started the
new job while the old process was still alive.  The window is small but real;
it is exactly the state in which a `git` command has been asked to stop but
has not removed its `index.lock` yet.  The failure is independent of the
Emacs version: the code path did not check the stopping state (reported on
29.3, reproduced on 31.1 with a child that ignores `SIGTERM`, so the stopping
window stays open; a plain `sleep` exits before the next form, which hides the
race).

The old model could not see it: it had no `stopping` state, `enqueue` was a
pure function outside `Step`, and `start_requires_idle` concluded the
tautology `running = none ∨ ∃ j, running = some j`.  The model now has:

* `waiting`, `running`, `stopping`, `completed`, `dropped`, `enqueued` and
  the `entry` flag;
* `Step` with `push`, `start`, `complete`, `drain`, `clear`, `clearPolite`
  and `stop`, so enqueue and the stopping path take part in every proof;
* `at_most_one_live_process`: `running` and `stopping` are never both set, so
  one key has at most one live process;
* `start_requires_idle`: a start requires **both** slots empty, and
  `start_impossible_while_stopping` says no start transition exists during a
  polite stop;
* `push_after_polite_clear_waits`: a push in that window is queued, not
  started;
* `no_drain_twice`: a drain removes the entry, so a second drain needs a new
  push.  The old `drain_count_at_most_once` put `drained = 0` in the premise;
  the new statement has no such premise.
* `stop` and `clearPolite` do not take the idle slot (`running = none` /
  `stopping = none`) as a transition premise.  `WF` includes `Exclusive`
  (`running = none ∨ stopping = none`), and the proofs derive the slot from
  it, so the safety property is not assumed where it is used.

The Lisp fix is in `lisp/tuned-async.el`: `tuned-async--queue-start` refuses
to start while `(assoc key tuned-async--queue-stopping)` is non-nil, and the
polite clear's finally handler removes the stopping entry and calls
`tuned-async--queue-request-start`, so a job queued during the stop runs after
the old process is gone.  ERT test
`tuned-async-queue-push-waits-for-a-polite-stop` keeps the stopping window
open with a stubbed interrupt and checks both halves (the new job does not
start; it starts once the old process goes).

### The mutation check

`Tuned.AsyncQueue.blind_breaks_the_bound` is the counterexample for a model
with the guard removed:

```lean
theorem blind_breaks_the_bound :
    ¬ (∀ s : State Nat, BlindReachable s → s.live.length ≤ 1)
```

`BlindStep` is `Step` without the `stopping = none` premise on `start`; its
trace starts job 1, politely clears it, pushes job 2 and starts it anyway.
The resulting state has `running = some 2` and `stopping = some 1`.  This is
the check that the theorem is not vacuous: deleting the guard makes it fail.

### The reference queue (class 5)

`Tuned.AsyncQueue.ref_observation` compares the async state with a plain
synchronous FIFO queue: the non-dropped enqueue order is exactly
`served ++ waiting`, `start_matches_reference` says a start is the reference
start, and `clear_matches_reference` / `polite_clear_matches_reference` say a
clear only drops the waiting suffix.  `push_matches_reference` is the
reference push; `complete_matches_reference`, `stop_matches_reference` and
`drain_matches_reference` show that completion, stopping and draining are
stutters, so the process, timer and stopping machinery does not change what
the synchronous queue would have done.

### Differential check

`tests/tuned-async-queue-model-tests.el` runs the same 60 random operation
traces plus handwritten stop/sync cases through `lake exe async-queue-check`
and through the real `tuned-async` queue, and compares the started order, the
waiting order, the running and stopping jobs, the busy flag and the drain
count.  `lake build`
and this test run in `.github/workflows/tuned-lean.yml`, so a Lisp change that
moves away from the model now fails CI instead of passing silently.  The
check is not vacuous: with the `--queue-stopping` guard disabled, trace 2
(`p1 p2 k p3 p4 p5 p6 f`) fails, because the Lisp starts jobs 3 and 4 while
job 1 is still stopping, where the model starts only job 1.

## 16. Model drift: display width, the NUL byte, and the ivy header

This pass re-read the Lisp against the models and found three places where
the model described an older or narrower program.

### `Tuned.TextWidth` was proving the pre-fix truncate

The model still had the old `(max 0 (1- width))` shape and called the result
`truncate`, so `truncate_zero_violates_bound` was a theorem about code that no
longer exists, and the fixed behavior had no proof.  The old function is now
`oldTruncate` (`old_truncate_zero_width`,
`old_truncate_zero_violates_bound`), and `truncate` is the current code:
`truncate_zero_empty` proves a zero width keeps nothing, `truncate_width_le`
the positive upper bound.

The model also assumed one column per character, which made the exact-length
claim false for CJK text.  `charWidth` now gives `中` and `文` two columns, and
`truncate_cjk_six_width` proves the measured fact: six such characters at
target 6 give two characters plus the ellipsis, 5 columns, not 6.  The exact
statement is restricted to narrow text (`truncate_narrow_long_width`), and
`padRight` pads by display width rather than `length`.

### `Tuned.DiredBinary` had no NUL clause

`tuned-dired-preview--binary-text-p` starts with
`(and (string-search "\0" text) t)`.  The model only counted control
characters.  `binaryText` now includes the NUL byte (`nul_is_binary`), and
`binary_text_iff` is the whole predicate; the five-percent theorems apply to
the ratio part.

### `Tuned.IvyOrderless` showed code it no longer used

The header quoted an early wrapper built on `orderless-without-literal`,
while `lisp/tuned-ivy.el` compiles each word without its bang and marks every
regexp with `(cons re (not bang))`.  The header now shows that code and says
why the anchored `orderless-without-literal` regexp was rejected.  The model
itself (one literal condition per word, negated by the bang) still matches
the code; a note records that `orderless-compile` may return several regexps
per word, all with the same polarity.

### Checks that now keep the models honest

`tests/tuned-async-queue-model-tests.el` gained handwritten traces for the
paths random sequences rarely reach: `p1 p2 k p3 s` (a job queued during a
polite stop), `p1 k q2 s`, and the `qN` token for a job that calls `DONE`
synchronously.  The Lean executor was extended with `Job.sync`, so a
synchronous job is started and completed in one pump pass and
`runOp_reachable` still proves every step is a `Step` of the proof model.

`tests/tuned-pure-model-tests.el` runs `lake exe tuned-check` against the
real `tuned-jobs--truncate`, `tuned-completion--wrap-index`,
`tuned-completion--window` and `tuned-dired-preview--binary-text-p`.  The
completion helpers were extracted from `tuned-completion--move` and
`--show` so the test calls the same formula the UI uses.  The new
`.github/workflows/tuned-lean.yml` runs `lake build` and both differential
tests.

The deprecation warnings for `if_pos`/`if_neg`/`if_true`/`if_false` were
replaced by `ite_eq_left`/`ite_eq_right`/`ite_true`/`ite_false` (the clean
build went from 63 warnings to 19; the rest are unused simp arguments in
older modules).

## 17. The checker's own gap: width 0 only met empty text

The first version of the truncate differential test chose
`width = index mod 14` and `length = (index * 7) mod 14`.  Whenever the width
was 0, the length was also 0, so the zero-width branch never met non-empty
text.  Changing the Lisp guard from `(<= width 0)` to `(< width 0)` left the
differential test green.

The mutation check (`lean/mutation-check.sh`) caught it.  The generator now
uses `length = (index * 5 + 3) mod 14`, so width 0 sees a non-empty string,
and that mutation fails.  This is the reason the mutation check is part of CI:
it tests the tests, not only the models.

## 18. The mode line: a loader lost, and a list read as a conditional

Modelling which buffer draws the loader slot (`Tuned.Modeline`), the
invariant "a running loader is drawn" failed for the first `adopt`: turning
`tuned-modeline-mode` off under a running loader, in a buffer with no mode
line of its own, left the old default, which draws no slot
(`drop_alone_loses_the_loader`).  `adopt` now installs the slot again.

Found while checking the drawing: the right part of the mode line was a list
whose first element was a segment hidden by the window's width.  Emacs reads
a list with a nil car as `(COND THEN ELSE)`, so only the third element was
drawn (`leading_nil_loses_the_rest`).  The list now starts with `""`.

The current trust boundaries are:

* `lean/model-manifest.el` + `lean/fingerprint.el` — a Lisp change moves a
  fingerprint, so CI forces the model owner to look.  It does not prove
  equivalence.
* `tests/tuned-async-queue-model-tests.el` and
  `tests/tuned-pure-model-tests.el` — differential checks; `TUNED_REQUIRE_LEAN`
  turns a missing Lean toolchain into a failure, and the tests refuse to run
  from `.elc` in CI.
* `lean/Tuned/Spec.lean` — the audited statements; changing one is a visible
  diff and breaks the module proof if it moves.
* `lean/verify-axioms.sh` + `lean/axioms.txt` — `#print axioms` for the spec
  theorems, with only `propext`, `Classical.choice` and `Quot.sound` allowed.
* `lean/mutation-check.sh` — breaks the source-only Lisp in eight known
  places and fails if a differential test stays green.

## 19. F5 – F9: hiding failed in frames the user's other commands make

`Tuned.FunctionKeys` proved opening from every frame, but hiding only from
tidy ones.  Outside them the keys failed; each was reproduced on the running
code, and `oldAuthor`/`oldUser` keep the old definitions with these theorems:

| Keys | Frame | What happened | Theorem |
| --- | --- | --- | --- |
| the author's F5 – F8 | the tool's panel fills the frame | the panel was put back, the tool still showed | `author_maximized` |
| the author's F5, F6, F8 | the tool also in an editing window | a second view opened or stayed | `author_shell_in_editing_window`, `author_files_in_editing_window`, `author_git_in_editing_window` |
| `config.el` F5 – F8 | the tool in two windows | only one was hidden | `user_two_views` |
| `config.el` F7 | `tuned-panel-mode` off | the tagbar stayed | `user_own_side_window` |

Seen on the running code, outside that model: in a frame with no room for a
panel, `display-buffer-in-side-window` took the other panel's side window and
`tuned-panel-show` marked it as this panel; the author's F5 never hid with the
panel off; the author's F7 did not select the tagbar.

Fixed: both sets of keys call `tuned-panel-toggle-tool` (`press` in the
model), and `tuned-panel--make-room` closes the opposite panel first.
`press_toggles` now holds for every frame.

The differential walk then found one more: hiding an editing window that was
the tagbar's source closed the tagbar, so a tab behind it came to the front.
A plain `C-x 0` did the same.  A tagbar in the panel now follows another
window.

Not covered: a frame too narrow for one side panel even alone gets an error
and no change.

## 20. The org-indent spinner could run for ever

`xueliang-org-indent--around` started the spinner for any live buffer and
stopped it only when the buffer left `org-indent-agentized-buffers`.  Two
sequences never got there:

* `org-indent-mode` turned off during indexing: the buffer leaves the list
  without another call to the advised function
  (`Tuned.ModelineBusy.disable_leaves_it_spinning`);
* a new major mode during indexing: the buffer stays on the list, and every
  later slice leaves the spinner running
  (`Tuned.ModelineBusy.major_mode_spins_for_ever`).

Both were reproduced in batch Emacs.  Nothing showed it, because the dot was
part of the ` Ind` lighter, which went with the mode; the timer kept running.

Fixed: the advice starts the spinner only with the mode on, and
`org-indent-mode-hook` stops it when the mode goes off
(`Tuned.ModelineBusy.fixed_honest`).  The dot is now `tuned-modeline-busy`,
whose room is set aside before the name's (`Tuned.ModelineBusy.all_seen`).

## 21. Chinese input came on by itself

Two input methods can read a key: pyim, per buffer, behind F2; and the macOS
input source, one for the whole application, which `macism` and the
`ime-app-switch` daemon switch.  (Karabiner-Elements is installed, but its
device grabber has been stopped since 2026-11-10: its ESC rule does not run.)  `Tuned.InputMethod` models
both, with Evil's memory of the input method (`evil-input-method`) and its
states as evil-core.el has them.  Three failures:

* The idle preload, three seconds after startup, activated pyim in the
  current buffer and turned it off again.  In normal state Evil's hook
  recorded the activation and turned pyim off itself, so the preload's
  `deactivate-input-method` found nothing to do and Evil kept
  `evil-input-method` = "pyim": the first `i` in that buffer turned pyim on,
  F2 never pressed (`old_preload_pops`).  Reproduced in batch Emacs.
* F2 in normal state chose Chinese for the next `i` but said "English": its
  message read `current-input-method`, which Evil keeps off in normal state
  (`old_f2_says_english`).
* The macOS source belongs to the application, the Evil state to the buffer.
  Pinyin picked in insert state went on reading the keys after `C-w l` to a
  window in normal state (`old_window_keeps_cjk`), and after leaving replace
  state with `fd`, which had no hook (`old_replace_keeps_cjk`).

Fixed: the preload runs in a temporary buffer; F2 reports Evil's memory in a
state without an input method; leaving replace state, and selecting a window
out of insert or replace state, select British (configs/xueliang-input.el).
Proved for every sequence of Evil states, F2 presses, preloads and
`evil-local-mode` changes (`never_without_f2`, `pops_iff`): pyim reads a key
exactly where F2 chose it, in insert or replace state, outside the minibuffer
and isearch.  Emacs only ever selects British (`emacs_selects_only_british`),
and a CJK source in a buffer outside insert and replace state is one the user
picked there (`cjk_outside_text_was_picked`).  tests/tuned-input-method-tests.el
runs 304 sequences on real Evil and pyim against the model.

Not covered: `macism` is asynchronous, so keys typed in the 75 ms after ESC,
F2, `fd` or a window change still go to the old source.  The daemon polls every 100 ms; an
application switch within 100 ms of leaving insert state could restore the
Pinyin picked there.  Selecting the minibuffer keeps the source, on purpose.
The model assumes that nothing else calls `activate-input-method` in a user
buffer (pyim's own `pyim-convert-string-at-point` does, when used).

Later: the blue "A" bubble.  macOS shows its input-source bubble at the cursor
when a source is selected.  `xueliang-ime-english` ran `macism British` on
every exit from insert state, though the source was usually British already:
Chinese is typed with pyim, which needs British
(`old_selects_british_over_british`).  It now asks `macism` for
the current source first and selects only to change it
(`selects_only_to_change`).  A selection of the current source posts no
`TISNotifySelectedKeyboardInputSourceChanged` (measured); whether macOS draws
the bubble for one was not observed.  The daemon's switch when Emacs comes to the front (it already checks the source first) and
macOS's own bubble on a real change are outside Emacs.

