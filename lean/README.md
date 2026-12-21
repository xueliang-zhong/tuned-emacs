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

`lake build` also builds `async-queue-check`, the executable used by the
queue differential test, and `tuned-check`, used by the pure-function checks
in `../tests/tuned-pure-model-tests.el`:

```sh
cd lean
lake exe async-queue-check traces.txt
lake exe tuned-check truncate cases.txt
```

Each line of `traces.txt` is one queue operation trace (`pN` push, `qN` a
synchronous push, `f` finish, `c` clear, `k` polite clear, `s` the stopped
process has gone); `async-queue-check` prints the observed queue state for
each line.  `tuned-check` takes `truncate`, `wrap`, `window`, `binary`, `recent`, `term`, `move`, `paste`, `stale`, `head`, `escape`,
`typename`, `fit`, `state`, `slot`, `pad`, `blame`, `orgtail`, `orgformat`,
`workerrow`, `helpprintable`, `helpitems`, `tagbarindex`, `tagbarrefresh`, `blameleader`, `blameheader`, `panelsettle`, `blamecomplete` or
`statuslazy`, `mathspans`, `mathtokens`, `mathcells`, `mathroot`, `mathcolumn`, `mathwidth`, `mathvector`, `orgkind`, `orgmarks`, `mathaligned`, `mathgroup`, `mathunder`, `matharrow`, `loadpath`, `columns`, `busy`, `gutter`, `land`, `nexthunk`, `gitlog`, `place`, `waits`, `timer`, `context`, `kept`, `leandoctoken`, `leandocentries`, `leandocrun`, `leandocnav`, `leandocfill`, `leandocprefetch`, `leandocweb`, `leandocsummary`, `leandochover`, `leandocmute`, `leandocdisplay`, `reveal`, `elispkind`, `elispcut`, `leanhighlight`, `leanparts`, `leanjump`, `leanvisible`, `leansig`, `leanstring`, `leanmeaning`, `lenspick`, `lensafter`, `lenschain`, `lensfresh`, `lensresult`, `lensmix`, `lenslocal`, `lensfold`, `lenssection`, `lenssuggest`, `lensstatement`, `leanspin`, `lensauto`, `lensmark`, `lenslayout`, `lensgroups`, `lensdiffer`, `lensnumber`, `lenssplit`, `lenslinear`, `lensconstraint`, `lensvectors`, `lensfacts`, `lensomega`, `lenssteps`, `lensverdict`, `lenscloses`, `lensstep`, `input` and one case per line.  The ERT tests write random traces/cases, run both the
executable and the real Lisp function, and compare the observations.

## Keeping the models tied to the code

The manifest `model-manifest.el` maps each Lisp definition to the Lean model,
the module theorem and the audited `:spec` statements, with a level (`diff`,
`spec` or `trusted`) and a fingerprint.  The fingerprint is SHA-256 over the
`read` form (docstring removed) of the Lisp name and its `:deps`;
`fingerprint.el` checks it.  It covers `defun`, `defmacro`, `defsubst`,
`cl-defun` and the variable forms, and a duplicate definition of the same
kind is an error instead of a silent last-one-wins.  A function and a
variable may share a name (`tuned-version` does).  The fingerprint proves
that someone looked after the Lisp changed, not that the model is
equivalent -- the differential tests are for that.

| Lisp | Lean | Theorem | Level |
| --- | --- | --- | --- |
| `tuned-lean-doc--token-at` (`K` in Lean files) | `Tuned.LeanDoc.tokenAt` | `tokenAt_longest` | diff |
| `tuned-lean-doc--entries` | `Tuned.LeanDoc.entries` | `mem_entries` | diff |
| `tuned-lean-doc--step` | `Tuned.LeanDoc.step` | `run_ok` | diff |
| `tuned-lean-doc--nav-step` | `Tuned.LeanDocNav.step` | `follows_then_backs` | diff |
| `tuned-lean-doc--fill` | `Tuned.LeanDocFill.join` | `no_line_is_lost` | diff |
| `tuned-lean-doc--web-step` (`o` on a page) | `Tuned.LeanDocWeb.step` | `run_ok` | diff |
| `tuned-lean-doc--shown` (the address under each entry) | `Tuned.LeanDocWeb.shown` | `shown_stays_a_prefix` | diff |
| `tuned-lean-doc--summary` (the note under the cursor) | `Tuned.LeanDocHover.summary` | `summary_sentence` | diff |
| `tuned-lean-doc--hover-mute` (a note put away with ESC) | `Tuned.LeanDocHover.mute` | `mute_hides` | diff |
| `tuned-lean-doc--uses-popup` (the note in the echo area or in a frame) | `Tuned.LeanDocHover.usesPopup` | `echo_never_a_popup` | diff |
| `tuned-lean-doc--hover-step` (when the note shows, stays and goes) | `Tuned.LeanDocHover.step` | `check_coherent` | diff |
| `tuned-elisp-doc--kind` (the note in Emacs Lisp files) | `Tuned.ElispDoc.choose` | `plain_never_function` | diff |
| `tuned-elisp-doc--cut` | `Tuned.ElispDoc.cut` | `cut_short` | diff |
| `tuned-lean--search-known` (keywords and tactics of Lean files) | `Tuned.LeanHighlight.colored` | `colored_whole` | diff |
| `tuned-lean-doc--file` | `Tuned.LeanDocPrefetch.name` | `changes_keep_the_name` | spec |
| `tuned-panel-toggle-tool` (F5 – F8 of both configurations) | `Tuned.FunctionKeys.press` | `press_toggles` | diff |
| `tuned-tagbar--imenu-items` (when the source is read again) | `Tuned.TagbarRefresh.read` | `read_current` | diff |
| `tuned-gblame--leader` (which of the two windows follows) | `Tuned.Gblame.leader` | `leader_settles` | diff |
| `tuned-gblame--header-p` (a header line over the blame as over the file) | `Tuned.Gblame.hasHeader` | `header_level` | diff |
| `tuned-gblame--level-rows` (rows of the blame as tall as the file's) | `Tuned.Gblame.blameRow` | `rows_level` | spec |
| `tuned-panel--fix` (no tool stays in a source window) | `Tuned.PanelSettle.settle` | `no_tool_in_a_source_window` | diff |
| `tuned-jobs--truncate` | `Tuned.TextWidth.truncate` | `truncate_width_le` | diff |
| `tuned-completion--pad-right` | `Tuned.TextWidth.padRight` | `padRight_at_least_target` | diff |
| `tuned-dired-preview--binary-text-p` | `Tuned.DiredBinary.binaryText` | `binary_text_iff` | diff |
| `tuned-ivy-orderless-re-builder` | `Tuned.IvyOrderless.compileNew` | `new_rejects_the_excluded_word` | spec |
| `tuned-async--queue-start` | `Tuned.AsyncQueue.Step` | `at_most_one_live_process` | diff |
| `tuned-async-queue-push` | `Tuned.AsyncQueue.enqueue` | `push_after_polite_clear_waits` | diff |
| `tuned-async-queue-clear` | `Tuned.AsyncQueue.Step` (`.clear`) | `no_clear_twice` | diff |
| `tuned-completion--wrap-index` | `Tuned.WrapIndex.move` | `move_bounds` | diff |
| `tuned-completion--window` | `Tuned.CompletionWindow.firstRow` | `rows_in_range` | diff |
| `tuned-completion--compose` | `Tuned.OverlayMenu.compose` | `compose_width` | diff |
| `tuned-completion--draw-overlay` | `Tuned.OverlayMenu.draw` | `draw_moves_nothing` | diff |
| `tuned-completion--side` | `Tuned.OverlayMenu.side` | `side_fits` | diff |
| `tuned-completion--visible-text` | `Tuned.OverlayMenu.expand` | `expand_has_no_tab` | diff |
| `tuned-home--recent-files` | `Tuned.StartupRecent.recent` | `screen_is_unchanged` | diff |
| `tuned-install-missing-packages` | `Tuned.StartupPackages.new` | `same_installs` | spec |
| `tuned-languages-enable-on-first-file` | `Tuned.LazyLanguages.step` | `files_see_the_same_mapping` | spec |
| `tuned-dired--target-window` | `Tuned.OpenWindow.choose` | `never_into_a_panel` | diff |
| `tuned-dired--reveal-plan` (F6 in Dired puts point on the current file) | `Tuned.DiredReveal.plan` | `unlisted_focuses` | diff |
| `tuned-panel--fix-source-windows` | `Tuned.PanelAdopt.adopt` | `panels_keep_what_you_see` | diff |
| `tuned-quickfix-close` | `Tuned.Quickfix.close'` | `close'_hides` | diff |
| `tuned-quickfix--name` | `Tuned.Quickfix.nameOf` | `search_round_trips` | diff |
| `tuned-quickfix-next` | `Tuned.Quickfix.errorBuffer` | `the_list_is_stepped` | diff |
| `xueliang-pyim-preload` (pyim never turns itself on) | `Tuned.InputMethod.step` | `never_without_f2` | diff |
| `xueliang-toggle-chinese-input` (F2) | `Tuned.InputMethod.toggle` | `report_is_want` | diff |
| `xueliang-ime-english-on-window-change` (the macOS source) | `Tuned.InputMethod.sysStep` | `cjk_outside_text_was_picked` | spec |
| `tuned-parity-check` | `Tuned.Parity.unexplained` | `unexplained_nil_iff` | diff |
| `tuned-term-session-p` | `Tuned.TermSession.terminal` | `terminal_iff` | diff |
| `tuned-tmux--move` | `Tuned.TmuxNav.move` | `saved_before_leaving` | diff |
| `tuned-tmux--foreign-text` | `Tuned.TmuxSync.foreign` | `foreign_iff` | diff |
| `tuned-tmux--stale-p` | `Tuned.TmuxSync.stale` | `edits_are_kept` | diff |
| `tuned-gblame--pad` | `Tuned.Gblame.pad` | `pad_width` | diff |
| `tuned-gblame--parse` | `Tuned.Gblame.parse` | `parse_round_trip` | diff |
| `tuned-org-babel--tail` | `Tuned.OrgBabelOutput.tail` | `tail_printed` | diff |
| `tuned-org-babel--format-lines` | `Tuned.OrgBabelOutput.formatLines` | `parseFormat_formatLines` | diff |
| `tuned-worker--valid-row-p` | `Tuned.WorkerSeed.validRow` | `validRow_length` | diff |
| `tuned-worker-seed` | `Tuned.WorkerSeed.seed` | `find_seed` | diff |
| `tuned-help--printable-p` | `Tuned.HelpEntries.printable` | `printable_iff` | diff |
| `tuned-help--written-items` | `Tuned.HelpEntries.writtenItems` | `writtenItems_length` | diff |
| `tuned-help--collect` | `Tuned.HelpEntries.collect` | `mem_collect` | diff |
| `tuned-spinner-mode-line-start` | `Tuned.Composition.Loader.step` | `run_good` | diff |
| `tuned-git-status--stop-spinner` | `Tuned.Composition.Loader.guardedStep` | `guarded_busy` | spec |
| `tuned-org-babel--forget` | `Tuned.Composition.SharedClock.Now.step` | `each_animates_while_busy` | spec |
| `tuned-async-slot` | `Tuned.Composition.Results.step` | `results_never_go_back` | diff |
| `tuned-git-status--load` | `Tuned.GitStatusFlow.Load.step` | `renders_only_move_forward` | spec |
| `tuned-git-status--queue-drained` | `Tuned.GitStatusFlow.Label.step` | `quiet_means_current` | diff |
| `tuned-git-status` | `Tuned.GitStatusFlow.Buffers.openRepo` | `every_buffer_watches_its_own` | spec |
| `tuned-panel--unmaximize` | `Tuned.PanelFill.step` | `keeps_the_last_file` | diff |
| `tuned-modeline--name` | `Tuned.Composition.Width.Design.loaderEnd` | `loader_seen` | diff |
| `tuned-jobs--format-age` | `Tuned.JobsAge.ageShownFixed` | `fixed_seconds_below_sixty` | diff |
| `tuned-git-show--diff-path` | `Tuned.GitDiffPath.diffPath` | `diffPath_header` | diff |
| `tuned-lookup--trim-tail` | `Tuned.LookupClean.trimNew` | `trimNew_idempotent` | diff |
| `tuned-tagbar--flatten-imenu` | `Tuned.TagbarFlatten.newFlat` | `new_is_in_order` | diff |
| `tuned-dired-preview--clip` | `Tuned.DiredPreview.clip` | `clip_length_le` | diff |
| `tuned-git-core-subject` | `Tuned.GitPorcelain.subjectTabs` | `subjectTabs_exact` | diff |
| `tuned-git-show--split-diff` | `Tuned.GitShow.splitDiff` | `splitDiff_partition` | diff |
| `tuned-git-gutter--diff` | `Tuned.GitGutter.trimmed` | `trimmed_minimal` | diff |
| `tuned-git-status-file-diff` | `Tuned.GitLanding.land` | `unstaged_first` | diff |
| `tuned-git-gutter-next-hunk` | `Tuned.GitLanding.next` | `next_moves_down_onto_a_sign` | diff |
| `tuned-git-log--chunk` | `Tuned.GitLog.step` | `the_newest_run_is_shown` | diff |
| `tuned-git-log--show` | `Tuned.GitLog.place` | `editing_windows_are_kept` | diff |
| `tuned-perf--gutter-open` | `Tuned.GitGutter.Waits.step` | `waits_are_balanced` | diff |
| `tuned-git-gutter--schedule` | `Tuned.GitGutter.Timer.step` | `the_timer_is_exact` | diff |
| `tuned-markdown-math--spans` | `Tuned.MarkdownMath.scan` | `scan_chars` | diff |
| `tuned-markdown-math--tokens` | `Tuned.MarkdownMath.tokens` | `tokens_flatten` | diff |
| `tuned-markdown-math--cut` | `Tuned.MarkdownMath.cut` | `cut_join` | diff |
| `tuned-markdown-math--radicand` | `Tuned.MarkdownMath.radicand` | `radicand_spec` | diff |
| `tuned-markdown-math--column` | `Tuned.MarkdownMath.column` | `column_flat` | diff |
| `tuned-markdown-math--stack-width` | `Tuned.MarkdownMath.stackWidth` | `stack_wide_enough` | diff |
| `tuned-markdown-math--root-width` | `Tuned.MarkdownMath.rootWidth` | `root_wide_enough` | diff |
| `tuned-markdown-math--vector-geometry` | `Tuned.MarkdownMath.head` | `arrow_clears` | diff |
| `tuned-markdown-math--org-kind` | `Tuned.MarkdownMath.kind` | `marks_plain` | diff |
| `tuned-markdown-math--org-marks` | `Tuned.MarkdownMath.marks` | `marks_plain` | diff |
| `tuned-markdown-math--org-inside-p` | `Tuned.MarkdownMath.step` | `run_last` | diff |
| `tuned-markdown-math--aligned-layout` | `Tuned.MarkdownMath.starts` | `starts_apart` | diff |
| `tuned-lean--name-parts` (`C-]` in Lean files) | `Tuned.LeanJump.parts` | `parts_plain` | diff |
| `tuned-lean--walk` (full names under the scopes) | `Tuned.LeanJump.walk` | `closed_leaves_no_trace` | diff |
| `tuned-lean--resolve` | `Tuned.LeanJump.resolve` | `resolve_nearest` | diff |
| `tuned-lean--lookup` | `Tuned.LeanJump.lookup` | `lookup_whole_first` | diff |
| `tuned-lean--opened` (what `open` makes visible) | `Tuned.LeanJump.orun` | `orun_within` | diff |
| `tuned-lean--visible` (the note on a definition) | `Tuned.LeanJump.visible` | `visible_sound` | diff |
| `tuned-lean--signature-length` | `Tuned.LeanJump.sigLen` | `sigLen_stops` | diff |
| `tuned-lean--use-syntax` (`'"'` opens no string) | `Tuned.LeanJump.inString` | `char_literal_opens_nothing` | diff |
| `tuned-markdown-math--group-end` | `Tuned.MarkdownMath.groupEnd` | `groupEnd_closes` | diff |
| `tuned-markdown-math--under-geometry` | `Tuned.MarkdownMath.under` | `under_stacked` | diff |
| `tuned-markdown-math--arrows` | `Tuned.MarkdownMath.arrows` | `arrows_once` | diff |
| `tuned-lean--meaning` (`C-]` and the note: definition or syntax) | `Tuned.LeanJump.meaning` | `visible_definition_wins` | diff |
| `tuned-lean-lens--pick` (`F8`: which tactic is shown) | `Tuned.LeanLens.pick` | `pick_sound` | diff |
| `tuned-lean-lens--after` (what of it may be shown) | `Tuned.LeanLens.after` | `goals_are_current` | diff |
| `tuned-lean-lens--step` (the table, edits and runs) | `Tuned.LeanLens.step` | `table_agrees` | diff |
| `tuned-lean-lens--chain` | `Tuned.LeanLens.chain` | `chain_connected` | diff |
| `tuned-lean-lens--shown` (the steps of an expansion shown) | `Tuned.LeanLens.shown` | `shown_internal` | diff |
| `tuned-lean-lens--pick-macro` | `Tuned.LeanLens.pickMacro` | `pickMacro_sound` | diff |
| `tuned-lean-lens--result` (a finished block shows only what it proves) | `Tuned.LeanLens.result` | `hidden_iff` | diff |
| `tuned-lean-lens--mix` (the backgrounds of the two sections) | `Tuned.LeanLens.mix` | `mix_between` | diff |
| `tuned-lean-lens--verdict` (whether a declaration is proved) | `Tuned.LeanLens.verdict` | `proved_sound` | diff |
| `tuned-lean-lens--closes` (the tactic that ends a proof) | `Tuned.LeanLens.closes` | `closes_sound` | diff |
| `tuned-lean-lens--mark` (the tactic in the source line on top) | `Tuned.LeanLens.mark` | `mark_within` | diff |
| `tuned-lean-lens--starts-on-visit` (Lean reads a visited file on its own) | `Tuned.LeanLens.startsOnVisit` | `visit_reads_once` | diff |
| `tuned-lean-lens--reruns-on-save` | `Tuned.LeanLens.rerunsOnSave` | `save_rereads_only_what_was_read` | diff |
| `tuned-lean--jobs-begin` (the loader of the jobs of Lean runs) | `Tuned.LeanSpin.begin` | `begin_spins` | diff |
| `tuned-lean--jobs-finish` (and stops with the last of them) | `Tuned.LeanSpin.finish` | `finish_stops_the_last` | diff |
| `tuned-lean--spinning-among` | `Tuned.LeanSpin.spinningAmong` | `idle_does_not_spin` | diff |
| `tuned-lean-lens--reading-p` (the loader in the window runs while Lean reads) | `Tuned.LeanLens.reading` | `start_reads` | spec |
| `tuned-lean-lens--statement-shown` (what a declaration says, where nothing else is) | `Tuned.LeanLens.statementShown` | `statement_only_when_nothing_else` | diff |
| `tuned-lean-lens--suggestion` (the lemmas a `simp` used) | `Tuned.LeanLens.suggestionFor` | `suggestion_at_start` | diff |
| `tuned-lean-lens--steps` (what each rule of a `rw` did) | `Tuned.LeanLens.stepsFor` | `steps_for_sound` | diff |
| `tuned-lean-lens--toggle-fold` (TAB on a section of the window) | `Tuned.LeanLens.toggleFold` | `toggle_flips` | diff |
| `tuned-lean-lens--toggle-all-folds` (S-TAB) | `Tuned.LeanLens.toggleAllFolds` | `all_open` | diff |
| `tuned-lean-lens--section-at` (the section drawn brighter) | `Tuned.LeanLens.sectionAt` | `sectionAt_contains` | diff |
| `tuned-lean-lens--local-type` (the note of a hypothesis under the cursor) | `Tuned.LeanLens.localType` | `goals_hide_the_statement` | diff |
| `tuned-lean-lens--hyp-for` | `Tuned.LeanLens.hypFor` | `hypFor_sound` | diff |
| `tuned-lean-lens--roles` (a kind for each thing a section says, folded alone) | `Tuned.LeanLens.roleKind` | `roleKind_injective` | spec |
| `tuned-lean-lens--fresh` (new goal lines) | `Tuned.LeanLens.fresh` | `fresh_iff` | diff |
| `tuned-lean-lens--entries` (a goal's lines that go on from another, kept with it) | `Tuned.LeanLensOmega.groups` | `groups_flatten` | diff |
| `tuned-lean-lens--differing` (the lines a step of a `rw` changed) | `Tuned.LeanLensOmega.differing` | `differing_sub` | diff |
| `tuned-lean-lens--number` (❶❷ or (1)(2) for a step or a fact) | `Tuned.LeanLensOmega.number` | `number_paren` | diff |
| `tuned-lean-lens--split-top` (the atoms of an `omega`) | `Tuned.LeanLensOmega.splitTop` | `splitRaw_join` | diff |
| `tuned-lean-lens--linear` (a linear form as text) | `Tuned.LeanLensOmega.linear` | `terms_value` | diff |
| `tuned-lean-lens--omega-constraint` (a constraint of Lean over the atoms) | `Tuned.LeanLensOmega.constraint` | `read_get` | diff |
| `tuned-lean-lens--omega-vectors` (a vector of a justification over the atoms) | `Tuned.LeanLensOmega.vectors` | `scan_raw` | diff |
| `tuned-lean-lens--omega-facts` (`assumption N` as the fact it names) | `Tuned.LeanLensOmega.factsOf` | `facts_named` | diff |
| `tuned-lean-lens--enter` (what a case of an `omega` adds is forgotten when it ends) | `Tuned.LeanLensOmega.enter` | `case_forgotten` | diff |
| `tuned-lean-lens--omega-text-of` (what an `omega` did, from Lean's trace) | `Tuned.LeanLensOmega.omegaText` | `step_out_prefix` | diff |
| `tuned-lean-lens--layout` (the sections of a tactic, in order) | `Tuned.LeanLensOmega.layout` | `layout_ordered` | diff |
| `tuned-context--walk` | `Tuned.Context.jumps` | `jumps_are_the_walk` | diff |
| `tuned-context--fit` | `Tuned.Context.pass` | `three_passes_settle` | spec |
| `tuned-context--after-change` | `Tuned.Context.Kept.step` | `a_look_is_current` | diff |
| `tuned-git-gutter--receive` | `Tuned.GitGutter.Screen.step` | `settled_is_current` | spec |
| `tuned-spell--locate-words` | `Tuned.SpellLocate.locateFixed` | `search_sound` | diff |

| `tuned-modeline--parse-head` | `Tuned.Modeline.parseHead` | `parse_ref` | diff |
| `tuned-modeline--text` | `Tuned.Modeline.escape` | `escape_is_drawn_literally` | diff |
| `tuned-modeline--type-name` | `Tuned.Modeline.typeName` | `typeName_ts` | diff |
| `tuned-modeline--branch-section` | `Tuned.Modeline.branchSection` | `wider_shows_no_less` | diff |
| `tuned-modeline--state` | `Tuned.Modeline.state` | `state_is_told_apart` | diff |
| `tuned-modeline--adopt` | `Tuned.Modeline.adopt` | `at_most_one_slot` | diff |
| `tuned-modeline--render` | `Tuned.Modeline.draw` | `all_drawn` | spec |
| `tuned-modeline--blend` | `Tuned.Modeline.blend` | `blend_between` | spec |
| `tuned-modeline--marks` | `Tuned.ModelineBusy.lineEnd` | `all_seen` | diff |
| `xueliang-org-indent--around` | `Tuned.ModelineBusy.fixed` | `fixed_honest` | diff |
| `tuned-early--silence-native-queue` | `Tuned.StartupLoads.install` | `both_never_compiles` | spec |
| `xueliang-editing-setup` | `Tuned.StartupLoads.start` | `y_to_eol` | spec |
| `xueliang-term-completion` | `Tuned.StartupLoads.enable` | `setq_then_enable` | spec |

The fingerprints themselves are in `model-manifest.el`; the table is the
human-readable view.  The completion entries also pin their callers:
`tuned-completion--move` is in the wrap-index `:deps`, and
`tuned-completion--show` is in the pad-right and window `:deps`, so a change
at the call site moves the fingerprint too.

`Tuned/Spec.lean` restates the audited theorem statements and delegates the
proofs.  A statement change is a visible diff in that file, and if a module's
statement moves the proof term stops type-checking.

`verify-manifest.el` checks the three-way link.  Every manifest entry has the
required keys and a valid level; the `:spec` names are exactly the theorems
in `Spec.lean` and the lines of `axioms.txt`; and a generated `#check` file
confirms that every Lean constant and theorem named by the manifest exists.

`verify-axioms.sh` runs `#print axioms` on the spec theorems and accepts only
`propext`, `Classical.choice` and `Quot.sound`; `sorryAx` fails.

`mutation-check.sh` breaks a source-only copy of `lisp/` in forty-six places (the
truncate zero guard, the binary NUL clause, the dead-file filter of the home
screen, the polite-stop guard, the unsaved-edits guard of the tmux file
check, the save before leaving for a tmux pane, the loader slot of the
mode line, the branch cut from a HEAD line, the blame padding and content
guard, the Org tail newline, the worker's absolute path, the help printable
range, padding by characters, overwriting a cached doc, listing a key
twice, a hidden loader's clock, the buffer name's cut, a newer run leaving the
older one, an exited task taken for finished, a busy queue's label left
behind, a visited file dropped with a filled frame, a sign past the last line, the file diff at the staged changes, a change skipped after a deletion, an old run writing into a new log, a half line lost, a log beside the quickfix list, a wait opened twice, a slow buffer looked at early, a sibling taken for an enclosing block, a header outliving an edit it read, a covered line losing its column, a tab counted from the wrong column, a saved large buffer left with its old tags, a tool left in the only source window, a source that ignores its blame window) and fails
unless the
one test written for that place fails.  The differential tests require Lean in
CI (`TUNED_REQUIRE_LEAN=1`) and refuse to run from `.elc`.  The truncate test
uses the widths the jobs view actually passes (38 and 82) and a batch of
large random widths, besides the small boundary sweep.

```sh
emacs -Q --batch -l lean/fingerprint.el \
  --eval '(tuned-fingerprint-check "lean/model-manifest.el")'
emacs -Q --batch -l lean/verify-manifest.el \
  --eval '(tuned-manifest-check "lean/model-manifest.el")'
bash lean/verify-axioms.sh
bash lean/mutation-check.sh
```

The CI job `.github/workflows/tuned-lean.yml` runs `lake build`, the axiom
check, the fingerprint and manifest checks, both differential tests and the
mutation check.

## Modules

| Module | Lisp feature | What is proved |
| --- | --- | --- |
| `Tuned.Spinner` | `tuned-spinner-start/tick`, `tuned-spinner.el` | The frame index is always in bounds; no-limit animation is modular and periodic; the exact stop tick of `:limit`; the initial frame of `:limit 0`; `mapcar` normalizes every empty frame input so the start guard rejects it. |
| `Tuned.SpinnerTiming` | `tuned-spinner-mode-line-start/stop` | Show and hide delays; the `left = 0` boundary; visibility is never shorter than `tuned-spinner-min-duration`; hide time is `max now deadline`. |
| `Tuned.SpinnerModeLine` | `tuned-spinner--slot-draw`, `--pad-frame` | The label area never shrinks across labels; padding makes every frame the width of the widest frame; `%` escaping produces only `%%` pairs. |
| `Tuned.RingBuffer` | `tuned-perf--record`, `--events`, `--dropped` | Capacity is never exceeded; event count is `min(total, capacity)`; the oldest-first order; the write index stays in `[0, capacity)`; the index after `n` writes is `n % capacity`; overwrite count. |
| `Tuned.AsyncAttempts` | `tuned-async-attempts` | First zero exit short-circuits, non-zero exits and failed starts fall through, the last attempt always finishes, `on-done` runs exactly once (including no thunks), and at most one attempt is invoked per offered thunk. |
| `Tuned.AsyncQueue` | `tuned-async--queue-start/push/clear` | Enqueue, start, complete, drain, abortive clear, polite clear and stop are all transitions.  FIFO: `served` is a subsequence of the enqueue log and a start takes the head; no job is served twice.  One key has at most one live process: `running` and `stopping` are mutually exclusive, a start requires both empty, and a push during a polite stop stays queued (`at_most_one_live_process`, `start_impossible_while_stopping`).  A drain needs an empty entry and removes it, so a second drain without a push is impossible.  The synchronous reference queue gives the same observation (`ref_observation`); a mutation that drops the stop guard is refuted by `blind_breaks_the_bound`. |
| `Tuned.TextWidth` | `tuned-jobs--truncate`, `tuned-completion--pad-right` | Display width, not character count: a positive target is an upper bound; the zero-width counterexample is kept as `oldTruncate`; the exact cut is proved for narrow text and refuted for CJK (`"中文中文中文"` at 6 is 5 columns); padding never truncates, reaches the target for short text, and keeps the original as a prefix. |
| `Tuned.WrapIndex` | `tuned-completion--move`, `tuned-panel--step` | The wrapped index is in `[0, count)`; previous/next wrap boundaries; repeated moves compose; one-element and full-turn boundaries. |
| `Tuned.DiredPreview` | `tuned-dired-preview--clip` | At most `limit` lines survive; short text is unchanged; long text keeps exactly `limit` lines; only the last kept line gets the ellipsis; the first `limit - 1` lines are untouched. |
| `Tuned.OrgIndent` | `tuned-org-indent--text-wrap` | A cache hit equals the pure wrap; a miss inserts the pure wrap and preserves the cache invariant; the `>= 160` bypass is still pure; a sequence of inserts preserves the invariant. |
| `Tuned.GitShow` | `tuned-git-show--split-diff` | The header and hunks partition the input; the header has no `@@` line; every hunk group is non-empty and starts with an `@@` line. |
| `Tuned.JobsAge` | `tuned-jobs--format-age` | The unit switch of a task's age: the old rule printed `60.0s` and `60m` one unit early (both pinned by theorems); the rule now switches at 59.95 s and 3570 s, seconds stay below 60.0, minutes stay in 1..59, hours start at 1.0, and the rest is unchanged. |
| `Tuned.GitPorcelain` | `tuned-git-core-entries`, `tuned-git-core-subject` | The old-path record of a rename never contributes, even when it looks like `?? a`; one record adds at most two entries; `UU` is listed in both sections; ignored files add nothing; the old `--oneline --decorate` line cannot be parsed back (two different commits print the same line, pinned by a theorem), so the status view reads a tab-separated format whose parser provably returns what was written, `(WIP)` subjects included. |
| `Tuned.DiredProbe` | `tuned-dired--probe` | The probe accepts exactly the folders of at most `max` entries (`.` and `..` accounted for), refuses `max + 1`, accepts an empty folder, accepts nothing at `max = 0`, and reads at most `max + 3` names. |
| `Tuned.DiredReveal` | `tuned-dired--reveal-plan` | An unlisted folder keeps the file for the next render (`focus`), keeping the center request; a listed file goes there at once (`goto`); a listed file that is missing leaves point alone; no other action is possible, and a missing file is never turned into a focus or a goto. |
| `Tuned.DiredBinary` | `tuned-dired-preview--binary-text-p` | A NUL byte is binary; otherwise "binary" is exactly "more than one control character in twenty": the floor in `total / 20` loses nothing, stopping the count early does not change the verdict, and exactly 5 % is still text. |
| `Tuned.GitDiffPath` | `tuned-git-show--diff-path` | Every non-empty path round-trips through `a/X b/X`, spaces and `b/` included; what is returned is always the path named twice; differing names and the empty path give none. |
| `Tuned.CompletionWindow` | `tuned-completion--show` | Every drawn row is a candidate; the selected candidate is always drawn; a list that fits starts at row 0; the first and the last candidate are at the top and bottom; the window moves by at most one row per step. |
| `Tuned.OverlayMenu` | `tuned-completion--draw-overlay`, `--compose`, `--side`, `--visible-text` | The terminal menu is drawn over the text: a covered line is as wide as before or ends where the menu ends, so it does not start to wrap; the row starts at the menu column after the line's own text; where there are lines to cover the line count and every line outside the menu are unchanged; the menu fits the side of point it is drawn on; no tab is left and each ends on a tab stop. |
| `Tuned.FetchJobs` | `tuned-fetch--run` | The rounds cover every job; the old launch guard started nothing at a limit of 0 (budget `count + 1` timeouts); the new guard starts the first job for every setting and never runs more than `max 1 jobs`. |
| `Tuned.OrgIndentRuns` | `tuned-org-indent-add-properties` | The runs of equal line pairs expand back to exactly the lines (none lost, duplicated or reordered); no run is empty; never more calls than lines; two slices flushed at their boundary cover the same lines as one pass. |
| `Tuned.SpellLocate` | `tuned-spell--locate-words` | A found position is in range and the word is really there; the next search starts after the match; the old plain-text fallback found `foo` inside an earlier `snafoo` instead of in `foo-bar` (pinned by a theorem); the rule now tries the symbol, then the word, then plain text, and keeps every symbol match the old rule found. |
| `Tuned.LookupClean` | `tuned-lookup--clean`, `tuned-lookup--trim-tail` | The old trailing-punctuation regexp cut `g++` to `g` and `gtk+` to `gtk`; the new trim keeps a run of `+` that follows a word character, drops a stray one after a space, is the old trim whenever the text has no `+`, never touches the inside of a topic (the result is a prefix) and is idempotent. |
| `Tuned.DoctorVersion` | `tuned-doctor--version-string` | An empty VERSION file passed the check with a blank version (`or` keeps `""`); the new rule reads it as `unknown`, never returns an empty version, and agrees with the old one whenever that gave a real version. |
| `Tuned.TagbarFlatten` | `tuned-tagbar--flatten-imenu` | The old flattening appended a section to a list that is reversed at the end, so `A`, `x y`, `B` came out as `y x A B` and two sections came out fully reversed (both pinned by theorems); it was right only without sections and lost no tag. The new one returns the tags in index order at every depth (`new_is_in_order`). |
| `Tuned.IvyOrderless` | `tuned-ivy-orderless-re-builder` | The ivy adapter keeps only the regexps of a compiled pattern, so orderless's `!` (a predicate) vanished: `"foo !bar"` accepted `foo-bar` (pinned). The wrapper compiles the word without the bang and emits ivy's negative matcher, so `!` works at either end, a lone `!` adds nothing, and plain words are unchanged; permuting the words cannot change the answer, while `ivy--regex-plus` did not match out of order. |
| `Tuned.StartupRecent` | `tuned-home--recent-files`, `tuned-home--enable-recentf` | With the cleanup put off, the screen lists exactly the first files the cleanup would have left, and looks no further than it needs; the cleanup is put off only when enabling the mode would have run it. |
| `Tuned.StartupPackages` | `tuned-install-missing-packages` | With nothing missing `package.el` stays unloaded; the same packages are installed as before, provided the guard never calls present what `package-installed-p` would not (a counterexample shows the condition is needed). |
| `Tuned.LazyLanguages` | `tuned-languages-enable-on-first-file` | Whatever mix of enable, disable and toggle comes first, every file sees the mapping it got when the grammars were looked up at start. |
| `Tuned.OpenWindow` | `tuned-dired--target-window`, `tuned-windows-new-window` | A file opened from Dired never goes into a panel or a dedicated window and never splits the whole frame while an editing window exists; the window point is in keeps its buffer; a tool's window is taken only when there is nothing else. The old fallbacks are kept as `before`, with two counterexamples. |
| `Tuned.PanelAdopt` | `tuned-panel--fix-source-windows` | With point outside the editing windows, moving stray tools into the panels changes no panel that shows something; no editing window keeps a tool; a placeholder is only ever the one editing window there is, and no window with something of its own to show is closed. The old rule replaced the listing F6 had just opened (`before_loses_the_listing`). |
| `Tuned.Quickfix` | `tuned-quickfix-open`, `-close`, `--name`, `-next` | After `:cclose` no window shows the list and an editing window is left, a maximized panel included; `:copen` leaves one window of the list; a one-line search is read back from the buffer name; `]q` steps through the list from any buffer. The old commands are kept as `open`/`close` with their counterexamples. |
| `Tuned.Parity` | `tuned-parity-check` | An empty result means every place, listed or not, agrees or is an allowed difference; with nothing allowed it is exactly equality of the two tables; no stale entry means every allowed difference really occurs. |
| `Tuned.TermSession` | `tuned-term-session-p` | The terminal editor is chosen exactly for an interactive text terminal of the author's profile with `TUNED_TERM` not `0`. |
| `Tuned.TmuxNav` | `tuned-tmux--move`, `tuned-tmux-next` | An Emacs window always comes first; tmux is asked only inside tmux and only at the edge; with saving on, the save always precedes the pane change. |
| `Tuned.TmuxSync` | `tuned-tmux--foreign-text`, `tuned-tmux--stale-p` | A paste is never empty, our own copy or a failed command's output, and is unaltered; a buffer with unsaved edits is never read again from disk. |
| `Tuned.Gblame` | `tuned-gblame--pad`, `tuned-gblame--parse` | For every character width table, padding gives exactly the wider of the text and the requested columns, by adding spaces only.  Any porcelain output of any number of records, whatever the lines of the file say, reads back to exactly those records, newest first. |
| `Tuned.OrgBabelOutput` | `tuned-org-babel--tail`, `--format-lines` | For finished output and for output with a half-written last line, the tail is exactly the last `count` lines printed.  A fixed-width block made by `--format-lines` parses back to exactly the lines it was written from. |
| `Tuned.WorkerSeed` | `tuned-worker--valid-row-p`, `tuned-worker-seed` | After seeding, every name looks up to the entry it had, or else to the doc of the first valid, current row for it; the count returned is the growth of the cache, and seeding twice adds nothing. |
| `Tuned.HelpEntries` | `tuned-help--printable-p`, `--written-items`, `--collect` | The automatic list shows each key once, in order, and shows a command for a key exactly when pressing it runs that command and the key may be shown. |
| `Tuned.GitStatusFlow` | status loads, write queue, buffers | A render is never of an older load; once writes and loads are over the screen has seen every write; a busy queue keeps its label; each repository has its own status buffer. |
| `Tuned.PanelFill` | `tuned-panel-maximize` and leaving it | The editing area keeps the file visited last, after any order of maximizing, toggling and deleting windows. |
| `Tuned.GitGutter` | `tuned-git-gutter.el` | The script turns the old text into the new one for every cap; none is cheaper than the distance, and within the cap Myers' search, keeping only the furthest path of each diagonal, returns one that costs exactly that, also after the common head and tail are cut off; the hunks rebuild the new text; signs stay inside the buffer and are absent exactly for equal texts.  For the asynchronous blob: after any history the settled screen shows the current index against the current buffer, while filing a blob under the stamp seen on arrival stays stale for good (`late_stamp_stays_stale`). |
| `Tuned.GitLanding` | `SPC g d`, `SPC g h` | The file diff lands on the unstaged entry, else the staged, else the untracked one, else the untracked folder that holds the file, never on anything else; whatever refreshes come first, the render goes to the file; next-hunk moves strictly down onto a sign and has one stop for every hunk of the diff. |
| `Tuned.GitLog` | `tuned-git-log.el` | However the pipe cuts the output, the lines drawn are those of the whole output; before the end only whole lines are on screen; output of an older run changes nothing, and the finished log is the newest run's alone.  Without the panel, showing it and closing it never changes an editing window and never makes a second bottom window. |
| `Tuned.Context` | `tuned-context.el` | The walk up returns exactly the blocks still open at the top line, each indented less than the one before; jumping from hit to hit by regexp finds the same; a header kept under the text's version and the top line is never stale.  Showing the bar only when it names something settles in three redisplay passes, though the row it takes can scroll the window.  Nothing below the top line matters, and a header carried through edits there is still that of the present text. |
| `Tuned.Composition` | loader slot, shared clock, async `:slot`, mode-line columns | Event sequences, not single calls: what holds in every order is proved, what does not is a shortest sequence that breaks it.  See [COMPOSITION.md](COMPOSITION.md). |
| `Tuned.Modeline` | `tuned-modeline.el`, `tuned-spinner-mode-line-install` | A HEAD line gives back the branch that was written, or seven characters of a detached head; a name with `%` is drawn as it is; a wider window never shows less; through any order of the mode going on and off, loaders, major modes and Evil's copies, a buffer has at most one loader slot and a running loader is drawn (turning the mode off used to lose it, pinned by a theorem); the right part's list draws every element; a blended colour stays between its two colours. |

`Tuned/LeanLens.lean` is the window `F8` opens in Lean files: which tactic
and which expansion the cursor gets, what of a table may still be shown after
edits without a save, and how an expansion chain is cut.  Lean's own answers,
written by `../scripts/tuned-lean-lens-export.lean`, are trusted.  The
steps of a `rw` come from the one Lean records for every rule of the rewrite
sequence, with the goals after that rule.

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
* Concrete `decide`/`rfl` theorems are boundary witnesses: they pin the
  counterexamples in `FINDINGS.md` (the zero-width truncate, the CJK width,
  the two-live-process mutation).  The contract for a module is the general
  theorem named in the table, not the number of named examples.

## Principles

The part most worth getting right is deciding *what* to prove.  Good
properties fall into roughly five classes, and any function can be checked
against each of them:

* Round-trip: printing and then parsing returns the original value, as with
  the log fields in `Tuned.GitPorcelain`.
* Preservation: nothing is lost, duplicated, or reordered, as in
  `Tuned.OrgIndentRuns` and the tagbar flattening.
* Bounds: indices stay in range, widths stay within the limit, buffers stay
  within capacity.
* Idempotence: cleaning twice is the same as cleaning once.
* Equivalence: the fast implementation agrees with the slow, direct one.
  This covers caches, early exits, and asynchronous rewrites.

The fifth class suits tuned-emacs in particular.  The project's main line is
replacing synchronous code with faster or asynchronous code, so the original
is a ready-made specification: whatever the synchronous version produces,
the asynchronous version should eventually produce under any interleaving of
events, and on cancellation it should leave the state unchanged or report
the outcome explicitly.  This is closer to the correctness a user
experiences than proving internal invariants one at a time.

Two checks are worth making routine when writing theorems.  First, break the
model on purpose and see whether the theorem fails; if a broken model still
passes, the theorem constrains nothing.  Second, check whether the
hypotheses quietly contain the conclusion, as the earlier drain-count
argument did: it assumed the bound it was meant to prove.

## Findings

See `FINDINGS.md` for the boundaries the proofs exposed, including the
zero-width truncation bug and the `:limit` documentation mismatch.
