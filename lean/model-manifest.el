;;; model-manifest.el --- Lisp-to-Lean model manifest -*- lexical-binding: t; -*-
;; Generated/checked by lean/fingerprint.el.  :level is diff, spec or trusted.
;; The fingerprint covers the root and :deps, without docstrings.
;; :spec names the audited statements in Tuned/Spec.lean and axioms.txt.

((:lisp "tuned-jobs--truncate" :lean "Tuned.TextWidth.truncate"
	:theorem "Tuned.TextWidth.truncate_width_le" :spec
	("Tuned.Spec.text_truncate_width_le"
	 "Tuned.Spec.text_truncate_narrow_long_width"
	 "Tuned.Spec.text_truncate_cjk_six_width")
	:level "diff" :deps ("tuned-jobs--truncate") :fingerprint
	"e1718a51dabadf2f91465920b3d34e287b89b662f1a9979290028d445202454c")
 (:lisp "tuned-completion--pad-right" :lean "Tuned.TextWidth.padRight"
	:theorem "Tuned.TextWidth.padRight_at_least_target" :spec
	("Tuned.Spec.text_padright_at_least_target") :level "diff"
	:deps ("tuned-completion--pad-right" "tuned-completion--show")
	:fingerprint
	"4cb2896e5e16adf8d116db1c82cadd4995d6cb6ca2091da5363f489900f229ae")
 (:lisp "tuned-dired-preview--binary-text-p" :lean
	"Tuned.DiredBinary.binaryText" :theorem
	"Tuned.DiredBinary.binary_text_iff" :spec
	("Tuned.Spec.dired_binary_text_iff") :level "diff" :deps
	("tuned-dired-preview--binary-text-p") :fingerprint
	"e134c0e8a4e546ae21847034c3ba020a2f8d84bc7f75bc772052b0cc6d2eaad6")
 (:lisp "tuned-ivy-orderless-re-builder" :lean
	"Tuned.IvyOrderless.compileNew" :theorem
	"Tuned.IvyOrderless.new_rejects_the_excluded_word" :spec
	("Tuned.Spec.ivy_new_rejects_the_excluded_word") :level "spec"
	:deps ("tuned-ivy-orderless-re-builder") :fingerprint
	"e7d34f4207ae67739bfdbd1461f6f35f9b2fb89acfa7075342fca16be2c57a36")
 (:lisp "tuned-async--queue-start" :lean "Tuned.AsyncQueue.Step"
	:theorem "Tuned.AsyncQueue.at_most_one_live_process" :spec
	("Tuned.Spec.async_at_most_one_live_process"
	 "Tuned.Spec.async_start_impossible_while_stopping"
	 "Tuned.Spec.async_served_sublist")
	:level "diff" :deps
	("tuned-async--queue-start" "tuned-async--queue-request-start"
	 "tuned-async--queue-active-p" "tuned-async--run-drain")
	:fingerprint
	"7395c5dd88d7fd1bdeb8fd3ecf0ee21d6afdedc85245c5049da9fc623f71d9bf")
 (:lisp "tuned-async-queue-push" :lean "Tuned.AsyncQueue.enqueue"
	:theorem "Tuned.AsyncQueue.push_after_polite_clear_waits"
	:spec ("Tuned.Spec.async_push_after_polite_clear_waits")
	:level "diff" :deps
	("tuned-async-queue-push" "tuned-async--queue-start"
	 "tuned-async--run-drain")
	:fingerprint
	"bae7f7a593c124eb8546791ceab75ff61b8e2706d7038b8522640ef895364c97")
 (:lisp "tuned-async-queue-clear" :lean "Tuned.AsyncQueue.Step"
	:theorem "Tuned.AsyncQueue.no_clear_twice" :spec
	("Tuned.Spec.async_no_drain_twice") :level "diff" :deps
	("tuned-async-queue-clear" "tuned-async--run-drain"
	 "tuned-async-interrupt" "tuned-async-abort")
	:fingerprint
	"ab14ddc47924a3e69e5439ec0e2cde4e5c769c67fe138039fe693bb22fd1098d")
 (:lisp "tuned-completion--wrap-index" :lean "Tuned.WrapIndex.move"
	:theorem "Tuned.WrapIndex.move_bounds" :spec
	("Tuned.Spec.wrap_move_bounds") :level "diff" :deps
	("tuned-completion--wrap-index" "tuned-completion--move")
	:fingerprint
	"20e4abfe860c4f387aefcb006bb67eda81ee8950b1edefa044a3ecfc41a171e1")
 (:lisp "tuned-completion--window" :lean
	"Tuned.CompletionWindow.firstRow" :theorem
	"Tuned.CompletionWindow.rows_in_range" :spec
	("Tuned.Spec.completion_rows_in_range") :level "diff" :deps
	("tuned-completion--window" "tuned-completion--show")
	:fingerprint
	"6100bbe9c3c43af52680e503bdeeeb14001a3433aae61ff04d018774829425b3")
 (:lisp "tuned-home--recent-files" :lean "Tuned.StartupRecent.recent"
	:theorem "Tuned.StartupRecent.screen_is_unchanged" :spec
	("Tuned.Spec.startup_screen_is_unchanged"
	 "Tuned.Spec.startup_recent_ignores_the_rest"
	 "Tuned.Spec.startup_cleanup_put_off_iff")
	:level "diff" :deps
	("tuned-home--recent-files" "tuned-home--insert-recent"
	 "tuned-home--enable-recentf" "tuned-home--recentf-cleanup")
	:fingerprint
	"d5ba08b2398d658f6925b75e4b87636660b73a3a3c735d05568ef838eb93eb8d")
 (:lisp "tuned-install-missing-packages" :lean
	"Tuned.StartupPackages.new" :theorem
	"Tuned.StartupPackages.same_installs" :spec
	("Tuned.Spec.startup_nothing_missing_loads_nothing"
	 "Tuned.Spec.startup_same_installs")
	:level "spec" :deps
	("tuned-install-missing-packages" "tuned-package-present-p"
	 "tuned-install-missing-packages--run"
	 "tuned-install-vc-packages")
	:fingerprint
	"53940ad02f96b2cd4f6b49ec3aaa34fd2d1a1f356e85ff68774d263abbf348ea")
 (:lisp "tuned-languages-enable-on-first-file" :lean
	"Tuned.LazyLanguages.step" :theorem
	"Tuned.LazyLanguages.files_see_the_same_mapping" :spec
	("Tuned.Spec.lazy_languages_same_mapping") :level "spec" :deps
	("tuned-languages-enable-on-first-file"
	 "tuned-languages--enable-for-file" "tuned-languages-enable"
	 "tuned-languages-disable" "tuned-languages-toggle")
	:fingerprint
	"954b6af9ef8b2a3a184c3cf4ad3204e246c14e63eae4bd68781040e60de264aa")
 (:lisp "tuned-term-session-p" :lean "Tuned.TermSession.terminal"
	:theorem "Tuned.TermSession.terminal_iff" :spec
	("Tuned.Spec.term_session_iff") :level "diff" :deps
	("tuned-term-session-p") :fingerprint
	"5476f6557866412026457d0e1cf4a2df836c83243eb043fc69da5fe7471205de")
 (:lisp "tuned-tmux--move" :lean "Tuned.TmuxNav.move" :theorem
	"Tuned.TmuxNav.saved_before_leaving" :spec
	("Tuned.Spec.tmux_pane_iff"
	 "Tuned.Spec.tmux_saved_before_leaving")
	:level "diff" :deps
	("tuned-tmux--move" "tuned-tmux--select-pane"
	 "tuned-tmux-next")
	:fingerprint
	"ffb69e633f8adbeff54de4f77d24fcea5739ac6dd8d6c4cacceb693b4492f393")
 (:lisp "tuned-tmux--foreign-text" :lean "Tuned.TmuxSync.foreign"
	:theorem "Tuned.TmuxSync.foreign_iff" :spec
	("Tuned.Spec.tmux_paste_is_foreign") :level "diff" :deps
	("tuned-tmux--foreign-text" "tuned-tmux--paste"
	 "tuned-tmux--cut")
	:fingerprint
	"074866c3f2e890b188055be657f9b80d5ae1d7535993df6a9bb6bafa53bc40f9")
 (:lisp "tuned-tmux--stale-p" :lean "Tuned.TmuxSync.stale" :theorem
	"Tuned.TmuxSync.edits_are_kept" :spec
	("Tuned.Spec.tmux_edits_are_kept") :level "diff" :deps
	("tuned-tmux--stale-p" "tuned-tmux-revert-changed-files")
	:fingerprint
	"c36f2b9301d53aeb5dda67e782f33cf397ce556b28e76bd9b9e928b0c744b324")
 (:lisp "tuned-modeline--parse-head" :lean "Tuned.Modeline.parseHead"
	:theorem "Tuned.Modeline.parse_ref" :spec
	("Tuned.Spec.modeline_parse_ref"
	 "Tuned.Spec.modeline_parse_detached")
	:level "diff" :deps ("tuned-modeline--parse-head")
	:fingerprint
	"4ddf489ee4a569f8a83d49640de8a00bdb13bfcf30a6fae7b1efc521fb96e849")
 (:lisp "tuned-modeline--text" :lean "Tuned.Modeline.escape" :theorem
	"Tuned.Modeline.escape_is_drawn_literally" :spec
	("Tuned.Spec.modeline_escape_is_drawn_literally") :level
	"diff" :deps ("tuned-modeline--text") :fingerprint
	"19ce3a1c759c478b8d4c82493da6c387eb56fd329fd42760b59b92e6d8e0e544")
 (:lisp "tuned-modeline--type-name" :lean "Tuned.Modeline.typeName"
	:theorem "Tuned.Modeline.typeName_ts" :spec
	("Tuned.Spec.modeline_type_name_ts") :level "diff" :deps
	("tuned-modeline--type-name") :fingerprint
	"1c6714bfdb0c3be82f5fdf42539e5614dad62fe2a642e514a465208fe3b0a990")
 (:lisp "tuned-modeline--branch-section" :lean
	"Tuned.Modeline.branchSection" :theorem
	"Tuned.Modeline.wider_shows_no_less" :spec
	("Tuned.Spec.modeline_wider_shows_no_less"
	 "Tuned.Spec.modeline_branch_fits")
	:level "diff" :deps
	("tuned-modeline--branch-section" "tuned-modeline--file-info")
	:fingerprint
	"3b57cb97cb7c5537c110c29dc27d667d0e473e3838b975205f7dd28293a2418d")
 (:lisp "tuned-modeline--state" :lean "Tuned.Modeline.state" :theorem
	"Tuned.Modeline.state_is_told_apart" :spec
	("Tuned.Spec.modeline_state_is_told_apart") :level "diff"
	:deps ("tuned-modeline--state") :fingerprint
	"82eb4d3984b36904a4a3ce114425f4e6e4cd89262d15ec6844de490915d0f5c2")
 (:lisp "tuned-modeline--adopt" :lean "Tuned.Modeline.adopt" :theorem
	"Tuned.Modeline.at_most_one_slot" :spec
	("Tuned.Spec.modeline_at_most_one_slot"
	 "Tuned.Spec.modeline_busy_is_drawn"
	 "Tuned.Spec.modeline_own_line_is_kept"
	 "Tuned.Spec.modeline_toggle_twice_restores")
	:level "diff" :deps
	("tuned-modeline--adopt" "tuned-modeline-format"
	 "tuned-spinner-mode-line-install"
	 "tuned-spinner--mode-line-construct")
	:fingerprint
	"3d14541f5e47e43cb123359e3286660eec3b50749197bbc53f664dab16d23b42")
 (:lisp "tuned-modeline--render" :lean "Tuned.Modeline.draw" :theorem
	"Tuned.Modeline.all_drawn" :spec
	("Tuned.Spec.modeline_all_drawn") :level "spec" :deps
	("tuned-modeline--render" "tuned-modeline--align")
	:fingerprint
	"ec2c747b48bae509f3f500dcc46b3005c5bcef4945de34b9cade6991afeb2bfd")
 (:lisp "tuned-modeline--blend" :lean "Tuned.Modeline.blend" :theorem
	"Tuned.Modeline.blend_between" :spec
	("Tuned.Spec.modeline_blend_between") :level "spec" :deps
	("tuned-modeline--blend") :fingerprint
	"5d49109aabccff9dbc7e1c9e7d6defcb867966b6c7978c7316b29ca8f540e67c")
 (:lisp "tuned-parity-check" :lean "Tuned.Parity.unexplained" :theorem
	"Tuned.Parity.unexplained_nil_iff" :spec
	("Tuned.Spec.parity_unexplained_nil_iff"
	 "Tuned.Spec.parity_equivalent_iff"
	 "Tuned.Spec.parity_stale_nil_iff")
	:level "diff" :deps
	("tuned-parity-check" "tuned-parity--table") :fingerprint
	"32900cd0a68c7127a82c0e5dd4e5af9010ab40c6b11577c9af0536f3276c1f76")
 (:lisp "tuned-dired--target-window" :lean "Tuned.OpenWindow.choose"
	:theorem "Tuned.OpenWindow.never_into_a_panel" :spec
	("Tuned.Spec.window_never_into_a_panel"
	 "Tuned.Spec.window_point_keeps_its_window"
	 "Tuned.Spec.window_tools_keep_their_windows")
	:level "diff" :deps
	("tuned-dired--target-window" "tuned-dired--new-window"
	 "tuned-windows-new-window" "tuned-windows--split-parent"
	 "tuned-windows--last-resort" "tuned-windows--ordinary-p"
	 "tuned-windows-reusable-window" "tuned-windows--reusable-p")
	:fingerprint
	"12139ff2f212380477374a445777806221a3110acae0688006fa8e8df67f4454")
 (:lisp "tuned-panel--fix-source-windows" :lean
	"Tuned.PanelAdopt.adopt" :theorem
	"Tuned.PanelAdopt.panels_keep_what_you_see" :spec
	("Tuned.Spec.panel_keeps_what_you_see"
	 "Tuned.Spec.panel_no_tool_stays"
	 "Tuned.Spec.panel_placeholder_only_alone"
	 "Tuned.Spec.panel_an_editing_window_stays"
	 "Tuned.Spec.panel_nothing_you_had_is_closed")
	:level "diff" :deps
	("tuned-panel--fix-source-windows" "tuned-panel--leave"
	 "tuned-panel--own-previous" "tuned-panel--placeholder-p"
	 "tuned-panel--editing-window-besides")
	:fingerprint
	"5643994de1420aeb8a9d31ec3c8e42714d16a0751e66b98d2fe889acf21a61da")
 (:lisp "tuned-quickfix-close" :lean "Tuned.Quickfix.close'" :theorem
	"Tuned.Quickfix.close'_hides" :spec
	("Tuned.Spec.quickfix_close_hides"
	 "Tuned.Spec.quickfix_close_keeps_editing"
	 "Tuned.Spec.quickfix_open_one_window"
	 "Tuned.Spec.quickfix_open_shows"
	 "Tuned.Spec.quickfix_open_then_close")
	:level "diff" :deps
	("tuned-quickfix-close" "tuned-quickfix--remove"
	 "tuned-quickfix-open" "tuned-quickfix--show"
	 "tuned-quickfix--window" "tuned-panel-restore-buffer")
	:fingerprint
	"2533d329d32abde18a97bf262f8d2aebaae04c08e1fbd9d313883d8fa3143d75")
 (:lisp "tuned-quickfix--name" :lean "Tuned.Quickfix.nameOf" :theorem
	"Tuned.Quickfix.search_round_trips" :spec
	("Tuned.Spec.quickfix_search_round_trips") :level "diff" :deps
	("tuned-quickfix--name") :fingerprint
	"d13ff1e3de1e194a731a8923810666563b71d63a1b6744c8a7a1b77c38da15ec")
 (:lisp "tuned-quickfix-next" :lean "Tuned.Quickfix.errorBuffer"
	:theorem "Tuned.Quickfix.the_list_is_stepped" :spec
	("Tuned.Spec.quickfix_the_list_is_stepped") :level "diff"
	:deps ("tuned-quickfix-next" "tuned-quickfix-previous")
	:fingerprint
	"7b86873a5c5babfe266397e5011167746cc9e0980990ad93b04c5e763cb0be78")
 (:lisp "tuned-gblame--pad" :lean "Tuned.Gblame.pad" :theorem
	"Tuned.Gblame.pad_width_ge" :spec
	("Tuned.Spec.blame_pad_width_ge"
	 "Tuned.Spec.blame_pad_keeps_text")
	:level "diff" :deps ("tuned-gblame--pad") :fingerprint
	"ea0d14c84e047a65eff2692e1ec06ffcb50ff2cc38f8c45fa829cfe1c7d0d332")
 (:lisp "tuned-gblame--parse" :lean "Tuned.Gblame.parse" :theorem
	"Tuned.Gblame.parse_complete" :spec
	("Tuned.Spec.blame_parse_complete"
	 "Tuned.Spec.blame_parse_needs_content"
	 "Tuned.Spec.blame_parse_needs_header")
	:level "diff" :deps ("tuned-gblame--parse") :fingerprint
	"34b9523e2902e0d270cb498b14ef0e18d00bbe5aa1398bb9b97ab2472983cea1")
 (:lisp "tuned-org-babel--tail" :lean "Tuned.OrgBabelOutput.tail"
	:theorem "Tuned.OrgBabelOutput.tail_is_suffix" :spec
	("Tuned.Spec.org_tail_length_le"
	 "Tuned.Spec.org_tail_is_suffix"
	 "Tuned.Spec.org_tail_keeps_the_last")
	:level "diff" :deps ("tuned-org-babel--tail") :fingerprint
	"5faeebad283969a130584baf0f0266b05dfe000961599e5875c734b48febc81b")
 (:lisp "tuned-org-babel--format-lines" :lean
	"Tuned.OrgBabelOutput.formatLines" :theorem
	"Tuned.OrgBabelOutput.parseFormat_formatLines" :spec
	("Tuned.Spec.org_format_round_trip") :level "diff" :deps
	("tuned-org-babel--format-lines") :fingerprint
	"1d73e7e23ff1f58efba808685e115242bb4690d829cb2f10b98d8776e95f28c6")
 (:lisp "tuned-worker--valid-row-p" :lean "Tuned.WorkerSeed.validRow"
	:theorem "Tuned.WorkerSeed.validRow_length" :spec
	("Tuned.Spec.worker_valid_row_accepts"
	 "Tuned.Spec.worker_valid_row_rejects_relative"
	 "Tuned.Spec.worker_valid_row_length")
	:level "diff" :deps ("tuned-worker--valid-row-p") :fingerprint
	"dacb4efc6da77f0f0dfca6ee695bcc6545eae3a46882e2c7611866399beb5462")
 (:lisp "tuned-worker-seed" :lean "Tuned.WorkerSeed.seed" :theorem
	"Tuned.WorkerSeed.seedAux_preserves_mem" :spec
	("Tuned.Spec.worker_seed_preserves_mem"
	 "Tuned.Spec.worker_seed_added_le"
	 "Tuned.Spec.worker_seed_ignores_invalid")
	:level "spec" :deps
	("tuned-worker-seed" "tuned-worker--valid-row-p"
	 "tuned-worker--stamp")
	:fingerprint
	"a1d97a3b9866f40f32bcd2b5b5711ba6cc074af60d227ada6c2d6c0f3f0c076f")
 (:lisp "tuned-help--printable-p" :lean "Tuned.HelpEntries.printable"
	:theorem "Tuned.HelpEntries.printable_iff" :spec
	("Tuned.Spec.help_printable_iff") :level "diff" :deps
	("tuned-help--printable-p") :fingerprint
	"79ee2b20ec5c6e81f0e577eb5863be10270e130b61d34827bc58493cdb69e715")
 (:lisp "tuned-help--written-items" :lean
	"Tuned.HelpEntries.writtenItems" :theorem
	"Tuned.HelpEntries.writtenItems_length" :spec
	("Tuned.Spec.help_written_items_length"
	 "Tuned.Spec.help_written_items_first_group")
	:level "diff" :deps ("tuned-help--written-items") :fingerprint
	"206159c0f24811c42e97dbb8e37253a32fbb18e8d13610a1cc1b67106ef5db68"))
