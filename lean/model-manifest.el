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
	"26750ec702e2a4a094449393fa3d860da425960fa02f1388ebf48a81b8fec797")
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
	"40d4ef273cf630796732c4f8d3ba1c3998f0a484928643e6eae77bebd19abcf8")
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
	"Tuned.Gblame.pad_width" :spec
	("Tuned.Spec.blame_pad_width" "Tuned.Spec.blame_pad_unique")
	:level "diff" :deps ("tuned-gblame--pad") :fingerprint
	"ea0d14c84e047a65eff2692e1ec06ffcb50ff2cc38f8c45fa829cfe1c7d0d332")
 (:lisp "tuned-gblame--parse" :lean "Tuned.Gblame.parse" :theorem
	"Tuned.Gblame.parse_round_trip" :spec
	("Tuned.Spec.blame_parse_round_trip"
	 "Tuned.Spec.blame_parse_complete"
	 "Tuned.Spec.blame_parse_needs_content"
	 "Tuned.Spec.blame_parse_needs_header")
	:level "diff" :deps ("tuned-gblame--parse") :fingerprint
	"34b9523e2902e0d270cb498b14ef0e18d00bbe5aa1398bb9b97ab2472983cea1")
 (:lisp "tuned-org-babel--tail" :lean "Tuned.OrgBabelOutput.tail"
	:theorem "Tuned.OrgBabelOutput.tail_printed" :spec
	("Tuned.Spec.org_tail_printed" "Tuned.Spec.org_tail_partial"
	 "Tuned.Spec.org_tail_length_le"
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
	"Tuned.WorkerSeed.find_seed" :spec
	("Tuned.Spec.worker_seed_find" "Tuned.Spec.worker_seed_count"
	 "Tuned.Spec.worker_seed_idempotent"
	 "Tuned.Spec.worker_seed_preserves_mem"
	 "Tuned.Spec.worker_seed_added_le"
	 "Tuned.Spec.worker_seed_ignores_invalid")
	:level "diff" :deps
	("tuned-worker-seed" "tuned-worker--valid-row-p"
	 "tuned-worker--stamp")
	:fingerprint
	"72c0f3a1f5e71fec856f4bc3d4355d53761ff678eb28f1e8596c9ccfc6b76ef7")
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
	"206159c0f24811c42e97dbb8e37253a32fbb18e8d13610a1cc1b67106ef5db68")
 (:lisp "tuned-help--collect" :lean "Tuned.HelpEntries.collect"
	:theorem "Tuned.HelpEntries.mem_collect" :spec
	("Tuned.Spec.help_collect_mem"
	 "Tuned.Spec.help_collect_keys_nodup"
	 "Tuned.Spec.help_collect_sorted"
	 "Tuned.Spec.help_collect_shadowed_not_listed")
	:level "diff" :deps ("tuned-help--collect") :fingerprint
	"9821c4a714d89ff2d216de89514b8cbfc725692a6971fca29b097ff5f7e2113e")
 (:lisp "tuned-spinner-mode-line-start" :lean
	"Tuned.Composition.Loader.step" :theorem
	"Tuned.Composition.Loader.run_good" :spec
	("Tuned.Spec.comp_loader_run_good"
	 "Tuned.Spec.comp_loader_stop_then_hide_ends"
	 "Tuned.Spec.comp_loader_others_do_not_matter"
	 "Tuned.Spec.comp_loader_limit_ends_the_slot")
	:level "diff" :deps
	("tuned-spinner-mode-line-start"
	 "tuned-spinner-mode-line-stop" "tuned-spinner--slot-show"
	 "tuned-spinner--slot-hide" "tuned-spinner--slot-draw"
	 "tuned-spinner-mode-line-label" "tuned-spinner-start"
	 "tuned-spinner-stop" "tuned-spinner-tick")
	:fingerprint
	"3f5b16f5369165bb8030e29b80db53f958cdca106170e335e3e77a2dde4484a9")
 (:lisp "tuned-git-status--stop-spinner" :lean
	"Tuned.Composition.Loader.guardedStep" :theorem
	"Tuned.Composition.Loader.guarded_busy" :spec
	("Tuned.Spec.comp_ops_guarded_busy"
	 "Tuned.Spec.comp_ops_unguarded_drops")
	:level "spec" :deps ("tuned-git-status--stop-spinner")
	:fingerprint
	"0aa068a1cbca5e4adc7f270ca15b121489cd97cec3e8fb8a24ab067b00bfa6d1")
 (:lisp "tuned-org-babel--forget" :lean
	"Tuned.Composition.SharedClock.Now.step" :theorem
	"Tuned.Composition.SharedClock.Now.each_animates_while_busy"
	:spec
	("Tuned.Spec.comp_shared_indent_freezes_babel"
	 "Tuned.Spec.comp_shared_babel_not_animated"
	 "Tuned.Spec.comp_shared_each_animates_while_busy")
	:level "spec" :deps ("tuned-org-babel--forget") :fingerprint
	"b4f1e677cb5298a5577cc1073633a2e7e671b6effcddf1de07a857b299c35721")
 (:lisp "tuned-async-slot" :lean "Tuned.Composition.Results.step"
	:theorem "Tuned.Composition.Results.results_never_go_back"
	:spec
	("Tuned.Spec.comp_results_never_go_back"
	 "Tuned.Spec.comp_results_nothing_after_kill")
	:level "diff" :deps
	("tuned-async-slot" "tuned-async-abort" "tuned-async-live-p"
	 "tuned-async--finish-one")
	:fingerprint
	"e6ea551505769bcc9cd35cec22ee1cba141a9e96fa614ff4c69ccff287e52963")
 (:lisp "tuned-modeline--name" :lean
	"Tuned.Composition.Width.Design.loaderEnd" :theorem
	"Tuned.Composition.Width.Design.loader_seen" :spec
	("Tuned.Spec.comp_width_block_is_seen"
	 "Tuned.Spec.comp_width_long_names_hide_the_loader"
	 "Tuned.Spec.comp_width_design_loader_seen"
	 "Tuned.Spec.comp_width_design_unchanged_when_it_fits")
	:level "diff" :deps
	("tuned-modeline--columns" "tuned-modeline--name"
	 "tuned-modeline--render" "tuned-modeline--branch-section"
	 "tuned-modeline--number")
	:fingerprint
	"433a46407c030ef43549a3980208f44eab55bf4b166732d1e51dcd7ef39430d0")
 (:lisp "tuned-jobs--format-age" :lean "Tuned.JobsAge.ageShownFixed"
	:theorem "Tuned.JobsAge.fixed_seconds_below_sixty" :spec
	("Tuned.Spec.jobs_age_fixed_seconds_below_sixty"
	 "Tuned.Spec.jobs_age_fixed_minutes_in_range"
	 "Tuned.Spec.jobs_age_fixed_hours_at_least_one")
	:level "diff" :deps ("tuned-jobs--format-age") :fingerprint
	"01ab9e8cbb5efb434d9b34038729b088535ef276427ab3c8c60b12bb52da2667")
 (:lisp "tuned-git-show--diff-path" :lean "Tuned.GitDiffPath.diffPath"
	:theorem "Tuned.GitDiffPath.diffPath_header" :spec
	("Tuned.Spec.git_diff_path_diffPath_header"
	 "Tuned.Spec.git_diff_path_diffPath_sound")
	:level "diff" :deps ("tuned-git-show--diff-path") :fingerprint
	"26567b4753263c001efdb0213ecb3eaa28f20f66a9c66b72af62e1446148ae0c")
 (:lisp "tuned-lookup--trim-tail" :lean "Tuned.LookupClean.trimNew"
	:theorem "Tuned.LookupClean.trimNew_idempotent" :spec
	("Tuned.Spec.lookup_trim_trimNew_idempotent"
	 "Tuned.Spec.lookup_trim_trimNew_is_a_prefix")
	:level "diff" :deps ("tuned-lookup--trim-tail") :fingerprint
	"85f0ae1aedf86a5fe33d6e63d7924aaf6f968e8ce69cbbdf5c076e115b4e28b2")
 (:lisp "tuned-tagbar--flatten-imenu" :lean
	"Tuned.TagbarFlatten.newFlat" :theorem
	"Tuned.TagbarFlatten.new_is_in_order" :spec
	("Tuned.Spec.tagbar_new_is_in_order") :level "diff" :deps
	("tuned-tagbar--flatten-imenu") :fingerprint
	"c34eefb278b857bac056e3fd7e8380e6536c8aab06ddec8dfc801db9c51f564c")
 (:lisp "tuned-dired-preview--clip" :lean "Tuned.DiredPreview.clip"
	:theorem "Tuned.DiredPreview.clip_length_le" :spec
	("Tuned.Spec.dired_preview_clip_length_le"
	 "Tuned.Spec.dired_preview_clip_keeps_prefix")
	:level "diff" :deps ("tuned-dired-preview--clip") :fingerprint
	"e3dd6d1f7d9bae695327a195649354434707acf05d1f39ba1d00e2167b8e461e")
 (:lisp "tuned-git-core-subject" :lean
	"Tuned.GitPorcelain.subjectTabs" :theorem
	"Tuned.GitPorcelain.subjectTabs_exact" :spec
	("Tuned.Spec.git_porcelain_subjectTabs_exact") :level "diff"
	:deps ("tuned-git-core-subject") :fingerprint
	"13b22ecb4a700086f28d55050fb938c748ac754cfad4abebf7bd3e0945eda2f7")
 (:lisp "tuned-git-show--split-diff" :lean "Tuned.GitShow.splitDiff"
	:theorem "Tuned.GitShow.splitDiff_partition" :spec
	("Tuned.Spec.git_show_splitDiff_partition"
	 "Tuned.Spec.git_show_splitDiff_header_has_no_hunk")
	:level "diff" :deps ("tuned-git-show--split-diff")
	:fingerprint
	"5a0d454090f051e4ff9f063a6f5958319c50a33f83d904a24ff2ef72c85569ce")
 (:lisp "tuned-spell--locate-words" :lean
	"Tuned.SpellLocate.locateFixed" :theorem
	"Tuned.SpellLocate.search_sound" :spec
	("Tuned.Spec.spell_search_sound"
	 "Tuned.Spec.spell_fixed_keeps_symbol_matches")
	:level "diff" :deps ("tuned-spell--locate-words") :fingerprint
	"5ccfaa80279b0ff3a0d77861d43bfe7119567c49bbd9b7c216d9f0be4f27309e")
 (:lisp "tuned-git-status--load" :lean "Tuned.GitStatusFlow.Load.step"
	:theorem "Tuned.GitStatusFlow.Load.renders_only_move_forward"
	:spec ("Tuned.Spec.git_load_renders_only_move_forward") :level
	"spec" :deps ("tuned-git-status--load") :fingerprint
	"c54630ef865559c5a6fa7d7820817c245f19da144a4bcbc4eb51b7d1f23b9e24")
 (:lisp "tuned-git-status--queue-drained" :lean
	"Tuned.GitStatusFlow.Label.step" :theorem
	"Tuned.GitStatusFlow.Label.quiet_means_current" :spec
	("Tuned.Spec.git_quiet_means_current"
	 "Tuned.Spec.git_busy_queue_keeps_its_label"
	 "Tuned.Spec.git_old_refresh_keeps_the_wrong_label")
	:level "diff" :deps
	("tuned-git-status--queue-drained" "tuned-git-status--enqueue"
	 "tuned-git-status--stop-spinner"
	 "tuned-git-status--queue-label")
	:fingerprint
	"ca206201074a9eba7d88e46fa8a807232bd3a079db434ed71cec3880a4b1a43e")
 (:lisp "tuned-git-status" :lean
	"Tuned.GitStatusFlow.Buffers.openRepo" :theorem
	"Tuned.GitStatusFlow.Buffers.every_buffer_watches_its_own"
	:spec
	("Tuned.Spec.git_every_buffer_watches_its_own"
	 "Tuned.Spec.git_old_buffer_watches_the_other")
	:level "spec" :deps ("tuned-git-status") :fingerprint
	"f7b3b83deb000cf4675049eee116ac6039ac7e7b94260f5cd61f09fd7c491475")
 (:lisp "tuned-panel--unmaximize" :lean "Tuned.PanelFill.step"
	:theorem "Tuned.PanelFill.keeps_the_last_file" :spec
	("Tuned.Spec.panel_fill_keeps_the_last_file"
	 "Tuned.Spec.panel_fill_one_toggle_back"
	 "Tuned.Spec.panel_fill_old_drops_the_file")
	:level "diff" :deps
	("tuned-panel--unmaximize" "tuned-panel--recover"
	 "tuned-panel--source-buffer" "tuned-panel-maximize"
	 "tuned-panel-toggle" "tuned-panel--restore")
	:fingerprint
	"261c9e996bf22dc7212c030677694b2b2bb6770bd7a8bd798c6653802a1c87b1")
 (:lisp "tuned-tagbar--render" :lean "Tuned.TagbarRefresh.step"
	:theorem "Tuned.TagbarRefresh.step_is_fresh" :spec
	("Tuned.Spec.tagbar_refresh_is_fresh"
	 "Tuned.Spec.tagbar_history_ends_fresh"
	 "Tuned.Spec.tagbar_redraws_iff_changed")
	:level "diff" :deps
	("tuned-tagbar--render" "tuned-tagbar--move-items"
	 "tuned-tagbar--signature-of")
	:fingerprint
	"d73e014478ed2907197372e8f95a120b6935799e4de477573dbebe9a644fa450")
 (:lisp "tuned-gblame--complete" :lean "Tuned.Gblame.complete"
	:theorem "Tuned.Gblame.complete_porcelain" :spec
	("Tuned.Spec.blame_complete_porcelain") :level "diff" :deps
	("tuned-gblame--complete") :fingerprint
	"0131fe15b5c20285a3ed30be367c4fda78f819087525e5f335409e4f08d96f90")
 (:lisp "tuned-gblame--insert" :lean "Tuned.Gblame.cachedMap" :theorem
	"Tuned.Gblame.cachedMap_eq" :spec
	("Tuned.Spec.blame_cache_changes_nothing") :level "spec" :deps
	("tuned-gblame--insert" "tuned-gblame--format") :fingerprint
	"217aadcd099f505ee91ca6f39b4c6f04339eeb17f2f0c64dfcb0f8a410c8803c")
 (:lisp "tuned-git-status--load-diff" :lean "Tuned.GitStatusLazy.step"
	:theorem "Tuned.GitStatusLazy.shows_as_eager" :spec
	("Tuned.Spec.git_status_lazy_shows_as_eager") :level "diff"
	:deps
	("tuned-git-status--load-diff" "tuned-git-status--shift"
	 "tuned-git-status--foldable-p" "tuned-git-status-toggle"
	 "tuned-git-status-toggle-files")
	:fingerprint
	"22ba9ad793522da9bab69cb2f72f6291877cb33d4ec34c8d7180c11f7a51e200")
 (:lisp "tuned-git-status--wanted-p" :lean
	"Tuned.GitStatusLazy.redraw" :theorem
	"Tuned.GitStatusLazy.refresh_skips_folded" :spec
	("Tuned.Spec.git_status_lazy_skips_folded") :level "diff"
	:deps
	("tuned-git-status--wanted-p" "tuned-git-status--insert-file")
	:fingerprint
	"67cf0791fbe34840ca961796b4e28f212bf9e7a84ad3e223d157541e8c57491c")
 (:lisp "tuned-git-status--heading-lines" :lean
	"Tuned.GitStatusLazy.walk" :theorem
	"Tuned.GitStatusLazy.walk_lineOf" :spec
	("Tuned.Spec.git_status_line_walk") :level "spec" :deps
	("tuned-git-status--heading-lines"
	 "tuned-git-status--nearest-section")
	:fingerprint
	"c9eb610bd52a10906313f5bf3081fe9c76c9d4b1dff87643fb255564ee6b27f0")
 (:lisp "tuned-early--filter-load-path" :lean
	"Tuned.LoadPathFilter.filter" :theorem
	"Tuned.LoadPathFilter.finds_the_same" :spec
	("Tuned.Spec.load_path_filter_finds_the_same"
	 "Tuned.Spec.load_path_filter_finishes")
	:level "diff" :deps
	("tuned-early--filter-load-path"
	 "tuned-early--stable-directory-p")
	:fingerprint
	"e9ae7e79df80687609303c474cc0da6bc9218962449ae18fe328473ede13f497")
 (:lisp "tuned-key-bindings--warm-docs" :lean
	"Tuned.PrebuildSlices.run" :theorem
	"Tuned.PrebuildSlices.run_partitions" :spec
	("Tuned.Spec.prebuild_slices_lose_nothing"
	 "Tuned.Spec.prebuild_slices_finish")
	:level "spec" :deps
	("tuned-key-bindings--warm-docs"
	 "tuned-key-bindings--prebuild")
	:fingerprint
	"c56a8ee9f83d4edd36310030dbd2abdd8031349c685c1f11fd2e8e9e315c2c32")
 (:lisp "tuned-panel-toggle-tool" :lean "Tuned.FunctionKeys.press"
	:theorem "Tuned.FunctionKeys.press_toggles" :spec
	("Tuned.Spec.fkeys_reach_their_commands"
	 "Tuned.Spec.fkeys_open" "Tuned.Spec.fkeys_hide"
	 "Tuned.Spec.fkeys_toggle" "Tuned.Spec.fkeys_open_at_home"
	 "Tuned.Spec.fkeys_keep_other_windows")
	:level "diff" :deps
	("tuned-panel-toggle-tool" "tuned-panel--windows-showing"
	 "tuned-panel--hide-window" "tuned-panel--make-room"
	 "tuned-panel-show" "xueliang-git-status-toggle"
	 "xueliang-dired-sidebar" "xueliang-dired-show"
	 "xueliang-dired-panel" "xueliang-tagbar"
	 "xueliang-eshell-popup" "my-toggle-shell" "my-toggle-files"
	 "my-toggle-tags" "my-toggle-git-status")
	:fingerprint
	"4b9302a7698d7c42cf8f06492092e6791bc8a1c6b3a4f9a3f06c860482ce2696")
 (:lisp "tuned-async-eshell--step" :lean "Tuned.AsyncEshell.step"
	:theorem "Tuned.AsyncEshell.inv_run" :spec
	("Tuned.Spec.async_eshell_invariant"
	 "Tuned.Spec.async_eshell_no_ghosts"
	 "Tuned.Spec.async_eshell_stop_recovers"
	 "Tuned.Spec.async_eshell_output_appends"
	 "Tuned.Spec.async_eshell_only_offered_run"
	 "Tuned.Spec.async_eshell_no_ghost_calls"
	 "Tuned.Spec.async_eshell_stop_drops_calls"
	 "Tuned.Spec.async_eshell_fire_keeps_calls")
	:level "diff" :deps
	("tuned-async-eshell--step" "tuned-async-eshell--dispatch"
	 "tuned-async-eshell--current-p")
	:fingerprint
	"55dac5b5575a9d3a9fa03263f0bf6439ef49c0181d7fb1defa7aedc1df1f5cd6")
 (:lisp "tuned-async-eshell--route" :lean
	"Tuned.AsyncEshellRoute.route" :theorem
	"Tuned.AsyncEshellRoute.needed_reaches_eshell" :spec
	("Tuned.Spec.async_eshell_needed_reaches_eshell"
	 "Tuned.Spec.async_eshell_spawn_only_programs"
	 "Tuned.Spec.async_eshell_nothing_silent")
	:level "diff" :deps
	("tuned-async-eshell--route"
	 "tuned-async-eshell--needs-eshell-p")
	:fingerprint
	"31c30cab3703a6bf32fcf9b54311f83aebd3c4e8c38f1614371641a70e6fda82")
 (:lisp "tuned-async-eshell--execute" :lean
	"Tuned.AsyncEshellStall.handle" :theorem
	"Tuned.AsyncEshellStall.one_scan" :spec
	("Tuned.Spec.async_eshell_never_waits"
	 "Tuned.Spec.async_eshell_output_bounded"
	 "Tuned.Spec.async_eshell_one_scan"
	 "Tuned.Spec.async_eshell_first_man_never_waits")
	:level "spec" :deps
	("tuned-async-eshell--execute"
	 "tuned-async-eshell--worker-line-p"
	 "tuned-async-eshell--word" "tuned-async-eshell--offered")
	:fingerprint
	"2790e3454b852e2c7488c17d84b06514fe7b0525a48243c6b28a619a6c60287b")
 (:lisp "tuned-async-eshell--feed" :lean "Tuned.AsyncEshellWorld.feed"
	:theorem "Tuned.AsyncEshellWorld.feed_pieces" :spec
	("Tuned.Spec.async_eshell_screen_ignores_cuts") :level "diff"
	:deps ("tuned-async-eshell--feed") :fingerprint
	"30a05febfe2b8bc1ed0a101f7945c598e944aed8abd8eb1499ffe661c3d22b14")
 (:lisp "tuned-async-eshell--next" :lean "Tuned.AsyncEshellWorld.next"
	:theorem "Tuned.AsyncEshellWorld.next_passes" :spec
	("Tuned.Spec.async_eshell_chain_runs_what_passed"
	 "Tuned.Spec.async_eshell_chain_ends")
	:level "diff" :deps ("tuned-async-eshell--next") :fingerprint
	"bf639cc2f3513c8aac7b65ea15771f1e360751ee8c293209247a9de519fdb049")
 (:lisp "tuned-async-eshell-interrupt" :lean
	"Tuned.AsyncEshellWorld.interrupt" :theorem
	"Tuned.AsyncEshellWorld.interrupt_keeps_an_idle_worker" :spec
	("Tuned.Spec.async_eshell_exported_is_seen"
	 "Tuned.Spec.async_eshell_interrupt_keeps_an_idle_worker"
	 "Tuned.Spec.async_eshell_ctrl_d_never_closes_under_a_program"
	 "Tuned.Spec.async_eshell_transcript_bounded")
	:level "spec" :deps
	("tuned-async-eshell-interrupt" "tuned-async-eshell-quit"
	 "tuned-async-eshell--environment-for"
	 "tuned-async-eshell--insert-transcript")
	:fingerprint
	"694bbf9b5ceb85ad801b800ba5ae0b2ef9887f5777c112faefd70dc93f92baef")
 (:lisp "tuned-async-eshell--scan" :lean "Tuned.AsyncEshellScan.scan"
	:theorem "Tuned.AsyncEshellScan.marks_increase" :spec
	("Tuned.Spec.async_eshell_comment_is_silent"
	 "Tuned.Spec.async_eshell_quotation_is_silent"
	 "Tuned.Spec.async_eshell_escaped_is_silent"
	 "Tuned.Spec.async_eshell_marks_in_order"
	 "Tuned.Spec.async_eshell_uncomment_only_drops")
	:level "diff" :deps
	("tuned-async-eshell--scan" "tuned-async-eshell--uncomment"
	 "tuned-async-eshell--openers" "tuned-async-eshell--closers"
	 "tuned-async-eshell--leads")
	:fingerprint
	"eb1e5d1adcba36c1ba93cd48d52339cea02e000e1adde4085bdf1708b4d2b87d")
 (:lisp "tuned-async-eshell--chain-of" :lean
	"Tuned.AsyncEshellGrammar.apart" :theorem
	"Tuned.AsyncEshellGrammar.apart_is_whole" :spec
	("Tuned.Spec.async_eshell_block_is_one_part"
	 "Tuned.Spec.async_eshell_apart_is_whole"
	 "Tuned.Spec.async_eshell_script_runs_as_sh")
	:level "spec" :deps
	("tuned-async-eshell--chain-of" "tuned-async-eshell--split"
	 "tuned-async-eshell--finished" "tuned-async-eshell--segments")
	:fingerprint
	"9ce7590db8ca4d610a133a2b9d795b04942bb2821bec2c0c757ff1474f1d5d84")
 (:lisp "tuned-async-eshell--worker-line-p" :lean
	"Tuned.AsyncEshellRoute.routeSh" :theorem
	"Tuned.AsyncEshellRoute.sh_lines_go_to_sh" :spec
	("Tuned.Spec.async_eshell_only_eshell_still_reaches"
	 "Tuned.Spec.async_eshell_sh_lines_go_to_sh")
	:level "spec" :deps
	("tuned-async-eshell--worker-line-p"
	 "tuned-async-eshell--sh-syntax-p"
	 "tuned-async-eshell--only-eshell-p"
	 "tuned-async-eshell--state-commands"
	 "tuned-async-eshell--parse" "tuned-async-eshell--words"
	 "tuned-async-eshell--bare" "tuned-async-eshell--closing")
	:fingerprint
	"d6454404899bdd5bec1425e6da2bf55e0b2d7e737c219aaacc0993e8e5b51474")
 (:lisp "tuned-async-eshell--reads-keys-p" :lean
	"Tuned.AsyncEshellInput.reads" :theorem
	"Tuned.AsyncEshellInput.a_dash_reads" :spec
	("Tuned.Spec.async_eshell_options_alone_read"
	 "Tuned.Spec.async_eshell_a_dash_reads"
	 "Tuned.Spec.async_eshell_files_do_not_read"
	 "Tuned.Spec.async_eshell_keyboard_reader_goes_to_sh"
	 "Tuned.Spec.async_eshell_input_from_a_file_goes_to_sh"
	 "Tuned.Spec.async_eshell_nothing_else_moves"
	 "Tuned.Spec.async_eshell_yours_stay")
	:level "diff" :deps
	("tuned-async-eshell--reads-keys-p"
	 "tuned-async-eshell--keys-p" "tuned-async-eshell--cat-args"
	 "tuned-async-eshell--input-file-p")
	:fingerprint
	"3e88f626a83fa8e6491c8022d15e0171df40445f16829e8f8a8b8810e3d34c4a")
 (:lisp "tuned-async-eshell-worker--ends-input-p" :lean
	"Tuned.AsyncEshellScript.endsInput" :theorem
	"Tuned.AsyncEshellScript.a_fed_program_keeps_its_input" :spec
	("Tuned.Spec.async_eshell_unfed_input_ends"
	 "Tuned.Spec.async_eshell_fed_input_stays")
	:level "spec" :deps
	("tuned-async-eshell-worker--ends-input-p"
	 "tuned-async-eshell-worker--note-stage"
	 "tuned-async-eshell-worker--run")
	:fingerprint
	"d43fae689d09c176a61280f7e9edf0a7cbdde5773a4a475694700a812a1f40bd"))
