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
	"ed5fac3f3540a002ba60103091b458fde139bcf699020720940f942fa0b4d855")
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
 (:lisp "tuned-completion--compose" :lean "Tuned.OverlayMenu.compose"
	:theorem "Tuned.OverlayMenu.compose_width" :spec
	("Tuned.Spec.completion_covered_line_width"
	 "Tuned.Spec.completion_row_at_column")
	:level "diff" :deps ("tuned-completion--compose") :fingerprint
	"fa62e499ff29a245d7180511be2cabc3652d29bddd9a6b235713399be8685dcf")
 (:lisp "tuned-completion--draw-overlay" :lean
	"Tuned.OverlayMenu.draw" :theorem
	"Tuned.OverlayMenu.draw_moves_nothing" :spec
	("Tuned.Spec.completion_draw_moves_nothing"
	 "Tuned.Spec.completion_draw_keeps_the_rest")
	:level "diff" :deps
	("tuned-completion--draw-overlay"
	 "tuned-completion--line-starts"
	 "tuned-completion--make-overlay")
	:fingerprint
	"2c286d049a63785bd338a370ad38067aff02afdac4c31b8604be639ad7be9409")
 (:lisp "tuned-completion--side" :lean "Tuned.OverlayMenu.side"
	:theorem "Tuned.OverlayMenu.side_fits" :spec
	("Tuned.Spec.completion_side_fits") :level "diff" :deps
	("tuned-completion--side" "tuned-completion--placement")
	:fingerprint
	"0e007b8329386fbcace720c6bdcfe87ba11a53045bd6b1b10651f2691257fbdf")
 (:lisp "tuned-completion--visible-text" :lean
	"Tuned.OverlayMenu.expand" :theorem
	"Tuned.OverlayMenu.expand_has_no_tab" :spec
	("Tuned.Spec.completion_expand_has_no_tab") :level "diff"
	:deps ("tuned-completion--visible-text") :fingerprint
	"2b7ff7e1c3d5aab0d97b336999082b0fc3355e953fb5e0b7e8bcce61055fbc9f")
 (:lisp "tuned-completion--window" :lean
	"Tuned.CompletionWindow.firstRow" :theorem
	"Tuned.CompletionWindow.rows_in_range" :spec
	("Tuned.Spec.completion_rows_in_range") :level "diff" :deps
	("tuned-completion--window" "tuned-completion--show")
	:fingerprint
	"4e32b024fdc58b4763d6fde252a3dc083523c8aaaa58ee283a7903f43451622f")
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
	"8d53e48ae033007621b8799e770b91b85ead1b9f8c055df9534cfc841b9e6cbf")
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
	"bd92493da08cc3518203f974f07ee7b273a2a2722592c4a4f2f12fe04957be32")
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
	"70cd26a64e22756ccf0f204ceab9a289b77fe7c1ad40cc149f7f3efdc0f230a4")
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
	"4fa1d70ebce2fb2b5ca98bf499e498ef4dab6b23a5a392b1876ee125bf71e8f7")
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
	"babc4b952368c414137a91e641c8fca11661a5f5f9ac129db0516e42d92d8d58")
 (:lisp "tuned-tagbar--render" :lean "Tuned.TagbarRefresh.step"
	:theorem "Tuned.TagbarRefresh.step_is_fresh" :spec
	("Tuned.Spec.tagbar_refresh_is_fresh"
	 "Tuned.Spec.tagbar_history_ends_fresh"
	 "Tuned.Spec.tagbar_redraws_iff_changed")
	:level "diff" :deps
	("tuned-tagbar--render" "tuned-tagbar--move-items"
	 "tuned-tagbar--signature-of")
	:fingerprint
	"a303d166a56ff7021b2abab4b8bc8191bd3d3a14f401659d9906f20ea9fa2d40")
 (:lisp "tuned-tagbar--imenu-items" :lean "Tuned.TagbarRefresh.read"
	:theorem "Tuned.TagbarRefresh.read_current" :spec
	("Tuned.Spec.tagbar_index_current"
	 "Tuned.Spec.tagbar_index_asked"
	 "Tuned.Spec.tagbar_large_edit_not_scanned")
	:level "diff" :deps
	("tuned-tagbar--imenu-items" "tuned-tagbar--index-due-p")
	:fingerprint
	"37c41a85dc30bb617647f1acf2003bb243d119b2d3901845fcb95f4e45c460fd")
 (:lisp "tuned-gblame--leader" :lean "Tuned.Gblame.leader" :theorem
	"Tuned.Gblame.leader_settles" :spec
	("Tuned.Spec.blame_leader_settles"
	 "Tuned.Spec.blame_leader_blame_moved"
	 "Tuned.Spec.blame_leader_source_moved"
	 "Tuned.Spec.blame_leader_new_window")
	:level "diff" :deps ("tuned-gblame--leader") :fingerprint
	"724f3ea04d401a17336df701bd18577c26f0d18b8ab38f8de0d3fcb17bf4150f")
 (:lisp "tuned-gblame--header-p" :lean "Tuned.Gblame.hasHeader"
	:theorem "Tuned.Gblame.header_level" :spec
	("Tuned.Spec.blame_header_level") :level "diff" :deps
	("tuned-gblame--header-p") :fingerprint
	"d28f77348b4de313a72a9924c32fd572c9263ad9df121b8c4a31baa6595a7871")
 (:lisp "tuned-gblame--level-rows" :lean "Tuned.Gblame.blameRow"
	:theorem "Tuned.Gblame.rows_level" :spec
	("Tuned.Spec.blame_rows_level") :level "spec" :deps
	("tuned-gblame--level-rows" "tuned-gblame--heights")
	:fingerprint
	"462655df46ed378c19ca0730001d837ab49f6dc2d1c37944ee8efe530695e44e")
 (:lisp "tuned-panel--leave" :lean "Tuned.PanelSettle.settle" :theorem
	"Tuned.PanelSettle.no_tool_in_a_source_window" :spec
	("Tuned.Spec.panel_no_tool_in_a_source_window"
	 "Tuned.Spec.panel_only_panels_are_marked"
	 "Tuned.Spec.panel_a_source_window_stays")
	:level "diff" :deps
	("tuned-panel--leave" "tuned-panel--disown"
	 "tuned-panel--fix-source-windows" "tuned-panel--fix")
	:fingerprint
	"bde1110ef0fc4cad9ef79fcaff69de6523567c1d6fe875255e5ff2d468c3749f")
 (:lisp "tuned-gblame--complete" :lean "Tuned.Gblame.complete"
	:theorem "Tuned.Gblame.complete_porcelain" :spec
	("Tuned.Spec.blame_complete_porcelain") :level "diff" :deps
	("tuned-gblame--complete") :fingerprint
	"0131fe15b5c20285a3ed30be367c4fda78f819087525e5f335409e4f08d96f90")
 (:lisp "tuned-gblame--insert" :lean "Tuned.Gblame.cachedMap" :theorem
	"Tuned.Gblame.cachedMap_eq" :spec
	("Tuned.Spec.blame_cache_changes_nothing") :level "spec" :deps
	("tuned-gblame--insert" "tuned-gblame--format") :fingerprint
	"e99e08447ed1965e0d0403afeb33cc8fed75ff2c28186f75d2c0e792372a4821")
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
	"1f47e93cba52aaf6e07afbb39871dbc123447cfc0113b43820fb0748028cb93c")
 (:lisp "xueliang-org-indent--around" :lean "Tuned.ModelineBusy.fixed"
	:theorem "Tuned.ModelineBusy.fixed_honest" :spec
	("Tuned.Spec.busy_disable_leaves_it_spinning"
	 "Tuned.Spec.busy_major_mode_spins_for_ever"
	 "Tuned.Spec.busy_fixed_honest"
	 "Tuned.Spec.busy_fixed_shows_unfinished")
	:level "diff" :deps
	("xueliang-org-indent--around" "xueliang-org-indent--stop"
	 "xueliang-org-indent--draw"
	 "xueliang-org-indent-spinner-install")
	:fingerprint
	"778e75dc98ac4f334829c2e31ca024288ea6cccc008150212b0ac3c3ea984200")
 (:lisp "tuned-modeline--marks" :lean "Tuned.ModelineBusy.lineEnd"
	:theorem "Tuned.ModelineBusy.all_seen" :spec
	("Tuned.Spec.busy_marks_all_seen"
	 "Tuned.Spec.busy_marks_unchanged_when_it_fits"
	 "Tuned.Spec.busy_marks_idle_is_today"
	 "Tuned.Spec.busy_lighter_is_cut_off")
	:level "diff" :deps
	("tuned-modeline--marks" "tuned-modeline--render"
	 "tuned-modeline--name" "tuned-modeline--columns")
	:fingerprint
	"3d5cdcc1cab52cd7aa2c8186ef87c38e800a30f87e33c4181b832e989074a280")
 (:lisp "tuned-early--silence-native-queue" :lean
	"Tuned.StartupLoads.install" :theorem
	"Tuned.StartupLoads.both_never_compiles" :spec
	("Tuned.Spec.startup_never_compiles"
	 "Tuned.Spec.startup_calls_never_load"
	 "Tuned.Spec.startup_advice_loads_on_a_call"
	 "Tuned.Spec.startup_fset_compiles_after_a_load")
	:level "spec" :deps ("tuned-early--silence-native-queue")
	:fingerprint
	"5262452ee921735e4fd8da95446feaf2038067036671d0dfa71a0d8802fa0b64")
 (:lisp "xueliang-editing-setup" :lean "Tuned.StartupLoads.start"
	:theorem "Tuned.StartupLoads.y_to_eol" :spec
	("Tuned.Spec.startup_y_to_eol"
	 "Tuned.Spec.startup_late_setq_loses_Y")
	:level "spec" :deps ("xueliang-editing-setup") :fingerprint
	"d2871103548079edfbf7bc12ab237326f71609c4f80b03f050a8aa3b0a56383a")
 (:lisp "xueliang-term-completion" :lean "Tuned.StartupLoads.enable"
	:theorem "Tuned.StartupLoads.setq_then_enable" :spec
	("Tuned.Spec.startup_setq_then_enable"
	 "Tuned.Spec.startup_enable_installs_the_hook")
	:level "spec" :deps ("xueliang-term-completion") :fingerprint
	"f1067aa21aa65c3de8a53cebaa195166bd3b206d2bffc85bbcbd9a387466267e")
 (:lisp "tuned-git-gutter--diff" :lean "Tuned.GitGutter.trimmed"
	:theorem "Tuned.GitGutter.trimmed_minimal" :spec
	("Tuned.Spec.gutter_diff_sound"
	 "Tuned.Spec.gutter_diff_minimal"
	 "Tuned.Spec.gutter_no_script_is_cheaper"
	 "Tuned.Spec.gutter_trimmed_sound"
	 "Tuned.Spec.gutter_trimmed_minimal"
	 "Tuned.Spec.gutter_patch_hunks"
	 "Tuned.Spec.gutter_sign_in_range"
	 "Tuned.Spec.gutter_signs_nil_iff")
	:level "diff" :deps
	("tuned-git-gutter--diff" "tuned-git-gutter--myers"
	 "tuned-git-gutter--hunks" "tuned-git-gutter--lines"
	 "tuned-git-gutter--same" "tuned-git-gutter--common-tail"
	 "tuned-git-gutter--line-start-p" "tuned-git-gutter--signs")
	:fingerprint
	"1b6d208ecce6e644ef34adc25939f492cb1701e36f52795294bb3231a53daf08")
 (:lisp "tuned-git-gutter--receive" :lean
	"Tuned.GitGutter.Screen.step" :theorem
	"Tuned.GitGutter.settled_is_current" :spec
	("Tuned.Spec.gutter_settled_is_current"
	 "Tuned.Spec.gutter_late_stamp_stays_stale")
	:level "spec" :deps
	("tuned-git-gutter--receive" "tuned-git-gutter--check"
	 "tuned-git-gutter--request" "tuned-git-gutter--index-stamp")
	:fingerprint
	"525e16318a1dc63c367b6918539c8b313d9a86e1d5b892e67ac4d8dbe887d687")
 (:lisp "tuned-git-status-file-diff" :lean "Tuned.GitLanding.land"
	:theorem "Tuned.GitLanding.unstaged_first" :spec
	("Tuned.Spec.landing_never_another_file"
	 "Tuned.Spec.landing_unstaged_first"
	 "Tuned.Spec.landing_then_staged"
	 "Tuned.Spec.landing_then_untracked"
	 "Tuned.Spec.landing_unlisted_nowhere"
	 "Tuned.Spec.landing_new_folder_is_found"
	 "Tuned.Spec.landing_aim_survives_refreshes"
	 "Tuned.Spec.landing_without_an_aim")
	:level "diff" :deps
	("tuned-git-status-file-diff"
	 "tuned-git-status--aimed-section"
	 "tuned-git-status--aim-at-file"
	 "tuned-git-status--matching-section"
	 "tuned-git-status--restore-point"
	 "tuned-git-status--restore-target")
	:fingerprint
	"e9261ba0e9bfcf267251a43b5c5846dfaa3dd80a60b908499865d467bbbeb743")
 (:lisp "tuned-git-gutter-next-hunk" :lean "Tuned.GitLanding.next"
	:theorem "Tuned.GitLanding.next_moves_down_onto_a_sign" :spec
	("Tuned.Spec.hunk_next_moves_down_onto_a_sign"
	 "Tuned.Spec.hunk_every_change_has_a_stop")
	:level "diff" :deps
	("tuned-git-gutter-next-hunk" "tuned-git-gutter--starts")
	:fingerprint
	"d8953e3939a731322ac1057cfcde3cfe277b86c5b625ef9ca8df3fa0a5f50c70")
 (:lisp "tuned-git-log--chunk" :lean "Tuned.GitLog.step" :theorem
	"Tuned.GitLog.the_newest_run_is_shown" :spec
	("Tuned.Spec.gitlog_chunking_is_irrelevant"
	 "Tuned.Spec.gitlog_drawn_is_a_prefix"
	 "Tuned.Spec.gitlog_lines_round_trip"
	 "Tuned.Spec.gitlog_stale_events_change_nothing"
	 "Tuned.Spec.gitlog_the_newest_run_is_shown"
	 "Tuned.Spec.gitlog_unguarded_shows_old_output")
	:level "diff" :deps
	("tuned-git-log--chunk" "tuned-git-log--split"
	 "tuned-git-log--begin" "tuned-git-log--finish"
	 "tuned-git-log--current-p" "tuned-git-log--insert"
	 "tuned-git-log-refresh")
	:fingerprint
	"28e181d5117401a4fa83f231dd6acdc7b559b1058fa31fe8038e111aa815faf7")
 (:lisp "tuned-git-log--show" :lean "Tuned.GitLog.place" :theorem
	"Tuned.GitLog.editing_windows_are_kept" :spec
	("Tuned.Spec.gitlog_editing_windows_are_kept"
	 "Tuned.Spec.gitlog_at_most_one_bottom_window"
	 "Tuned.Spec.gitlog_shown_is_at_the_bottom")
	:level "diff" :deps ("tuned-git-log--show") :fingerprint
	"4db160fb79bd94fa6fadb1d8a74df9ecdb160bad17fbd9a29e25820d88387eda")
 (:lisp "tuned-perf--gutter-open" :lean "Tuned.GitGutter.Waits.step"
	:theorem "Tuned.GitGutter.waits_are_balanced" :spec
	("Tuned.Spec.gutter_waits_are_balanced"
	 "Tuned.Spec.gutter_a_settled_buffer_is_not_waiting")
	:level "diff" :deps
	("tuned-perf--gutter-open" "tuned-perf--gutter-close"
	 "tuned-perf--gutter-run-around"
	 "tuned-perf--gutter-receive-around")
	:fingerprint
	"ecbe3e7f3b7325dad5be1f1106a07e4b85d763dd549e1967904fa95b7b2fbb80")
 (:lisp "tuned-git-gutter--schedule" :lean
	"Tuned.GitGutter.Timer.step" :theorem
	"Tuned.GitGutter.the_timer_is_exact" :spec
	("Tuned.Spec.gutter_delay_at_most_slow"
	 "Tuned.Spec.gutter_a_slow_buffer_waits"
	 "Tuned.Spec.gutter_the_timer_is_exact"
	 "Tuned.Spec.gutter_first_come_runs_a_slow_buffer_early")
	:level "diff" :deps
	("tuned-git-gutter--schedule" "tuned-git-gutter--delay"
	 "tuned-git-gutter--run" "tuned-git-gutter-fast-delay"
	 "tuned-git-gutter-fast-cost" "tuned-git-gutter-idle-delay")
	:fingerprint
	"3927a4aee82994cca773e32ccc75416aa235e3c8e0d2423d2a6d0e923e394bc7")
 (:lisp "tuned-context--walk" :lean "Tuned.Context.jumps" :theorem
	"Tuned.Context.jumps_are_the_walk" :spec
	("Tuned.Spec.context_mem_open_iff"
	 "Tuned.Spec.context_open_nests"
	 "Tuned.Spec.context_jumps_are_the_walk"
	 "Tuned.Spec.context_cache_is_current"
	 "Tuned.Spec.context_top_alone_goes_stale")
	:level "diff" :deps
	("tuned-context--walk" "tuned-context--skip-p"
	 "tuned-context--definition-p" "tuned-context--chain"
	 "tuned-context--header")
	:fingerprint
	"190e522c10e1d8db3988b772bed5b7855607b785109a85bb672fff225d3d2fc7")
 (:lisp "tuned-context--fit" :lean "Tuned.Context.pass" :theorem
	"Tuned.Context.three_passes_settle" :spec
	("Tuned.Spec.context_three_passes_settle"
	 "Tuned.Spec.context_settled_is_honest")
	:level "spec" :deps
	("tuned-context--fit" "tuned-context--release"
	 "tuned-context--windows" "tuned-context--after-command"
	 "tuned-context--setup")
	:fingerprint
	"8856cb25322e23453cb993f73b0a901e09d4790a8945cb4ee510847eb246ca00")
 (:lisp "tuned-context--after-change" :lean "Tuned.Context.Kept.step"
	:theorem "Tuned.Context.a_look_is_current" :spec
	("Tuned.Spec.context_below_the_top_is_irrelevant"
	 "Tuned.Spec.context_a_look_is_current")
	:level "diff" :deps
	("tuned-context--after-change" "tuned-context--before-change"
	 "tuned-context--for" "tuned-context--bound")
	:fingerprint
	"afbdb334a26d341afb21e9bcb1b6e2386e8758e280d3d1044c0980ab11d5e90e")
 (:lisp "tuned-lean-doc--token-at" :lean "Tuned.LeanDoc.tokenAt"
	:theorem "Tuned.LeanDoc.tokenAt_longest" :spec
	("Tuned.Spec.lean_doc_tokenAt_sound"
	 "Tuned.Spec.lean_doc_tokenAt_longest")
	:level "diff" :deps
	("tuned-lean-doc--token-at" "tuned-lean-doc--bounded-p"
	 "tuned-lean-doc--id-char-p")
	:fingerprint
	"e2f66279bd5ae5f7f6e01499560d39e4c5f91f946e203792efc5197a1a80505a")
 (:lisp "tuned-lean-doc--entries" :lean "Tuned.LeanDoc.entries"
	:theorem "Tuned.LeanDoc.mem_entries" :spec
	("Tuned.Spec.lean_doc_mem_entries"
	 "Tuned.Spec.lean_doc_basic_then_here"
	 "Tuned.Spec.lean_doc_basic_is_first")
	:level "diff" :deps ("tuned-lean-doc--entries") :fingerprint
	"3ef345539de3e9591a916be0f81fec0b4b90d43df09f38d6a9903602f4b3da60")
 (:lisp "tuned-lean-doc--step" :lean "Tuned.LeanDoc.step" :theorem
	"Tuned.LeanDoc.run_ok" :spec
	("Tuned.Spec.lean_doc_run_ok"
	 "Tuned.Spec.lean_doc_prefetch_visit_is_silent"
	 "Tuned.Spec.lean_doc_prefetch_uninstalled_is_left_alone"
	 "Tuned.Spec.lean_doc_prefetch_run_ok"
	 "Tuned.Spec.lean_doc_prefetch_tried_at_most_once")
	:level "diff" :deps ("tuned-lean-doc--step") :fingerprint
	"beeb219bb135c06d2031129b631f4a3a9b5cbc104718832a816a288b4ee16727")
 (:lisp "tuned-lean-doc--nav-step" :lean "Tuned.LeanDocNav.step"
	:theorem "Tuned.LeanDocNav.run_ok" :spec
	("Tuned.Spec.lean_doc_nav_back_undoes_follow"
	 "Tuned.Spec.lean_doc_nav_follows_then_backs"
	 "Tuned.Spec.lean_doc_nav_overtaken_answer_is_dropped"
	 "Tuned.Spec.lean_doc_nav_run_ok")
	:level "diff" :deps ("tuned-lean-doc--nav-step") :fingerprint
	"3341a7288ee82723513dd5171045583b4ab7458ceae92614cfc41006387e33e7")
 (:lisp "tuned-lean-doc--fill" :lean "Tuned.LeanDocFill.join" :theorem
	"Tuned.LeanDocFill.no_line_is_lost" :spec
	("Tuned.Spec.lean_doc_fill_no_line_is_lost"
	 "Tuned.Spec.lean_doc_fill_only_text_is_joined"
	 "Tuned.Spec.lean_doc_fill_colon_keeps_the_break"
	 "Tuned.Spec.lean_doc_fill_nothing_joinable_is_left")
	:level "diff" :deps ("tuned-lean-doc--fill") :fingerprint
	"d0069198f9a48df6d861779a50360388205d95737b28c1fd7a5cd659e5dae7ac")
 (:lisp "tuned-lean-doc--file" :lean "Tuned.LeanDocPrefetch.name"
	:theorem "Tuned.LeanDocPrefetch.changes_keep_the_name" :spec
	("Tuned.Spec.lean_doc_table_changes_keep_the_name"
	 "Tuned.Spec.lean_doc_table_written_stays_found")
	:level "spec" :deps
	("tuned-lean-doc--file" "tuned-lean-doc--script-hash")
	:fingerprint
	"d8021c5dae6d809661a9fbeb043437beda89c30378cd31c696667d53d421c44c")
 (:lisp "tuned-lean-doc--web-step" :lean "Tuned.LeanDocWeb.step"
	:theorem "Tuned.LeanDocWeb.run_ok" :spec
	("Tuned.Spec.lean_doc_web_only_safe_places"
	 "Tuned.Spec.lean_doc_web_press_then_arrived"
	 "Tuned.Spec.lean_doc_web_press_then_failed"
	 "Tuned.Spec.lean_doc_web_run_ok")
	:level "diff" :deps
	("tuned-lean-doc--web-step" "tuned-lean-doc--url"
	 "tuned-lean-doc--safe-p" "tuned-lean-doc--root"
	 "tuned-lean-doc--site")
	:fingerprint
	"ff914cb8b0e45a329168f590aaba1534d45ef2d821884d6dfc327d09031587d5")
 (:lisp "tuned-lean-doc--shown" :lean "Tuned.LeanDocWeb.shown"
	:theorem "Tuned.LeanDocWeb.shown_stays_a_prefix" :spec
	("Tuned.Spec.lean_doc_web_shown_is_url_or_root"
	 "Tuned.Spec.lean_doc_web_press_opens_shown"
	 "Tuned.Spec.lean_doc_web_answer_extends_shown"
	 "Tuned.Spec.lean_doc_web_shown_stays_a_prefix")
	:level "diff" :deps
	("tuned-lean-doc--shown" "tuned-lean-doc--url"
	 "tuned-lean-doc--safe-p" "tuned-lean-doc--root"
	 "tuned-lean-doc--site")
	:fingerprint
	"bde5cc985dd5824cbba197892d3b956151735eb60c2362435f7e45c19f735dff")
 (:lisp "tuned-lean-doc--summary" :lean "Tuned.LeanDocHover.summary"
	:theorem "Tuned.LeanDocHover.summary_sentence" :spec
	("Tuned.Spec.lean_doc_hover_summary_sentence"
	 "Tuned.Spec.lean_doc_hover_summary_short")
	:level "diff" :deps ("tuned-lean-doc--summary") :fingerprint
	"b69fa41ff4bb9a1b143a00e852a589d7eeb7838cc367022508e430f0607d299e")
 (:lisp "tuned-lean-doc--hover-step" :lean "Tuned.LeanDocHover.step"
	:theorem "Tuned.LeanDocHover.check_coherent" :spec
	("Tuned.Spec.lean_doc_hover_check_coherent"
	 "Tuned.Spec.lean_doc_hover_command_coherent"
	 "Tuned.Spec.lean_doc_hover_shows_only_from_a_rest"
	 "Tuned.Spec.lean_doc_hover_waits_only_while_hidden"
	 "Tuned.Spec.lean_doc_hover_stale_rest_does_nothing"
	 "Tuned.Spec.lean_doc_hover_same_place_keeps"
	 "Tuned.Spec.lean_doc_hover_moved_popup_comes_back"
	 "Tuned.Spec.lean_doc_hover_no_loop")
	:level "diff" :deps
	("tuned-lean-doc--hover-step" "tuned-lean-doc--hover-dispatch"
	 "tuned-lean-doc--hover-command" "tuned-lean-doc--hover-check"
	 "tuned-lean-doc--hover-rest" "tuned-lean-doc--hover-watch"
	 "tuned-lean-doc--hover-place"
	 "tuned-lean-doc--hover-place-now"
	 "tuned-lean-doc--hover-leave")
	:fingerprint
	"b014c054a453c773a98820aaecd905eb943fa689f26924185c1720d43e45d21c")
 (:lisp "tuned-elisp-doc--kind" :lean "Tuned.ElispDoc.choose" :theorem
	"Tuned.ElispDoc.plain_never_function" :spec
	("Tuned.Spec.elisp_doc_choose_sound"
	 "Tuned.Spec.elisp_doc_plain_never_function"
	 "Tuned.Spec.elisp_doc_function_first"
	 "Tuned.Spec.elisp_doc_choose_none_iff")
	:level "diff" :deps
	("tuned-elisp-doc--kind" "tuned-elisp-doc--orders")
	:fingerprint
	"0794c9a2fb06fbbf4ce599f25fb6c02b767780a8c147ced48341671771518bed")
 (:lisp "tuned-elisp-doc--cut" :lean "Tuned.ElispDoc.cut" :theorem
	"Tuned.ElispDoc.cut_short" :spec
	("Tuned.Spec.elisp_doc_cut_one_line"
	 "Tuned.Spec.elisp_doc_cut_short"
	 "Tuned.Spec.elisp_doc_cut_fits"
	 "Tuned.Spec.elisp_doc_cut_long")
	:level "diff" :deps ("tuned-elisp-doc--cut") :fingerprint
	"0faeb984aec618a9b5512cdfb7bbe5cebbde930a2d3126cb19f1223a10f9af1a")
 (:lisp "tuned-lean--search-known" :lean "Tuned.LeanHighlight.colored"
	:theorem "Tuned.LeanHighlight.colored_whole" :spec
	("Tuned.Spec.lean_highlight_colored_whole"
	 "Tuned.Spec.lean_highlight_colored_iff"
	 "Tuned.Spec.lean_highlight_runs_alternate"
	 "Tuned.Spec.lean_highlight_runs_flatten")
	:level "diff" :deps
	("tuned-lean--search-known" "tuned-lean--match-keyword"
	 "tuned-lean--match-tactic" "tuned-lean--keyword-regexp"
	 "tuned-lean--tactic-regexp" "tuned-lean--keywords"
	 "tuned-lean--tactics")
	:fingerprint
	"9087720aee115c396505423cd4e36b288878fb2eb1b607d796e051f46d755921")
 (:lisp "tuned-markdown-math--spans" :lean "Tuned.MarkdownMath.scan"
	:theorem "Tuned.MarkdownMath.scan_chars" :spec
	("Tuned.Spec.markdown_math_scan_keeps_the_text"
	 "Tuned.Spec.markdown_math_closed_by_its_opener"
	 "Tuned.Spec.markdown_math_money_is_not_a_formula"
	 "Tuned.Spec.markdown_math_code_opens_nothing")
	:level "diff" :deps
	("tuned-markdown-math--spans" "tuned-markdown-math--opening"
	 "tuned-markdown-math--skip" "tuned-markdown-math--find"
	 "tuned-markdown-math--blank-p")
	:fingerprint
	"4205bcce098f37e0ecb48b806d7746dabb18106be4e174761a968d5276ef1d1a")
 (:lisp "tuned-markdown-math--tokens" :lean
	"Tuned.MarkdownMath.tokens" :theorem
	"Tuned.MarkdownMath.tokens_flatten" :spec
	("Tuned.Spec.markdown_math_tokens_keep_the_formula") :level
	"diff" :deps
	("tuned-markdown-math--tokens"
	 "tuned-markdown-math--token-length"
	 "tuned-markdown-math--blank-p")
	:fingerprint
	"8f52a4752bd0eb05ae50d0934d79b88610b5ab24d230474e7313b29fa7e2dcfa")
 (:lisp "tuned-markdown-math--cut" :lean "Tuned.MarkdownMath.cut"
	:theorem "Tuned.MarkdownMath.cut_join" :spec
	("Tuned.Spec.markdown_math_cells_keep_the_tokens"
	 "Tuned.Spec.markdown_math_cells_end_at_separators")
	:level "diff" :deps ("tuned-markdown-math--cut") :fingerprint
	"25f0660820a9fe36d3240bdceb627b1b57e5111afdfa265d7abbe7d7906ef3be")
 (:lisp "xueliang-pyim-preload" :lean "Tuned.InputMethod.step"
	:theorem "Tuned.InputMethod.never_without_f2" :spec
	("Tuned.Spec.input_never_without_f2"
	 "Tuned.Spec.input_invariant_kept" "Tuned.Spec.input_pops_iff"
	 "Tuned.Spec.input_minibuffer_never_pops"
	 "Tuned.Spec.input_search_never_pops")
	:level "diff" :deps
	("xueliang-pyim-preload" "xueliang-pyim-english-p")
	:fingerprint
	"7885f858320551c8b4cacec3543a367d0372d1799e1bf173815f2ff7b2fff127")
 (:lisp "xueliang-toggle-chinese-input" :lean
	"Tuned.InputMethod.toggle" :theorem
	"Tuned.InputMethod.report_is_want" :spec
	("Tuned.Spec.input_f2_reports_the_choice") :level "diff" :deps
	("xueliang-toggle-chinese-input" "xueliang-chinese-input-p"
	 "xueliang-ime-english")
	:fingerprint
	"b11237807f95b046829e115a0406fb21af417aa4f5647cfad603b72a881b9f88")
 (:lisp "xueliang-ime-english-on-window-change" :lean
	"Tuned.InputMethod.sysStep" :theorem
	"Tuned.InputMethod.cjk_outside_text_was_picked" :spec
	("Tuned.Spec.input_emacs_selects_only_british"
	 "Tuned.Spec.input_cjk_outside_text_was_picked"
	 "Tuned.Spec.input_commands_stay_commands"
	 "Tuned.Spec.input_british_then_pyim_decides")
	:level "spec" :deps
	("xueliang-ime-english-on-window-change"
	 "xueliang-text-state-p" "xueliang-ime-english")
	:fingerprint
	"e9fa13778d5c2c47de92dc52188b22587e71a556b407aa57e9163b9e721df358")
 (:lisp "xueliang-ime-english" :lean "Tuned.InputMethod.selects"
	:theorem "Tuned.InputMethod.selects_only_to_change" :spec
	("Tuned.Spec.input_macism_selects_only_to_change") :level
	"spec" :deps
	("xueliang-ime-english" "xueliang-ime-needs-switch-p"
	 "xueliang-ime-english-source")
	:fingerprint
	"6d7ed3cd83b4003552e1db36c8b046dfeee931c31e0cd66e62cc14f1ffc5e0e5")
 (:lisp "tuned-markdown-math--radicand" :lean
	"Tuned.MarkdownMath.radicand" :theorem
	"Tuned.MarkdownMath.radicand_spec" :spec
	("Tuned.Spec.markdown_math_root_bar_covers_the_braces") :level
	"diff" :deps ("tuned-markdown-math--radicand") :fingerprint
	"342e0cec4c27003d11024dd84627044a04d91caa0ea1cc9ff192ecd29f0ec43a")
 (:lisp "tuned-markdown-math--column" :lean
	"Tuned.MarkdownMath.column" :theorem
	"Tuned.MarkdownMath.column_flat" :spec
	("Tuned.Spec.markdown_math_stack_only_flat_scripts") :level
	"diff" :deps ("tuned-markdown-math--column") :fingerprint
	"7330775ef32c2967d3a85c27c0cb0516a652cf66be818f6b1b2d4aa54ed64f79")
 (:lisp "tuned-markdown-math--stack-width" :lean
	"Tuned.MarkdownMath.stackWidth" :theorem
	"Tuned.MarkdownMath.stack_wide_enough" :spec
	("Tuned.Spec.markdown_math_stack_wide_enough"
	 "Tuned.Spec.markdown_math_infinity_not_narrower")
	:level "diff" :deps
	("tuned-markdown-math--stack-width"
	 "tuned-markdown-math--tenths" "tuned-markdown-math--cover"
	 "tuned-markdown-math--small-glyph-tenths")
	:fingerprint
	"035b39a90b1b57fd9d4eb7e0a6ee2c5a3f56280d42af58039d506a17fc4d6418")
 (:lisp "tuned-markdown-math--root-width" :lean
	"Tuned.MarkdownMath.rootWidth" :theorem
	"Tuned.MarkdownMath.root_wide_enough" :spec
	("Tuned.Spec.markdown_math_root_wide_enough") :level "diff"
	:deps
	("tuned-markdown-math--root-width"
	 "tuned-markdown-math--tenths" "tuned-markdown-math--cover")
	:fingerprint
	"de20ed286509f9301a0be9597dee279b251a28efb5bd19fd8e2baba1ee4d6e7b")
 (:lisp "tuned-markdown-math--vector-geometry" :lean
	"Tuned.MarkdownMath.head" :theorem
	"Tuned.MarkdownMath.arrow_clears" :spec
	("Tuned.Spec.markdown_math_arrow_clears_the_letters") :level
	"diff" :deps ("tuned-markdown-math--vector-geometry")
	:fingerprint
	"c6d5da39ee73008e60ba701fa9dd270aeacd381cd071682cd9ec9ba96fb24f8c")
 (:lisp "tuned-markdown-math--org-marks" :lean
	"Tuned.MarkdownMath.marks" :theorem
	"Tuned.MarkdownMath.marks_plain" :spec
	("Tuned.Spec.markdown_math_org_only_inside_blocks") :level
	"diff" :deps
	("tuned-markdown-math--org-marks"
	 "tuned-markdown-math--org-step"
	 "tuned-markdown-math--org-kind")
	:fingerprint
	"a820ac00ba383fd553bd21f181c4023072b2e36152c5e196d7089a8166c05fe6")
 (:lisp "tuned-markdown-math--org-inside-p" :lean
	"Tuned.MarkdownMath.step" :theorem
	"Tuned.MarkdownMath.run_last" :spec
	("Tuned.Spec.markdown_math_org_nearest_block_line") :level
	"diff" :deps
	("tuned-markdown-math--org-inside-p"
	 "tuned-markdown-math--org-step"
	 "tuned-markdown-math--org-kind"
	 "tuned-markdown-math--plain-line-p"
	 "tuned-markdown-math--next-line"
	 "tuned-markdown-math--fontify")
	:fingerprint
	"4a8d0bf214d6f8d9ab16508c889ebf4bcd01e1839d54a3f49ebb845c7960852f")
 (:lisp "tuned-markdown-math--aligned-layout" :lean
	"Tuned.MarkdownMath.starts" :theorem
	"Tuned.MarkdownMath.starts_apart" :spec
	("Tuned.Spec.markdown_math_aligned_column_fits_its_cells"
	 "Tuned.Spec.markdown_math_aligned_columns_apart"
	 "Tuned.Spec.markdown_math_aligned_cell_in_column")
	:level "diff" :deps
	("tuned-markdown-math--aligned-layout"
	 "tuned-markdown-math--column-widths"
	 "tuned-markdown-math--merge-max"
	 "tuned-markdown-math--starts" "tuned-markdown-math--gap"
	 "tuned-markdown-math--cell-x")
	:fingerprint
	"43b5e0f3863d65eff06a083bcb5c651e41a3aa32aa19a62ab8786e84255d87db")
 (:lisp "tuned-lean--name-parts" :lean "Tuned.LeanJump.parts" :theorem
	"Tuned.LeanJump.parts_plain" :spec
	("Tuned.Spec.lean_jump_parts_plain") :level "diff" :deps
	("tuned-lean--name-parts") :fingerprint
	"6a82da59ed51e515e1749666144a56b06c98f3e44637b50a803c7eec2fce28c7")
 (:lisp "tuned-lean--walk" :lean "Tuned.LeanJump.walk" :theorem
	"Tuned.LeanJump.closed_leaves_no_trace" :spec
	("Tuned.Spec.lean_jump_closed_leaves_no_trace"
	 "Tuned.Spec.lean_jump_full_ends_with_written")
	:level "diff" :deps
	("tuned-lean--walk" "tuned-lean--events"
	 "tuned-lean--map-declarations" "tuned-lean--scope-regexp"
	 "tuned-lean--imenu-regexp" "tuned-lean--declared-name-regexp"
	 "tuned-lean--imenu-keywords" "tuned-lean--imenu-sections")
	:fingerprint
	"4ec2e92aa38ee996d678797c4a2097796d863d56862fe398152fa24bf7990e75")
 (:lisp "tuned-lean--resolve" :lean "Tuned.LeanJump.resolve" :theorem
	"Tuned.LeanJump.resolve_nearest" :spec
	("Tuned.Spec.lean_jump_nearest_namespace_wins") :level "diff"
	:deps ("tuned-lean--resolve" "tuned-lean--nearest")
	:fingerprint
	"2424cfeb0bc344786d442595618a6f87373b932d039f1d3c4ed7c284f622e1e2")
 (:lisp "tuned-lean--lookup" :lean "Tuned.LeanJump.lookup" :theorem
	"Tuned.LeanJump.lookup_whole_first" :spec
	("Tuned.Spec.lean_jump_buffer_first"
	 "Tuned.Spec.lean_jump_every_spelling_reaches"
	 "Tuned.Spec.lean_jump_finds_only_declared")
	:level "diff" :deps
	("tuned-lean--lookup" "tuned-lean--attempts"
	 "tuned-lean--definitions")
	:fingerprint
	"d73c37175ddfe0b813a45e98a1a9ff61a5ab053d579456231ee157c17cf81478")
 (:lisp "tuned-lean--opened" :lean "Tuned.LeanJump.orun" :theorem
	"Tuned.LeanJump.orun_within" :spec
	("Tuned.Spec.lean_jump_open_within_scope"
	 "Tuned.Spec.lean_jump_open_in_ends")
	:level "diff" :deps
	("tuned-lean--opened" "tuned-lean--open-names"
	 "tuned-lean--open-regexp")
	:fingerprint
	"fc08f9edcf7e7e5faffbab8adfe275bb5a09bd223c20a6a2cae55aecc460116d")
 (:lisp "tuned-lean--visible" :lean "Tuned.LeanJump.visible" :theorem
	"Tuned.LeanJump.visible_sound" :spec
	("Tuned.Spec.lean_jump_shows_only_visible"
	 "Tuned.Spec.lean_jump_shows_nearest")
	:level "diff" :deps
	("tuned-lean--visible" "tuned-lean--nearest"
	 "tuned-lean--visible-here" "tuned-lean--definition-at-point")
	:fingerprint
	"5a7f2a6b4140d3c4c6d1de2d8b4c204a6d079d1632c6c3e2a65a95627bfb7225")
 (:lisp "tuned-lean--signature-length" :lean "Tuned.LeanJump.sigLen"
	:theorem "Tuned.LeanJump.sigLen_stops" :spec
	("Tuned.Spec.lean_jump_signature_cuts_at_a_body"
	 "Tuned.Spec.lean_jump_signature_keeps_plain_text")
	:level "diff" :deps ("tuned-lean--signature-length")
	:fingerprint
	"0452ae296b63aaef30e45a1ba2f9954b86f89bf4b94fc4fa49889667e1fcf228")
 (:lisp "tuned-lean--use-syntax" :lean "Tuned.LeanJump.inString"
	:theorem "Tuned.LeanJump.char_literal_opens_nothing" :spec
	("Tuned.Spec.lean_jump_char_literal_opens_nothing"
	 "Tuned.Spec.lean_jump_no_quote_no_change")
	:level "diff" :deps
	("tuned-lean--use-syntax" "tuned-lean--syntax-propertize"
	 "tuned-lean--literal-quote-p")
	:fingerprint
	"20965fc5450b25389aced68ad419e2faf96d075d37676ba21088eb7620c567e6")
 (:lisp "tuned-markdown-math--group-end" :lean
	"Tuned.MarkdownMath.groupEnd" :theorem
	"Tuned.MarkdownMath.groupEnd_closes" :spec
	("Tuned.Spec.markdown_math_group_ends_at_its_brace") :level
	"diff" :deps ("tuned-markdown-math--group-end") :fingerprint
	"df920549f4534144496a4c9925a643f17e867fccdb829e250dce799c860ad5cc")
 (:lisp "tuned-markdown-math--under-geometry" :lean
	"Tuned.MarkdownMath.under" :theorem
	"Tuned.MarkdownMath.under_stacked" :spec
	("Tuned.Spec.markdown_math_underbrace_wide_enough"
	 "Tuned.Spec.markdown_math_underbrace_stacked")
	:level "diff" :deps
	("tuned-markdown-math--under-geometry"
	 "tuned-markdown-math--cover")
	:fingerprint
	"aa8d0254c50bee44c27a01eecba3752896c34a978742d3636c1ae9d7065a6244")
 (:lisp "tuned-markdown-math--arrows" :lean
	"Tuned.MarkdownMath.arrows" :theorem
	"Tuned.MarkdownMath.arrows_once" :spec
	("Tuned.Spec.markdown_math_arrows_listed_once") :level "diff"
	:deps ("tuned-markdown-math--arrows") :fingerprint
	"65985f8cc2fe151a5249dedc56b4ede744e2a9c505836b15659290f7f564a738")
 (:lisp "tuned-lean--meaning" :lean "Tuned.LeanJump.meaning" :theorem
	"Tuned.LeanJump.visible_definition_wins" :spec
	("Tuned.Spec.lean_jump_no_name_is_syntax"
	 "Tuned.Spec.lean_jump_keyword_is_syntax"
	 "Tuned.Spec.lean_jump_tactic_head_is_syntax"
	 "Tuned.Spec.lean_jump_visible_definition_wins"
	 "Tuned.Spec.lean_jump_jump_kept"
	 "Tuned.Spec.lean_jump_syntax_has_a_reason")
	:level "diff" :deps
	("tuned-lean--meaning" "tuned-lean--meaning-at-point"
	 "tuned-lean--known-word-p" "tuned-lean-jump-or-doc"
	 "tuned-lean-doc--hover-at")
	:fingerprint
	"89c4efa8b4c363c06191a7598f1d468c98a5a4ec494dd797414506b377917ac2")
 (:lisp "tuned-lean-lens--pick" :lean "Tuned.LeanLens.pick" :theorem
	"Tuned.LeanLens.pick_sound" :spec
	("Tuned.Spec.lens_pick_sound" "Tuned.Spec.lens_line_wins"
	 "Tuned.Spec.lens_pick_current")
	:level "diff" :deps
	("tuned-lean-lens--pick" "tuned-lean-lens--pick-now"
	 "tuned-lean-lens--here" "tuned-lean-lens--le"
	 "tuned-lean-lens--lt" "tuned-lean-lens--has"
	 "tuned-lean-lens--best" "tuned-lean-lens--span-start"
	 "tuned-lean-lens--span-stop")
	:fingerprint
	"e31db41ed6106eb202714d21a9931088d9afbb59cb7b6fce97b9498eabfaa4f6")
 (:lisp "tuned-lean-lens--after" :lean "Tuned.LeanLens.after" :theorem
	"Tuned.LeanLens.goals_are_current" :spec
	("Tuned.Spec.lens_goals_are_current"
	 "Tuned.Spec.lens_before_is_current")
	:level "diff" :deps
	("tuned-lean-lens--after" "tuned-lean-lens--clean"
	 "tuned-lean-lens--past" "tuned-lean-lens--meets"
	 "tuned-lean-lens--tactic-text" "tuned-lean-lens--text")
	:fingerprint
	"aa9cfd9f02009c74e2d98247927419b30a45e82d062e2fcf74153b1d0855388b")
 (:lisp "tuned-lean-lens--step" :lean "Tuned.LeanLens.step" :theorem
	"Tuned.LeanLens.table_agrees" :spec
	("Tuned.Spec.lens_table_agrees") :level "diff" :deps
	("tuned-lean-lens--step" "tuned-lean-lens--lower"
	 "tuned-lean-lens--changed" "tuned-lean-lens--place"
	 "tuned-lean-lens--finish")
	:fingerprint
	"16b20c0129f3fe315a7d060b4264808dfc4451b30b4cfec37feaca6710201978")
 (:lisp "tuned-lean-lens--chain" :lean "Tuned.LeanLens.chain" :theorem
	"Tuned.LeanLens.chain_connected" :spec
	("Tuned.Spec.lens_chain_connected") :level "diff" :deps
	("tuned-lean-lens--chain" "tuned-lean-lens--chains")
	:fingerprint
	"05b8be91915b3590cec244f2f70e4e0bb4a74565b7b2ab9a07781577c2065011")
 (:lisp "tuned-lean-lens--shown" :lean "Tuned.LeanLens.shown" :theorem
	"Tuned.LeanLens.shown_internal" :spec
	("Tuned.Spec.lens_shown_internal"
	 "Tuned.Spec.lens_operator_alone_hidden")
	:level "diff" :deps
	("tuned-lean-lens--shown" "tuned-lean-lens--internal-p")
	:fingerprint
	"dec0345af8249607c26d57079706474d4bac4f729cacb09425e6cfe206c6edf3")
 (:lisp "tuned-lean-lens--pick-macro" :lean "Tuned.LeanLens.pickMacro"
	:theorem "Tuned.LeanLens.pickMacro_sound" :spec
	("Tuned.Spec.lens_pick_macro_sound") :level "diff" :deps
	("tuned-lean-lens--pick-macro" "tuned-lean-lens--le"
	 "tuned-lean-lens--lt" "tuned-lean-lens--has"
	 "tuned-lean-lens--best" "tuned-lean-lens--span-start"
	 "tuned-lean-lens--span-stop")
	:fingerprint
	"57f041b639ab69d9a973866e819b566ec6c0df6ab0ef45e3ed853095780aa050")
 (:lisp "tuned-lean-lens--fresh" :lean "Tuned.LeanLens.fresh" :theorem
	"Tuned.LeanLens.fresh_iff" :spec ("Tuned.Spec.lens_fresh_iff")
	:level "diff" :deps ("tuned-lean-lens--fresh") :fingerprint
	"e54d3ccda26e702ddbcfb2fb9839d6d209f91f48814b39a3c5ce35dfe56d9f7f")
 (:lisp "tuned-lean-lens--result" :lean "Tuned.LeanLens.result"
	:theorem "Tuned.LeanLens.hidden_iff" :spec
	("Tuned.Spec.lens_hidden_iff"
	 "Tuned.Spec.lens_changed_differs")
	:level "diff" :deps
	("tuned-lean-lens--result" "tuned-lean-lens--block-p"
	 "tuned-lean-lens--tactic-text")
	:fingerprint
	"cf3855209eaf1fe8b9d3b128d8294993b0b921d289d67cb92e3361c2b7cc1510")
 (:lisp "tuned-lean-lens--mix" :lean "Tuned.LeanLens.mix" :theorem
	"Tuned.LeanLens.mix_between" :spec
	("Tuned.Spec.lens_mix_between") :level "diff" :deps
	("tuned-lean-lens--mix" "tuned-lean-lens--paint") :fingerprint
	"db40857028ee5bcc99008a799cb4868f9dba8d90902f8548742d2f7d7ce39e02")
 (:lisp "tuned-lean-lens--verdict" :lean "Tuned.LeanLens.verdict"
	:theorem "Tuned.LeanLens.proved_sound" :spec
	("Tuned.Spec.lens_proved_sound"
	 "Tuned.Spec.lens_sorry_never_proved")
	:level "diff" :deps
	("tuned-lean-lens--verdict" "tuned-lean-lens--declaration"
	 "tuned-lean-lens--verdict-text"
	 "tuned-lean-lens--standard-axioms")
	:fingerprint
	"b67fe3bb2f6798118f41d077a52fb29444b605612a00e9e0ae9bc69d11180dbd")
 (:lisp "tuned-lean-lens--closes" :lean "Tuned.LeanLens.closes"
	:theorem "Tuned.LeanLens.closes_sound" :spec
	("Tuned.Spec.lens_closes_sound" "Tuned.Spec.lens_one_end")
	:level "diff" :deps
	("tuned-lean-lens--closes" "tuned-lean-lens--end-text"
	 "tuned-lean-lens--block-p" "tuned-lean-lens--short")
	:fingerprint
	"728230784499677624e21029a47db768f6ff5bc75bb746a771b2f78f0b2e26f5")
 (:lisp "tuned-lean-lens--mark" :lean "Tuned.LeanLens.mark" :theorem
	"Tuned.LeanLens.mark_within" :spec
	("Tuned.Spec.lens_mark_within" "Tuned.Spec.lens_mark_exact")
	:level "diff" :deps
	("tuned-lean-lens--mark" "tuned-lean-lens--line-text")
	:fingerprint
	"475773bb2e615ee6bdfd154bab5d306ba1e9130b5f346355c9e590416ffe0bb5")
 (:lisp "tuned-lean-doc--hover-mute" :lean "Tuned.LeanDocHover.mute"
	:theorem "Tuned.LeanDocHover.mute_hides" :spec
	("Tuned.Spec.lean_doc_hover_mute_hides"
	 "Tuned.Spec.lean_doc_hover_mute_forgets"
	 "Tuned.Spec.lean_doc_hover_mute_nowhere"
	 "Tuned.Spec.lean_doc_hover_mute_shows_only_a_word")
	:level "diff" :deps
	("tuned-lean-doc--hover-mute" "tuned-lean-doc-hover-dismiss")
	:fingerprint
	"8aa0a885ec3e62bcca518c29d5dc33c9ba8bc472f6075b3f203704ee4f8f2cba")
 (:lisp "tuned-lean-lens--starts-on-visit" :lean
	"Tuned.LeanLens.startsOnVisit" :theorem
	"Tuned.LeanLens.visit_reads_once" :spec
	("Tuned.Spec.lens_visit_reads_once"
	 "Tuned.Spec.lens_visit_then_no_more")
	:level "diff" :deps
	("tuned-lean-lens--starts-on-visit"
	 "tuned-lean-lens-auto-read")
	:fingerprint
	"ef119dea0fe396a227a119d35741a8024222128a94c6991b15689f223eb3035d")
 (:lisp "tuned-lean-lens--reruns-on-save" :lean
	"Tuned.LeanLens.rerunsOnSave" :theorem
	"Tuned.LeanLens.save_rereads_only_what_was_read" :spec
	("Tuned.Spec.lens_save_rereads_only_what_was_read"
	 "Tuned.Spec.lens_save_quiet_when_off_and_closed")
	:level "diff" :deps
	("tuned-lean-lens--reruns-on-save" "tuned-lean-lens--saved")
	:fingerprint
	"7f952dd8127ccffd343480f63ee7a4b82f24ca3340f6aebadb0b57fd475bb926")
 (:lisp "tuned-lean--jobs-begin" :lean "Tuned.LeanSpin.begin" :theorem
	"Tuned.LeanSpin.begin_spins" :spec
	("Tuned.Spec.lean_spin_begin_spins"
	 "Tuned.Spec.lean_spin_begin_idempotent"
	 "Tuned.Spec.lean_spin_begin_other_buffer")
	:level "diff" :deps
	("tuned-lean--jobs-begin" "tuned-lean--job-begin"
	 "tuned-lean--job-sync")
	:fingerprint
	"565ad4e6bd4202ede411cb50b28135e4c8ba917ea080052d0c181a0e8936bc28")
 (:lisp "tuned-lean--jobs-finish" :lean "Tuned.LeanSpin.finish"
	:theorem "Tuned.LeanSpin.finish_stops_the_last" :spec
	("Tuned.Spec.lean_spin_finish_stops_the_last"
	 "Tuned.Spec.lean_spin_finish_keeps_the_others"
	 "Tuned.Spec.lean_spin_finish_other_buffer")
	:level "diff" :deps
	("tuned-lean--jobs-finish" "tuned-lean--job-end") :fingerprint
	"68cccd6de3cfd8081fa9393797ebe5dfa26438015006971540ceceb87237faa9")
 (:lisp "tuned-lean--spinning-among" :lean
	"Tuned.LeanSpin.spinningAmong" :theorem
	"Tuned.LeanSpin.idle_does_not_spin" :spec
	("Tuned.Spec.lean_spin_idle_does_not_spin") :level "diff"
	:deps ("tuned-lean--spinning-among") :fingerprint
	"07682912abbf94086de867510fb2e662b9de1a3271f4e7207a8e7a6a14d410c4")
 (:lisp "tuned-lean-lens--reading-p" :lean "Tuned.LeanLens.reading"
	:theorem "Tuned.LeanLens.start_reads" :spec
	("Tuned.Spec.lens_start_reads" "Tuned.Spec.lens_done_stops"
	 "Tuned.Spec.lens_edit_keeps_reading")
	:level "spec" :deps
	("tuned-lean-lens--reading-p" "tuned-lean-lens--animate")
	:fingerprint
	"00a198e91d5e916bac8599cb478cb65e89562f195bb496f6f3c1b8f3f6cf29e7")
 (:lisp "tuned-lean-lens--statement-shown" :lean
	"Tuned.LeanLens.statementShown" :theorem
	"Tuned.LeanLens.statement_only_when_nothing_else" :spec
	("Tuned.Spec.lens_statement_only_when_nothing_else"
	 "Tuned.Spec.lens_statement_when_nothing_else")
	:level "diff" :deps
	("tuned-lean-lens--statement-shown"
	 "tuned-lean-lens--statement-text")
	:fingerprint
	"dd6c264f74b73432ea9672f1e9ee5a187ac0725b3af4889339769750a8f8a8c9")
 (:lisp "tuned-lean-lens--suggestion" :lean
	"Tuned.LeanLens.suggestionFor" :theorem
	"Tuned.LeanLens.suggestion_at_start" :spec
	("Tuned.Spec.lens_suggestion_at_start"
	 "Tuned.Spec.lens_no_suggestion_elsewhere")
	:level "diff" :deps
	("tuned-lean-lens--suggestion"
	 "tuned-lean-lens--suggestion-text")
	:fingerprint
	"5167dbd260c197d7fb344c490701004121b1a86db2a9eebaba490926a1fa47a2")
 (:lisp "tuned-lean-lens--toggle-fold" :lean
	"Tuned.LeanLens.toggleFold" :theorem
	"Tuned.LeanLens.toggle_flips" :spec
	("Tuned.Spec.lens_toggle_flips" "Tuned.Spec.lens_toggle_other"
	 "Tuned.Spec.lens_toggle_twice")
	:level "diff" :deps
	("tuned-lean-lens--toggle-fold" "tuned-lean-lens-toggle")
	:fingerprint
	"bbcfccb71711a6110fe145df7775b1572c715cffaec99aa70d48fa829c3c0e9f")
 (:lisp "tuned-lean-lens--toggle-all-folds" :lean
	"Tuned.LeanLens.toggleAllFolds" :theorem
	"Tuned.LeanLens.all_open" :spec
	("Tuned.Spec.lens_all_open" "Tuned.Spec.lens_all_shut"
	 "Tuned.Spec.lens_all_other")
	:level "diff" :deps
	("tuned-lean-lens--toggle-all-folds"
	 "tuned-lean-lens-toggle-all")
	:fingerprint
	"3d51392602bb409d5f02d9c16d1700e3b2105259da789a072b592787763357c9")
 (:lisp "tuned-lean-lens--section-at" :lean "Tuned.LeanLens.sectionAt"
	:theorem "Tuned.LeanLens.sectionAt_contains" :spec
	("Tuned.Spec.lens_section_at_contains"
	 "Tuned.Spec.lens_section_at_none")
	:level "diff" :deps
	("tuned-lean-lens--section-at" "tuned-lean-lens--highlight")
	:fingerprint
	"0624f64119deda787fa4b42cbacb48c29d36f11a0fa021ce7ad8f7371e8e39c8")
 (:lisp "tuned-lean-doc--uses-popup" :lean
	"Tuned.LeanDocHover.usesPopup" :theorem
	"Tuned.LeanDocHover.echo_never_a_popup" :spec
	("Tuned.Spec.lean_doc_hover_echo_never_a_popup"
	 "Tuned.Spec.lean_doc_hover_popup_needs_all")
	:level "diff" :deps
	("tuned-lean-doc--uses-popup"
	 "tuned-lean-doc--hover-positioned-p"
	 "tuned-lean-doc--hover-echo-line")
	:fingerprint
	"712df57c2e20064b1822aaa2557e14b4931dc4974554580fb0e70d5ede9d9887")
 (:lisp "tuned-lean-lens--local-type" :lean "Tuned.LeanLens.localType"
	:theorem "Tuned.LeanLens.goals_hide_the_statement" :spec
	("Tuned.Spec.lens_goals_hide_the_statement"
	 "Tuned.Spec.lens_statement_when_goals_lack")
	:level "diff" :deps
	("tuned-lean-lens--local-type" "tuned-lean-lens--hyp-for"
	 "tuned-lean-lens-local-at-point")
	:fingerprint
	"061710ec8379960c919e68d5b324a909859b8f6926e366c668023858ab533772")
 (:lisp "tuned-lean-lens--hyp-for" :lean "Tuned.LeanLens.hypFor"
	:theorem "Tuned.LeanLens.hypFor_sound" :spec
	("Tuned.Spec.lens_hyp_for_sound"
	 "Tuned.Spec.lens_hyp_for_none")
	:level "diff" :deps ("tuned-lean-lens--hyp-for") :fingerprint
	"96ff23731b06cdfda02137f23a7311666dc62ace73dbaf03765e75f2d207f9c4")
 (:lisp "tuned-lean-lens--roles" :lean "Tuned.LeanLens.roleKind"
	:theorem "Tuned.LeanLens.roleKind_injective" :spec
	("Tuned.Spec.lens_role_kind_injective"
	 "Tuned.Spec.lens_hidden_by_kind"
	 "Tuned.Spec.lens_fold_isolated"
	 "Tuned.Spec.lens_fold_hides_its_role")
	:level "spec" :deps
	("tuned-lean-lens--roles" "tuned-lean-lens--role-kind")
	:fingerprint
	"d1a65f6813f30fa73ca601b6dd6c842b0ca803a8ea4cf5419c7c6c82461266c2")
 (:lisp "tuned-dired--reveal-plan" :lean "Tuned.DiredReveal.plan"
	:theorem "Tuned.DiredReveal.unlisted_focuses" :spec
	("Tuned.Spec.reveal_unlisted_focuses"
	 "Tuned.Spec.reveal_listed_found_gotos"
	 "Tuned.Spec.reveal_listed_missing_leaves_point"
	 "Tuned.Spec.reveal_plan_sound"
	 "Tuned.Spec.reveal_missing_never_acts"
	 "Tuned.Spec.reveal_center_only_with_an_action")
	:level "diff" :deps ("tuned-dired--reveal-plan") :fingerprint
	"aa15777a81e873b16181a4903a6ba97f6c5d15ea268724db662b35b402206b3a")
 (:lisp "tuned-lean-lens--steps" :lean "Tuned.LeanLens.stepsFor"
	:theorem "Tuned.LeanLens.steps_for_sound" :spec
	("Tuned.Spec.lens_steps_sound"
	 "Tuned.Spec.lens_steps_complete" "Tuned.Spec.lens_steps_none")
	:level "diff" :deps
	("tuned-lean-lens--steps" "tuned-lean-lens--steps-text")
	:fingerprint
	"69484565ccfe3b4281b755c3bfb41a7173b8c58f0cbda9ac16c22b7489e93e5c")
 (:lisp "tuned-lean-lens--entries" :lean "Tuned.LeanLensOmega.groups"
	:theorem "Tuned.LeanLensOmega.groups_flatten" :spec
	("Tuned.Spec.lens_groups_flatten"
	 "Tuned.Spec.lens_groups_nonempty"
	 "Tuned.Spec.lens_groups_tail_cont"
	 "Tuned.Spec.lens_groups_head_free")
	:level "diff" :deps
	("tuned-lean-lens--entries" "tuned-lean-lens--groups")
	:fingerprint
	"49067cc3efcbb79ded4fd022a8703510fc34ab71ab2c394037cd56b14152c789")
 (:lisp "tuned-lean-lens--differing" :lean
	"Tuned.LeanLensOmega.differing" :theorem
	"Tuned.LeanLensOmega.differing_sub" :spec
	("Tuned.Spec.lens_differing_sub"
	 "Tuned.Spec.lens_differing_keeps_heads"
	 "Tuned.Spec.lens_differing_nonempty"
	 "Tuned.Spec.lens_shown_new" "Tuned.Spec.lens_shown_all")
	:level "diff" :deps
	("tuned-lean-lens--differing" "tuned-lean-lens--entries"
	 "tuned-lean-lens--groups")
	:fingerprint
	"ecba4be11dcc0d3c9fb220634ddc7428eef7e1f8e37a461c51e450c5d108ab8d")
 (:lisp "tuned-lean-lens--number" :lean "Tuned.LeanLensOmega.number"
	:theorem "Tuned.LeanLensOmega.number_paren" :spec
	("Tuned.Spec.lens_number_paren" "Tuned.Spec.lens_digits_nodup")
	:level "diff" :deps
	("tuned-lean-lens--number" "tuned-lean-lens--digits")
	:fingerprint
	"52e0ad2eb1cc236b269f70de4d3ddeb33605666f966cf55c3859a79880ebd069")
 (:lisp "tuned-lean-lens--split-top" :lean
	"Tuned.LeanLensOmega.splitTop" :theorem
	"Tuned.LeanLensOmega.splitRaw_join" :spec
	("Tuned.Spec.lens_split_join") :level "diff" :deps
	("tuned-lean-lens--split-top") :fingerprint
	"fba441dace13c931b367aec1b9fd6f6f44a484ae8b8aa81741074bc6f6aff2d7")
 (:lisp "tuned-lean-lens--linear" :lean "Tuned.LeanLensOmega.linear"
	:theorem "Tuned.LeanLensOmega.terms_value" :spec
	("Tuned.Spec.lens_terms_value" "Tuned.Spec.lens_terms_nonzero"
	 "Tuned.Spec.lens_piece_faithful")
	:level "diff" :deps
	("tuned-lean-lens--linear" "tuned-lean-lens--terms"
	 "tuned-lean-lens--render")
	:fingerprint
	"fd8d8aa2abf0d0c4f61a2259423005e54e38d88793190a0faf7e31e41515e37b")
 (:lisp "tuned-lean-lens--omega-constraint" :lean
	"Tuned.LeanLensOmega.constraint" :theorem
	"Tuned.LeanLensOmega.read_get" :spec
	("Tuned.Spec.lens_read_length" "Tuned.Spec.lens_read_get"
	 "Tuned.Spec.lens_read_const")
	:level "diff" :deps
	("tuned-lean-lens--omega-constraint" "tuned-lean-lens--linear"
	 "tuned-lean-lens--terms" "tuned-lean-lens--render")
	:fingerprint
	"3a8ea721a794106beab2d1ca078c4400c5427a57a18924d9b10a8fbdb0c6a88e")
 (:lisp "tuned-lean-lens--omega-vectors" :lean
	"Tuned.LeanLensOmega.vectors" :theorem
	"Tuned.LeanLensOmega.scan_raw" :spec
	("Tuned.Spec.lens_scan_raw") :level "diff" :deps
	("tuned-lean-lens--omega-vectors" "tuned-lean-lens--linear"
	 "tuned-lean-lens--terms" "tuned-lean-lens--render")
	:fingerprint
	"72ffe1b6b9b5cafc3274d53157f4db534d2c256c855342ebf02d7d8f89bc9f8c")
 (:lisp "tuned-lean-lens--omega-facts" :lean
	"Tuned.LeanLensOmega.factsOf" :theorem
	"Tuned.LeanLensOmega.facts_named" :spec
	("Tuned.Spec.lens_isort_sorted" "Tuned.Spec.lens_mem_isort")
	:level "diff" :deps
	("tuned-lean-lens--omega-facts" "tuned-lean-lens--number"
	 "tuned-lean-lens--digits")
	:fingerprint
	"1aaccce1717cd668dae64bde42c78844addb2a8a15786b5ddd0e2101094fc1dc")
 (:lisp "tuned-lean-lens--enter" :lean "Tuned.LeanLensOmega.enter"
	:theorem "Tuned.LeanLensOmega.case_forgotten" :spec
	("Tuned.Spec.lens_settle_prefix"
	 "Tuned.Spec.lens_settle_sorted"
	 "Tuned.Spec.lens_case_forgotten")
	:level "diff" :deps ("tuned-lean-lens--enter") :fingerprint
	"20526444f55e57984a2c531bf9295fdc4752e21db070852f1821afd6dc5ef8cf")
 (:lisp "tuned-lean-lens--omega-text-of" :lean
	"Tuned.LeanLensOmega.omegaText" :theorem
	"Tuned.LeanLensOmega.step_out_prefix" :spec
	("Tuned.Spec.lens_omega_step_keeps_out") :level "diff" :deps
	("tuned-lean-lens--omega-text-of" "tuned-lean-lens--groups"
	 "tuned-lean-lens--enter" "tuned-lean-lens--omega-gather"
	 "tuned-lean-lens--omega-atoms"
	 "tuned-lean-lens--omega-plain-p"
	 "tuned-lean-lens--omega-constraint"
	 "tuned-lean-lens--omega-vectors"
	 "tuned-lean-lens--omega-facts" "tuned-lean-lens--number"
	 "tuned-lean-lens--digits" "tuned-lean-lens--linear"
	 "tuned-lean-lens--terms" "tuned-lean-lens--render"
	 "tuned-lean-lens--split-top")
	:fingerprint
	"9e541769981c7345d3ca908d386742a985e0db43d6ddb97a63552d84f3a27aed")
 (:lisp "tuned-lean-lens--layout" :lean "Tuned.LeanLensOmega.layout"
	:theorem "Tuned.LeanLensOmega.layout_ordered" :spec
	("Tuned.Spec.lens_layout_ordered"
	 "Tuned.Spec.lens_layout_nodup"
	 "Tuned.Spec.lens_layout_suggestion_needs_goals"
	 "Tuned.Spec.lens_layout_after_needs_change"
	 "Tuned.Spec.lens_layout_unread_stale_failed")
	:level "diff" :deps
	("tuned-lean-lens--layout" "tuned-lean-lens--tactic-text"
	 "tuned-lean-lens--steps-text"
	 "tuned-lean-lens--suggestion-text")
	:fingerprint
	"44b6d68756afe6e51382a9407b9cb02a9860328ab7ea68db7dc4d824f47618cb")
 (:lisp "tuned-windows-buffer-role" :lean "Tuned.WindowRole.role"
	:theorem "Tuned.WindowRole.role_of_first" :spec
	("Tuned.Spec.window_role_of_first"
	 "Tuned.Spec.window_tool_mode_not_source"
	 "Tuned.Spec.window_source_is_source")
	:level "diff" :deps
	("tuned-windows-buffer-role" "tuned-windows-source-buffer-p"
	 "tuned-windows--tools")
	:fingerprint
	"fad88e2390ec9f3fd3319f8ae89de612bd0aab77de9890200364531dd0e274cb")
 (:lisp "tuned-spinner-draw-center" :lean "Tuned.CenterLoader.pad"
	:theorem "Tuned.CenterLoader.centred" :spec
	("Tuned.Spec.center_loader_fits"
	 "Tuned.Spec.center_loader_centred"
	 "Tuned.Spec.center_loader_wide_starts_at_edge"
	 "Tuned.Spec.center_loader_row_on_screen")
	:level "diff" :deps ("tuned-spinner-draw-center") :fingerprint
	"b386d7f5870a15c0db69ed7bd72f030d5d3c43a105a5e5ab9fde0e5af8970f3d")
 (:lisp "tuned-async-evaluate--choose-program" :lean
	"Tuned.AsyncProgram.choose" :theorem
	"Tuned.AsyncProgram.fast_symbols" :spec
	("Tuned.Spec.async_program_symbols"
	 "Tuned.Spec.async_program_definitions"
	 "Tuned.Spec.async_program_readable"
	 "Tuned.Spec.async_program_emacs_unless_asked"
	 "Tuned.Spec.async_program_fits_iff")
	:level "diff" :deps
	("tuned-async-evaluate--choose-program"
	 "tuned-async-evaluate--fits-p"
	 "tuned-async-evaluate--symbol-ok-p"
	 "tuned-async-evaluate--new-name-p"
	 "tuned-async-evaluate--fast-reserved"
	 "tuned-async-evaluate--fast-names")
	:fingerprint
	"ffab26dcc4fafaec9087ac9b99513d512326d92bb3892f647050c7aa821982c0"))
