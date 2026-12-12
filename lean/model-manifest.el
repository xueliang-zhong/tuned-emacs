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
	"c36f2b9301d53aeb5dda67e782f33cf397ce556b28e76bd9b9e928b0c744b324"))
