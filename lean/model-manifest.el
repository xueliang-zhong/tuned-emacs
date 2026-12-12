;;; model-manifest.el --- Lisp-to-Lean model manifest -*- lexical-binding: t; -*-
;; Generated/checked by lean/fingerprint.el.  :level is diff, spec or trusted.
;; The fingerprint covers the root and :deps, without docstrings.

((:lisp "tuned-jobs--truncate" :lean "Tuned.TextWidth.truncate"
	:theorem "Tuned.TextWidth.truncate_width_le" :level "diff"
	:deps ("tuned-jobs--truncate") :fingerprint
	"e1718a51dabadf2f91465920b3d34e287b89b662f1a9979290028d445202454c")
 (:lisp "tuned-completion--pad-right" :lean "Tuned.TextWidth.padRight"
	:theorem "Tuned.TextWidth.padRight_at_least_target" :level
	"diff" :deps ("tuned-completion--pad-right") :fingerprint
	"3bf6c76aaf1be0f686a165982b16f3533bdb13f7c48b86e8c9390502f97c30be")
 (:lisp "tuned-dired-preview--binary-text-p" :lean
	"Tuned.DiredBinary.binaryText" :theorem
	"Tuned.DiredBinary.binary_text_iff" :level "diff" :deps
	("tuned-dired-preview--binary-text-p") :fingerprint
	"e134c0e8a4e546ae21847034c3ba020a2f8d84bc7f75bc772052b0cc6d2eaad6")
 (:lisp "tuned-ivy-orderless-re-builder" :lean
	"Tuned.IvyOrderless.compileNew" :theorem
	"Tuned.IvyOrderless.new_rejects_the_excluded_word" :level
	"spec" :deps ("tuned-ivy-orderless-re-builder") :fingerprint
	"e7d34f4207ae67739bfdbd1461f6f35f9b2fb89acfa7075342fca16be2c57a36")
 (:lisp "tuned-async--queue-start" :lean "Tuned.AsyncQueue.Step"
	:theorem "Tuned.AsyncQueue.at_most_one_live_process" :level
	"diff" :deps
	("tuned-async--queue-start" "tuned-async--queue-request-start"
	 "tuned-async--queue-active-p" "tuned-async--run-drain")
	:fingerprint
	"7395c5dd88d7fd1bdeb8fd3ecf0ee21d6afdedc85245c5049da9fc623f71d9bf")
 (:lisp "tuned-async-queue-push" :lean "Tuned.AsyncQueue.enqueue"
	:theorem "Tuned.AsyncQueue.push_after_polite_clear_waits"
	:level "diff" :deps
	("tuned-async-queue-push" "tuned-async--queue-start"
	 "tuned-async--run-drain")
	:fingerprint
	"bae7f7a593c124eb8546791ceab75ff61b8e2706d7038b8522640ef895364c97")
 (:lisp "tuned-async-queue-clear" :lean "Tuned.AsyncQueue.clear"
	:theorem "Tuned.AsyncQueue.no_clear_twice" :level "diff" :deps
	("tuned-async-queue-clear" "tuned-async--run-drain"
	 "tuned-async-interrupt" "tuned-async-abort")
	:fingerprint
	"ab14ddc47924a3e69e5439ec0e2cde4e5c769c67fe138039fe693bb22fd1098d")
 (:lisp "tuned-completion--wrap-index" :lean "Tuned.WrapIndex.move"
	:theorem "Tuned.WrapIndex.move_bounds" :level "diff" :deps
	("tuned-completion--wrap-index") :fingerprint
	"08117c16fc9a4a520d51f12cb7636ac9280d4c75cdec1df4ac682186d9d8718c")
 (:lisp "tuned-completion--window" :lean
	"Tuned.CompletionWindow.firstRow" :theorem
	"Tuned.CompletionWindow.rows_in_range" :level "diff" :deps
	("tuned-completion--window") :fingerprint
	"333eef86e156ef2bc1ae91649b8a38e9e74145fd7974a7db93fa121cef8368fe"))
