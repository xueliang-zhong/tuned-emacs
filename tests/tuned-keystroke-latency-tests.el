;;; tuned-keystroke-latency-tests.el --- real key presses answer within 20 ms -*- lexical-binding: t; -*-

;; Run with the profile loaded, since the children start from it:
;;   emacs --batch --init-directory ~/.emacs-profiles/tuned-emacs \
;;     -l ~/.emacs-profiles/tuned-emacs/early-init.el \
;;     -l ~/.emacs-profiles/tuned-emacs/init.el \
;;     -L tests -l tests/tuned-keystroke-latency-tests.el \
;;     -f ert-run-tests-batch-and-exit
;;
;; The command suite (tests/tuned-command-latency-tests.el) calls commands
;; directly.  This one sends key presses, as a user does: evil motions, insert
;; mode typing, scrolling, and word completion with C-n, each key timed until
;; the redisplay is done.  The samples come from tuned-keystroke-latency-sample.el,
;; one child Emacs per sample, and the budget applies to the median
;; (tests/tuned-latency-kit.el).  Linux and macOS only, as the command suite.

;;; Code:

(require 'ert)
(require 'tuned-latency-kit)

(ert-deftest tuned-keystroke-latency-every-key-within-budget ()
  "Each key of each scenario answers within the budget, by median."
  :tags '(:latency)
  (skip-unless (not (eq system-type 'windows-nt)))
  (skip-unless (file-exists-p (expand-file-name "init.el" user-emacs-directory)))
  (let* ((medians (tuned-latency-kit-medians
                   (tuned-latency-kit-run-samples
                    "tuned-keystroke-latency-sample.el")))
         (over (tuned-latency-kit-over-budget medians)))
    (tuned-latency-kit-record "keys" medians)
    (should (> (length medians) 0))
    (when over
      (ert-fail
       (format "%d key(s) over the %d ms budget (median of %d runs):\n%s"
               (length over) (tuned-latency-kit-budget-ms)
               (tuned-latency-kit-runs)
               (tuned-latency-kit-report over))))))

(provide 'tuned-keystroke-latency-tests)
;;; tuned-keystroke-latency-tests.el ends here
