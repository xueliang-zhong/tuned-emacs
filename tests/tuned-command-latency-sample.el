;;; tuned-command-latency-sample.el --- one first-call sample of every command -*- lexical-binding: t; -*-

;; Run by tests/tuned-command-latency-tests.el, once per child process, with
;; TUNED_LATENCY_OUT set to the file to write.  Each command gets the idle
;; step and then one timed call, as a user's first call does.

;;; Code:

(require 'tuned-command-latency-tests)

(let* ((out (or (getenv "TUNED_LATENCY_OUT")
                (error "TUNED_LATENCY_OUT is not set")))
       (root (tuned-git-test-repo))
       (rows nil))
  (unwind-protect
      (dolist (command (seq-remove (lambda (command)
                                     (assq command tuned-command-latency-skipped))
                                   (tuned-command-latency--commands)))
        (tuned-command-latency--idle)
        (push (cons (symbol-name command)
                    (tuned-command-latency--time-ms command root))
              rows))
    (delete-directory root t))
  (with-temp-file out
    (dolist (row (nreverse rows))
      (insert (format "%s\t%.3f\n" (car row) (cdr row))))))

;;; tuned-command-latency-sample.el ends here
