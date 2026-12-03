;;; tuned-spell-tests.el --- tests for the spell checker's doctor -*- lexical-binding: t; -*-

;; Run: emacs -Q --batch -L tuned-emacs/lisp -L tuned-emacs/tests \
;;        -l tuned-emacs/tests/tuned-spell-tests.el -f ert-run-tests-batch-and-exit

(require 'ert)
(require 'cl-lib)

;; The module needs Consult only for the completion UI, which these tests do
;; not use; a stand-in lets the module load in the batch test run.
(unless (featurep 'consult) (provide 'consult))
(require 'tuned-spell)

(ert-deftest tuned-spell-doctor-line-shows-the-version ()
  "The doctor line names the checker, its path and every line of its version."
  (should (equal "ispell     /usr/bin/ispell\n           ispell 3.4\n           extra"
                 (tuned-spell--doctor-line "ispell" "/usr/bin/ispell"
                                                   "ispell 3.4\nextra")))
  (should (equal "ispell     not found"
                 (tuned-spell--doctor-line "ispell" nil ""))))

(ert-deftest tuned-spell-doctor-does-not-block-on-the-checker ()
  "The doctor starts the checker in the background and never calls `call-process'."
  (let (callback started)
    (cl-letf (((symbol-function 'call-process)
               (lambda (&rest _) (error "The doctor must not block on call-process")))
              ((symbol-function 'tuned-spell--program)
               (lambda () "/fake/ispell"))
              ((symbol-function 'executable-find)
               (lambda (&rest _) "/fake/ispell"))
              ((symbol-function 'tuned-async-run)
               (lambda (&rest args)
                 (setq started args)
                 (setq callback (plist-get args :on-done))
                 nil))
              ((symbol-function 'display-buffer) #'ignore))
      (tuned-spell-doctor)
      (with-current-buffer "*tuned-spell-doctor*"
        (should (string-match-p "checking\\.\\.\\." (buffer-string)))
        (should (equal '("/fake/ispell" "--version") (plist-get started :command)))
        (funcall callback "ispell 3.4\n" 0)
        (should (string-match-p "ispell 3.4" (buffer-string)))
        (should-not (string-match-p "checking\\.\\.\\." (buffer-string))))
      (kill-buffer "*tuned-spell-doctor*"))))

(provide 'tuned-spell-tests)
;;; tuned-spell-tests.el ends here
