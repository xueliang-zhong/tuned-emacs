;;; tuned-spell-tests.el --- tests for the spell checker's doctor -*- lexical-binding: t; -*-

;; Run: emacs -Q --batch -L tuned-emacs/lisp -L tuned-emacs/tests \
;;        -l tuned-emacs/tests/tuned-spell-tests.el -f ert-run-tests-batch-and-exit

(require 'ert)
(require 'cl-lib)

;; The module needs Consult only for the completion UI, which these tests do
;; not use; a stand-in lets the module load in the batch test run.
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

;; Proved in lean/Tuned/SpellLocate.lean: a word is found as a whole symbol,
;; then as a whole word, and only then as plain text.
(ert-deftest tuned-spell-locate-finds-the-word-not-a-substring-of-another ()
  "`foo' in `foo-bar' is not found inside the earlier `snafoo'."
  (with-temp-buffer
    (emacs-lisp-mode)
    (insert "snafoo foo-bar\n")
    (let ((entries (tuned-spell--locate-words '("foo") (current-buffer)
                                              (point-min) (point-max))))
      (should (= (length entries) 1))
      (should (= (plist-get (car entries) :pos) 8)))))

(ert-deftest tuned-spell-locate-keeps-words-of-punctuation-and-skips-missing ()
  (with-temp-buffer
    (insert "a -- b\nword here\n")
    (let ((entries (tuned-spell--locate-words '("--" "word" "absent" "here")
                                              (current-buffer)
                                              (point-min) (point-max))))
      (should (equal (mapcar (lambda (e) (plist-get e :word)) entries)
                     '("--" "word" "here")))
      (should (equal (mapcar (lambda (e) (plist-get e :pos)) entries)
                     '(3 8 13))))))

(ert-deftest tuned-spell-locate-reports-the-lines-of-a-narrowed-buffer ()
  "The line is the buffer's own, not counted from the start of the narrowing."
  (with-temp-buffer
    (insert "one\ntwo\nthree\nmistake\n")
    (narrow-to-region (progn (goto-char (point-min)) (forward-line 2) (point))
                      (point-max))
    (let ((entries (tuned-spell--locate-words '("mistake") (current-buffer)
                                              (point-min) (point-max))))
      (should (= (plist-get (car entries) :line) 4)))))

(provide 'tuned-spell-tests)
;;; tuned-spell-tests.el ends here
