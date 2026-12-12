;;; tuned-languages-tests.el --- tests for the grammar availability cache -*- lexical-binding: t; -*-

;; Run: emacs -Q --batch -L lisp -L tests -l tests/tuned-languages-tests.el -f ert-run-tests-batch-and-exit
;;
;; The cache answers `tuned-languages--language-available-p' without reading
;; the disk again, and an installation that ends clears it.  The disk check
;; is stubbed with a counter, so these tests need no grammar on the machine.

;;; Code:

(require 'ert)
(require 'cl-lib)
(require 'tuned-languages)

(defvar tuned-languages-tests--installed nil
  "The languages the stubbed disk check reports as installed right now.")

(defmacro tuned-languages-tests--counting (installed &rest body)
  "Run BODY with `treesit-language-available-p' counting calls.
INSTALLED is the list of languages the stub reports as installed at first;
BODY may change `tuned-languages-tests--installed'.  The count is bound to
`calls' inside BODY."
  (declare (indent 1))
  `(let ((calls 0)
         (tuned-languages-tests--installed ',installed))
     (cl-letf (((symbol-function 'treesit-language-available-p)
                (lambda (language &rest _)
                  (cl-incf calls)
                  (and (memq language tuned-languages-tests--installed) t))))
       (let ((tuned-languages--available (make-hash-table :test 'eq)))
         (cl-symbol-macrolet ((calls calls))
           ,@body)))))

(ert-deftest tuned-languages-availability-is-checked-once-per-language ()
  "A language is read from the disk on its first check only."
  (tuned-languages-tests--counting (python)
    (should (tuned-languages--language-available-p 'python))
    (should (tuned-languages--language-available-p 'python))
    (should-not (tuned-languages--language-available-p 'rust))
    (should-not (tuned-languages--language-available-p 'rust))
    (should (= 2 calls))))

(ert-deftest tuned-languages-availability-keeps-a-missing-answer ()
  "A missing grammar is cached as missing, not checked again each time."
  (tuned-languages-tests--counting ()
    (should-not (tuned-languages--language-available-p 'go))
    (should-not (tuned-languages--language-available-p 'go))
    (should (= 1 calls))))

(ert-deftest tuned-languages-clearing-the-cache-checks-again ()
  "After the cache is cleared, the next check reads the disk again."
  (tuned-languages-tests--counting ()
    (should-not (tuned-languages--language-available-p 'python))
    (setq tuned-languages-tests--installed '(python))
    (clrhash tuned-languages--available)
    (should (tuned-languages--language-available-p 'python))
    (should (= 2 calls))))

(ert-deftest tuned-languages-install-finished-clears-the-cache ()
  "When an installation ends, the grammars it added are seen at once."
  (tuned-languages-tests--counting ()
    (let ((tuned-languages--enabled nil)
          (tuned-languages--install-process nil))
      (should-not (tuned-languages--language-available-p 'go))
      (should (= 1 (hash-table-count tuned-languages--available)))
      (tuned-languages--install-finished '(go) "" 0)
      (should (= 0 (hash-table-count tuned-languages--available))))))

(provide 'tuned-languages-tests)
;;; Mapping on the first file

(ert-deftest tuned-languages-enables-on-the-first-file ()
  "Nothing is looked up at start; the first mode choice maps the grammars."
  (let ((tuned-languages--enabled nil)
        (major-mode-remap-alist nil)
        (tuned-languages--added nil)
        (enabled 0))
    (cl-letf (((symbol-function 'tuned-languages-available-p)
               (lambda () t))
              ((symbol-function 'tuned-languages--apply-remaps)
               (lambda () (cl-incf enabled))))
      (unwind-protect
          (progn
            (tuned-languages-enable-on-first-file)
            (should (= 0 enabled))
            (with-temp-buffer (set-auto-mode))
            (with-temp-buffer (set-auto-mode))
            (should (= 1 enabled))
            (should tuned-languages--enabled))
        (advice-remove 'set-auto-mode #'tuned-languages--enable-for-file)))))

(ert-deftest tuned-languages-toggle-before-the-first-file-disables ()
  "Before the first file the modes count as on, so a toggle turns them off."
  (let ((tuned-languages--enabled nil)
        (tuned-languages--added nil))
    (cl-letf (((symbol-function 'tuned-languages-available-p)
               (lambda () t)))
      (unwind-protect
          (progn
            (tuned-languages-enable-on-first-file)
            (tuned-languages-toggle)
            (should-not (advice-member-p #'tuned-languages--enable-for-file
                                         'set-auto-mode))
            (should-not tuned-languages--enabled))
        (advice-remove 'set-auto-mode #'tuned-languages--enable-for-file)))))

;;; tuned-languages-tests.el ends here
