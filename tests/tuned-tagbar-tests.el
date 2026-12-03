;;; tuned-tagbar-tests.el --- tests for the tagbar's pure helpers -*- lexical-binding: t; -*-

;; Run: emacs -Q --batch -L tuned-emacs/lisp -L tuned-emacs/tests \
;;        -l tuned-emacs/tests/tuned-tagbar-tests.el -f ert-run-tests-batch-and-exit

;; The tagbar's grouping, icon choice and point-to-tag lookup are pure: they
;; take tags and return answers without touching a window.  Consult supplies
;; the tags in real use; a stand-in lets the module load in the batch run.

(require 'ert)
(require 'cl-lib)

(unless (featurep 'consult) (provide 'consult))
(unless (featurep 'consult-imenu) (provide 'consult-imenu))
(require 'tuned-tagbar)

(ert-deftest tuned-tagbar-grouped-keeps-first-appearance-order ()
  "Tags group by section in the order each section first appears."
  (let ((items '(("a" . 1) ("b" . 2) ("c" . 3))))
    (cl-letf (((symbol-function 'tuned-tagbar--group-title)
               (lambda (item _f) (if (equal (car item) "b") "Methods" "Functions"))))
      (should (equal '(("Functions" ("a" . 1) ("c" . 3))
                       ("Methods" ("b" . 2)))
                     (tuned-tagbar--grouped items nil))))))

(ert-deftest tuned-tagbar-kind-from-title-recognises-section-names ()
  "A section title names its icon kind, and an unknown title is a plain tag."
  (should (eq 'function (tuned-tagbar--kind-from-title "Functions")))
  (should (eq 'method (tuned-tagbar--kind-from-title "Methods")))
  (should (eq 'variable (tuned-tagbar--kind-from-title "Variables")))
  (should (eq 'heading (tuned-tagbar--kind-from-title "Headlines")))
  (should (eq 'tag (tuned-tagbar--kind-from-title "Stuff"))))

(ert-deftest tuned-tagbar-item-position-reads-marker-number-and-cons ()
  "A tag's position is read from a marker, a number, or a (POSITION . x) cons."
  (with-temp-buffer
    (insert "hello\n")
    (let ((marker (copy-marker 3)))
      (should (= 3 (tuned-tagbar--item-position (cons "x" marker))))
      (should (= 7 (tuned-tagbar--item-position (cons "x" 7))))
      (should (= 4 (tuned-tagbar--item-position (cons "x" (cons 4 nil))))))))

(ert-deftest tuned-tagbar-entry-enclosing-point-picks-the-nearest-tag-before-point ()
  "The tag that encloses point is the last one starting at or before it."
  (let ((tuned-tagbar--entries
         (list (list :item (cons "a" 10) :start 1 :end 2)
               (list :item (cons "b" 30) :start 3 :end 4)
               (list :item (cons "c" 50) :start 5 :end 6))))
    (should (equal "b" (car (plist-get (tuned-tagbar--entry-enclosing-point 35) :item))))
    (should-not (tuned-tagbar--entry-enclosing-point 5))))

(ert-deftest tuned-tagbar-icon-falls-back-to-unicode-without-nerd-font ()
  "With the auto style on a display without the Nerd Font, the Unicode symbol is used."
  (let ((tuned-tagbar-icon-style 'unicode))
    (should (equal "ƒ" (tuned-tagbar--icon 'function nil)))
    ;; With the Nerd Font wanted, its glyph is used instead of the symbol.
    (should (equal "\xea8c" (tuned-tagbar--icon 'function t)))
    (should (equal "" (tuned-tagbar--icon 'missing-kind nil)))))

(ert-deftest tuned-tagbar-icon-style-none-shows-nothing ()
  "The none style draws no icon at all."
  (let ((tuned-tagbar-icon-style 'none))
    (should (equal "" (tuned-tagbar--icon 'function t)))))

(provide 'tuned-tagbar-tests)
;;; tuned-tagbar-tests.el ends here
