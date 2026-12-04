;;; tuned-completion-tests.el --- tests for the TAB completion menu -*- lexical-binding: t; -*-

;; Run: emacs -Q --batch -L tuned-emacs/lisp -L tuned-emacs/tests \
;;        -l tuned-emacs/tests/tuned-completion-tests.el -f ert-run-tests-batch-and-exit

(require 'ert)
(require 'cl-lib)
(require 'tuned-completion)

(defmacro tuned-completion-tests-session (typed candidates &rest body)
  "Run BODY in a buffer where TYPED is typed, with a preview of CANDIDATES.
The preview highlights the first candidate and has not inserted it."
  (declare (indent 2))
  `(with-temp-buffer
     (insert ,typed)
     (let ((tuned-completion--session
            (list :buffer (current-buffer)
                  :window (selected-window)
                  :start (copy-marker (- (point) (length ,typed)))
                  :prefix ,typed
                  :all ,candidates
                  :candidates ,candidates
                  :index 0
                  :preview t
                  :overlay nil)))
       (cl-letf (((symbol-function 'tuned-completion--show) #'ignore)
                 ((symbol-function 'tuned-completion--quit) #'ignore))
         ,@body))))

(defun tuned-completion-tests-text ()
  "The text of the buffer, as TAB left it."
  (buffer-substring-no-properties (point-min) (point-max)))

(ert-deftest tuned-completion-tab-goes-on-when-the-word-is-the-first-candidate ()
  "A typed word equal to the first candidate is selected: TAB moves to the second."
  (tuned-completion-tests-session "foo" '("foo" "foo-bar" "foo-baz")
    (tuned-completion-tab)
    (should (equal "foo-bar" (tuned-completion-tests-text)))
    (should (= 1 (plist-get tuned-completion--session :index)))))

(ert-deftest tuned-completion-tab-inserts-the-first-candidate-when-it-differs ()
  "A typed word that differs from the first candidate is completed to it, as before."
  (tuned-completion-tests-session "fo" '("foo" "fob")
    (tuned-completion-tab)
    (should (equal "foo" (tuned-completion-tests-text)))
    (should (= 0 (plist-get tuned-completion--session :index)))))

(ert-deftest tuned-completion-tab-with-one-candidate-inserts-it ()
  "With a single candidate there is no second one to move to: insert it."
  (tuned-completion-tests-session "foo" '("foo")
    (tuned-completion-tab)
    (should (equal "foo" (tuned-completion-tests-text)))))

;; completion-at-point in ivy: the candidates, not the table

(defvar ivy--all-candidates)

(ert-deftest tuned-completion-gives-ivy-the-candidates-not-the-table ()
  "Ivy gets the filtered candidates as a list, from where they complete."
  (let (called)
    (cl-letf (((symbol-function 'ivy-completion-in-region)
               (lambda (start end collection &rest _)
                 (setq called (list start end collection)))))
      ;; A table that, asked for an empty prefix, gives what ivy 0.15 would
      ;; list in an Emacs Lisp buffer: none of the words typed so far.
      (with-temp-buffer (insert "alp")
        (tuned-completion-in-region 1 4 '("alpha" "alpine" "beta" "alpha"))
        (should (equal called '(1 4 ("alpha" "alpine"))))))))

(ert-deftest tuned-completion-starts-at-the-completed-part ()
  "A source that completes the last part of a path moves the start there."
  (with-temp-buffer (insert "~/wor")
    (let ((table (lambda (string _pred action)
                   (pcase action
                     ('metadata nil)
                     (`(boundaries . ,_) (cons 'boundaries (cons 2 0)))
                     ('t (when (string-prefix-p "~/w" string) '("workspace/")))
                     (_ nil)))))
      (let ((completion-styles '(basic)))
        (should (equal (tuned-completion--candidates 1 6 table nil)
                       '(3 "workspace/")))))))

(ert-deftest tuned-completion-no-candidates-opens-no-list ()
  "With nothing to complete, ivy is not called and nothing is inserted."
  (let (called)
    (cl-letf (((symbol-function 'ivy-completion-in-region)
               (lambda (&rest _) (setq called t))))
      (with-temp-buffer (insert "zzz")
        (let ((completion-fail-discreetly t))
          (should-not (tuned-completion-in-region 1 4 '("alpha"))))
        (should (equal (buffer-string) "zzz"))))
    (should-not called)))

(ert-deftest tuned-completion-drops-the-anchor-of-typed-text ()
  "RET on typed text that matched nothing inserts it without ivy's \"^\"."
  (let ((ivy--all-candidates '("alpha" "^caret")))
    (should (equal (tuned-completion--drop-anchor '("^alp")) '("alp")))
    (should (equal (tuned-completion--drop-anchor '("^caret")) '("^caret")))
    (should (equal (tuned-completion--drop-anchor '("alpha")) '("alpha")))))

(provide 'tuned-completion-tests)
;;; tuned-completion-tests.el ends here
