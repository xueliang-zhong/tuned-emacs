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

(provide 'tuned-completion-tests)
;;; tuned-completion-tests.el ends here
