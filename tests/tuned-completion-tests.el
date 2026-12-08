;;; tuned-completion-tests.el --- tests for the TAB completion menu -*- lexical-binding: t; -*-

;; Run: emacs -Q --batch -L tuned-emacs/lisp -L tuned-emacs/tests \
;;        -l tuned-emacs/tests/tuned-completion-tests.el -f ert-run-tests-batch-and-exit

(require 'ert)
(require 'cl-lib)
(require 'tuned-completion)

(defmacro tuned-completion-tests-session (text candidates &rest body)
  "Run BODY in a buffer whose text is TEXT, with an open menu over CANDIDATES.
The first candidate is selected, as after a C-n start."
  (declare (indent 2))
  `(with-temp-buffer
     (insert ,text)
     (setq tuned-completion--session
           (list :buffer (current-buffer)
                 :window (selected-window)
                 :start (copy-marker 1)
                 :prefix ,text
                 :all ,candidates
                 :candidates ,candidates
                 :index 0
                 :overlay nil))
     (unwind-protect
         (cl-letf (((symbol-function 'tuned-completion--show) #'ignore))
           ,@body)
       (tuned-completion--quit))))

(defun tuned-completion-tests-text ()
  "The text of the buffer, as TAB left it."
  (buffer-substring-no-properties (point-min) (point-max)))

(ert-deftest tuned-completion-tab-goes-to-the-next-candidate ()
  "TAB moves the selection on, as C-n does."
  (tuned-completion-tests-session "foo" '("foo" "foo-bar" "foo-baz")
    (tuned-completion-tab)
    (should (equal "foo-bar" (tuned-completion-tests-text)))
    (should (= 1 (plist-get tuned-completion--session :index)))))

(ert-deftest tuned-completion-tab-wraps-around ()
  "TAB after the last candidate comes back to the first."
  (tuned-completion-tests-session "foo-baz" '("foo" "foo-bar" "foo-baz")
    (tuned-completion--set :index 2)
    (tuned-completion-tab)
    (should (equal "foo" (tuned-completion-tests-text)))
    (should (= 0 (plist-get tuned-completion--session :index)))))

(ert-deftest tuned-completion-tab-with-one-candidate-keeps-it ()
  "With a single candidate there is no second one to move to."
  (tuned-completion-tests-session "foo" '("foo")
    (tuned-completion-tab)
    (should (equal "foo" (tuned-completion-tests-text)))))

(ert-deftest tuned-completion-tab-without-a-menu-runs-the-fallback ()
  "With nothing open, the vim style leaves TAB to the editing style."
  (let ((tuned-completion-style 'vim)
        (tuned-completion-tab-fallback
         (lambda () (interactive) (insert "fallback"))))
    (with-temp-buffer
      (tuned-completion-tab)
      (should (equal "fallback" (tuned-completion-tests-text))))))

(ert-deftest tuned-completion-tab-style-starts-the-menu ()
  "In the tab style, TAB starts completion when no menu is open."
  (let ((tuned-completion-style 'tab))
    (with-temp-buffer
      (insert "alpha alpine alphabet\n")
      (goto-char (point-max))
      (insert "alp")
      (unwind-protect
          (cl-letf (((symbol-function 'tuned-completion--show) #'ignore))
            (tuned-completion-tab)
            (should (equal "alpha alpine alphabet\nalphabet"
                           (tuned-completion-tests-text)))
            (should (= 0 (plist-get tuned-completion--session :index))))
        (tuned-completion--quit)))))

(ert-deftest tuned-completion-prefix-style-waits-for-two-characters ()
  "The prefix style schedules nothing after a single letter."
  (let ((tuned-completion-style 'prefix)
        (tuned-completion-mode t))
    (with-temp-buffer
      (insert "alpha alpine\n")
      (goto-char (point-max))
      (insert "a")
      (unwind-protect
          (progn
            (tuned-completion--post-self-insert)
            (should-not tuned-completion--timer))
        (tuned-completion--quit)
        (setq tuned-completion-mode nil)
        (tuned-completion--apply-style)))))

(ert-deftest tuned-completion-prefix-style-previews-without-inserting ()
  "After two letters and a pause the menu highlights a candidate only."
  (let ((tuned-completion-style 'prefix)
        (tuned-completion-mode t))
    (with-temp-buffer
      (insert "alpha alpine\n")
      (goto-char (point-max))
      (insert "al")
      (unwind-protect
          (cl-letf (((symbol-function 'tuned-completion--show) #'ignore))
            (tuned-completion--post-self-insert)
            (should tuned-completion--timer)
            (tuned-completion--auto-show)
            (should (equal "alpha alpine\nal"
                           (tuned-completion-tests-text)))
            (should (plist-get tuned-completion--session :preview))
            (should (= 2 (length (plist-get tuned-completion--session
                                            :candidates)))))
        (tuned-completion--quit)
        (setq tuned-completion-mode nil)
        (tuned-completion--apply-style)))))

(ert-deftest tuned-completion-tab-before-wins-even-with-a-menu ()
  "The Org template check gets the first chance, and closes the menu."
  (let ((tuned-completion-tab-before (lambda () t)))
    (tuned-completion-tests-session "foo" '("foo" "foo-bar")
      (tuned-completion-tab)
      (should (equal "foo" (tuned-completion-tests-text)))
      (should-not tuned-completion--session))))

(ert-deftest tuned-completion-next-inserts-the-first-candidate ()
  "C-n starts the menu and inserts the nearest match."
  (with-temp-buffer
    (insert "alpha alpine alphabet\n")
    (goto-char (point-max))
    (insert "alp")
    (unwind-protect
        (cl-letf (((symbol-function 'tuned-completion--show) #'ignore))
          (tuned-completion-next)
          (should (equal "alpha alpine alphabet\nalphabet"
                         (tuned-completion-tests-text)))
          (should (= 0 (plist-get tuned-completion--session :index))))
      (tuned-completion--quit))))

(ert-deftest tuned-completion-next-cycles-through-the-candidates ()
  "Later C-n presses walk the list and wrap around."
  (with-temp-buffer
    (insert "alpha alpine alphabet\n")
    (goto-char (point-max))
    (insert "alp")
    (unwind-protect
        (cl-letf (((symbol-function 'tuned-completion--show) #'ignore))
          (tuned-completion-next)
          (should (equal "alpha alpine alphabet\nalphabet"
                         (tuned-completion-tests-text)))
          (tuned-completion-next)
          (should (equal "alpha alpine alphabet\nalpine"
                         (tuned-completion-tests-text)))
          (tuned-completion-next)
          (should (equal "alpha alpine alphabet\nalpha"
                         (tuned-completion-tests-text)))
          (tuned-completion-next)
          (should (equal "alpha alpine alphabet\nalphabet"
                         (tuned-completion-tests-text))))
      (tuned-completion--quit))))

(ert-deftest tuned-completion-previous-inserts-the-last-candidate ()
  "C-p starts at the other end of the list."
  (with-temp-buffer
    (insert "alpha alpine alphabet\n")
    (goto-char (point-max))
    (insert "alp")
    (unwind-protect
        (cl-letf (((symbol-function 'tuned-completion--show) #'ignore))
          (tuned-completion-previous)
          (should (equal "alpha alpine alphabet\nalpha"
                         (tuned-completion-tests-text)))
          (should (= 2 (plist-get tuned-completion--session :index))))
      (tuned-completion--quit))))

(ert-deftest tuned-completion-typing-narrows-the-open-menu ()
  "Typing while the menu is open filters its candidates, as in Vim."
  (tuned-completion-tests-session "foob" '("foobar" "foobaz" "fooqux")
    (tuned-completion--post-self-insert)
    (should (equal '("foobar" "foobaz")
                   (plist-get tuned-completion--session :candidates)))
    (should (= 0 (plist-get tuned-completion--session :index)))))

(ert-deftest tuned-completion-typing-a-space-closes-the-menu ()
  "A space ends the word and with it the completion session."
  (tuned-completion-tests-session "foo " '("foobar")
    (tuned-completion--post-self-insert)
    (should-not tuned-completion--session)))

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
