;;; tuned-lean-doc-tests.el --- tests for K in Lean files -*- lexical-binding: t; -*-

;; Run: emacs -Q --batch -L lisp -L tests -l tests/tuned-lean-doc-tests.el -f ert-run-tests-batch-and-exit
;;
;; No Lean toolchain is needed: the processes are replaced.

;;; Code:

(setq load-prefer-newer t)

(require 'ert)
(require 'cl-lib)
(require 'tuned-lean)
(require 'tuned-lean-doc)

(defmacro tuned-lean-doc-tests--with (runs &rest body)
  "Run BODY with a fresh state and table directory.
Each process started is pushed on RUNS as its plist instead."
  (declare (indent 1))
  `(let ((tuned-lean-doc-directory
          (file-name-as-directory (make-temp-file "tuned-lean-doc" t)))
         (tuned-lean-doc--tables (make-hash-table :test #'equal))
         (tuned-lean-doc--state nil)
         (tuned-lean-doc--request 0)
         (tuned-lean-doc--history nil)
         ,runs)
     (unwind-protect
         (cl-letf (((symbol-function 'tuned-async-run)
                    (lambda (&rest args) (push args ,runs) nil))
                   ((symbol-function 'tuned-lean-doc--program)
                    (lambda () "lean"))
                   ((symbol-function 'tuned-lean-doc--version)
                    (lambda (prefix) prefix)))
           ,@body)
       (dolist (buffer (buffer-list))
         (when (string-prefix-p "*lookup: lean " (buffer-name buffer))
           (kill-buffer buffer)))
       (delete-directory tuned-lean-doc-directory t))))

(defun tuned-lean-doc-tests--finish (run output &optional code)
  "End the process RUN with OUTPUT and exit CODE."
  (funcall (plist-get run :on-done) output (or code 0)))

(defun tuned-lean-doc-tests--write (run)
  "Do what the export process RUN does, then end it."
  (with-temp-file (car (last (plist-get run :command)))
    (insert "[\"term\",\"have\",\"T.have\",\"Term have.\"]\n"
            "[\"tactic\",\"have\",\"Tac.have\",\"Tactic have.\"]\n"
            "[\"command\",\"#check\",\"C.check\",\"\"]\n"))
  (tuned-lean-doc-tests--finish run ""))

(ert-deftest tuned-lean-doc-k-is-bound-in-lean-files ()
  "`K' in a Lean buffer is `tuned-lean-doc'."
  (with-temp-buffer
    (tuned-lean-mode)
    (should (eq evil-lookup-func #'tuned-lean-doc))))

(ert-deftest tuned-lean-doc-first-k-writes-the-table-then-shows ()
  "The table is written once, and the entry of the place comes first."
  (tuned-lean-doc-tests--with runs
    (with-temp-buffer
      (insert "theorem t : True := by\n  have h := 1")
      (search-backward "ave")
      (tuned-lean-doc)
      (tuned-lean-doc-tests--finish (pop runs) "/toolchain\n")
      (tuned-lean-doc-tests--write (pop runs)))
    (with-current-buffer "*lookup: lean have*"
      (goto-char (point-min))
      (should (looking-at "tactic  have"))
      (should (search-forward "Term have." nil t)))
    ;; The second time only the toolchain is asked for.
    (with-temp-buffer
      (insert "have")
      (backward-char)
      (tuned-lean-doc)
      (tuned-lean-doc-tests--finish (pop runs) "/toolchain\n")
      (should-not runs))))

(ert-deftest tuned-lean-doc-only-the-last-k-is-answered ()
  "An older `K' whose toolchain comes late is dropped."
  (tuned-lean-doc-tests--with runs
    (with-temp-buffer
      (insert "have")
      (backward-char)
      (tuned-lean-doc)
      (tuned-lean-doc)
      (tuned-lean-doc-tests--finish (cadr runs) "/old\n")
      (should (= (length runs) 2)))))

(ert-deftest tuned-lean-doc-a-failed-table-is-written-again ()
  "A failed export leaves no file and does not stop the next one."
  (tuned-lean-doc-tests--with runs
    (with-temp-buffer
      (insert "have")
      (backward-char)
      (tuned-lean-doc)
      (tuned-lean-doc-tests--finish (pop runs) "/toolchain\n")
      (tuned-lean-doc-tests--finish (pop runs) "boom" 1)
      (should-not (directory-files tuned-lean-doc-directory nil "[^.]"))
      (tuned-lean-doc)
      (tuned-lean-doc-tests--finish (pop runs) "/toolchain\n")
      (should (member "--run" (plist-get (car runs) :command))))))

(ert-deftest tuned-lean-doc-guesses-the-category ()
  "The category at point orders the entries."
  (with-temp-buffer
    (insert "def f := g\ntheorem t : p := by\n  exact h\n@[simp] def g := 1\n")
    (tuned-lean-mode)
    (pcase-dolist (`(,text . ,category)
                   '(("def" . "command") ("g\n" . "term") ("exact" . "tactic")
                     ("simp" . "attr")))
      (goto-char (point-min))
      (search-forward text)
      (goto-char (match-beginning 0))
      (should (equal (tuned-lean-doc--category) category)))))

(ert-deftest tuned-lean-doc-colors-markdown ()
  "Code gets Lean colors and loses its marks."
  (let ((text (tuned-lean-doc--markdown
               "Use `by` or\n* **one**\n## Head\n```lean\ndef f := 1\n```")))
    (should (equal (substring-no-properties text)
                   "Use by or\n• one\nHead\n    def f := 1"))
    (should (memq 'font-lock-keyword-face
                  (ensure-list (get-text-property
                                (string-search "by" text) 'face text))))
    (should (memq 'font-lock-keyword-face
                  (ensure-list (get-text-property
                                (string-search "def" text) 'face text))))))

(ert-deftest tuned-lean-doc-page-wraps-long-lines ()
  "The page wraps even where the default is to truncate."
  (tuned-lean-doc-tests--with runs
    (let ((old (default-value 'truncate-lines)))
      (unwind-protect
          (progn
            (setq-default truncate-lines t)
            (with-temp-buffer
              (insert "have")
              (backward-char)
              (tuned-lean-doc)
              (tuned-lean-doc-tests--finish (pop runs) "/toolchain\n")
              (tuned-lean-doc-tests--write (pop runs)))
            (with-current-buffer "*lookup: lean have*"
              (should-not truncate-lines)
              (should word-wrap)))
        (setq-default truncate-lines old)))))

(defun tuned-lean-doc-tests--open (runs-symbol)
  "Press `K' on `have' and finish the processes pushed on RUNS-SYMBOL."
  (with-temp-buffer
    (insert "have")
    (backward-char)
    (tuned-lean-doc)
    (tuned-lean-doc-tests--finish (pop (symbol-value runs-symbol))
                                  "/toolchain\n")
    (when (symbol-value runs-symbol)
      (tuned-lean-doc-tests--write (pop (symbol-value runs-symbol))))))

(defvar tuned-lean-doc-tests--runs nil)

(ert-deftest tuned-lean-doc-k-on-a-page-follows-and-goes-back ()
  "`K' on a word of a page opens it in the same buffer; back returns."
  (tuned-lean-doc-tests--with runs
    (setq tuned-lean-doc-tests--runs nil)
    (cl-letf (((symbol-function 'tuned-async-run)
               (lambda (&rest args) (push args tuned-lean-doc-tests--runs) nil)))
      (tuned-lean-doc-tests--open 'tuned-lean-doc-tests--runs))
    (with-temp-file (tuned-lean-doc--file "/toolchain")
      (insert "[\"tactic\",\"have\",\"T.have\",\"See simp here.\"]\n"
              "[\"tactic\",\"simp\",\"T.simp\",\"Simplify.\"]\n"))
    (clrhash tuned-lean-doc--tables)
    (tuned-lean-doc--render)
    (let ((buffer (get-buffer "*lookup: lean have*")))
      (with-current-buffer buffer
        (search-forward "sim")
        (let ((point (point)))
          (tuned-lean-doc-follow)
          (should (equal (buffer-name) "*lookup: lean simp*"))
          (should (string-search "Simplify." (buffer-string)))
          ;; A word without documentation changes nothing.
          (goto-char (point-min))
          (search-forward "Simpl")
          (tuned-lean-doc-follow)
          (should (equal (buffer-name) "*lookup: lean simp*"))
          (should (= (length (plist-get tuned-lean-doc--history :back)) 1))
          (tuned-lean-doc-back)
          (should (equal (buffer-name) "*lookup: lean have*"))
          (should (= (point) point))
          (should-error (tuned-lean-doc-back) :type 'user-error))))))

(ert-deftest tuned-lean-doc-page-keys ()
  "`K' and \\`C-o' are bound on a page."
  (should (eq (keymap-lookup tuned-lean-doc-mode-map "K")
              #'tuned-lean-doc-follow))
  (should (eq (keymap-lookup tuned-lean-doc-mode-map "C-o")
              #'tuned-lean-doc-back)))

(ert-deftest tuned-lean-doc-lowers-subscripts ()
  "A subscript letter is drawn as a plain one and stays in the text."
  (with-temp-buffer
    (insert "hₙ h₁")
    (tuned-lean-doc--lower-subscripts)
    (should (equal (buffer-string) "hₙ h₁"))
    (should (member "n" (get-text-property 2 'display)))
    (should-not (get-text-property 5 'display))))

(ert-deftest tuned-lean-doc-joins-hard-wrapped-lines ()
  "A paragraph and an item are one line each; code and colons are kept."
  (should (equal (substring-no-properties
                  (tuned-lean-doc--markdown
                   (concat "Use `a\nb` to simplify the\nmain goal.\n\n"
                           "* one\n  more\n* two\nExample:\nhere\n"
                           "```\nx\ny\n```")))
                 (concat "Use a b to simplify the main goal.\n\n"
                         "• one more\n• two Example:\nhere\n    x\n    y"))))

(provide 'tuned-lean-doc-tests)
;;; tuned-lean-doc-tests.el ends here
