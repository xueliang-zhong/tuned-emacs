;;; tuned-pure-model-tests.el --- differential checks for pure models -*- lexical-binding: t; -*-

;; Run: emacs -Q --batch -L lisp -L tests \
;;        -l tests/tuned-pure-model-tests.el -f ert-run-tests-batch-and-exit
;;
;; Each test writes cases to a file, runs `lake exe tuned-check COMMAND', and
;; compares the output with the real Lisp function.  The check is skipped
;; when `lake' is not on PATH; the Lean CI job runs it with Lean installed.

;;; Code:

(setq load-prefer-newer t)

(require 'ert)
(require 'cl-lib)
(require 'subr-x)
(require 'tuned-jobs)
(require 'tuned-completion)
(require 'tuned-dired)
(require 'tuned-core)
(require 'tuned-tmux-terminal)
;; tuned-home turns recentf on, which reads and, at exit, writes its save
;; file.  Point it at a temporary file so the tests never touch the real list.
(defvar recentf-save-file)
(defvar recentf-auto-cleanup)
(let ((file (make-temp-file "tuned-pure-recentf-" nil ".eld")))
  (setq recentf-save-file file
        recentf-auto-cleanup 'never)
  (add-hook 'kill-emacs-hook (lambda () (ignore-errors (delete-file file)))))
(require 'tuned-home)

(defconst tuned-pure-model--lean-dir
  (expand-file-name "../lean"
                    (file-name-directory (or load-file-name buffer-file-name)))
  "The directory of the Lean project.")

(defconst tuned-pure-model--seed 20261212
  "The LCG seed; keep it fixed so a failure can be replayed.")

(defun tuned-pure-model--require-lake ()
  "Fail when Lean is required but `lake' is missing; skip otherwise."
  (unless (executable-find "lake")
    (if (getenv "TUNED_REQUIRE_LEAN")
        (ert-fail "lake is required (TUNED_REQUIRE_LEAN) but is not on PATH")
      (ert-skip "lake is not on PATH; the Lean CI job runs this test"))))

(defun tuned-pure-model--assert-source (feature)
  "In CI, refuse to test FEATURE when it was loaded from byte code."
  (when (getenv "TUNED_REQUIRE_LEAN")
    (let ((file (symbol-file feature 'defun)))
      (when (and file (string-suffix-p ".elc" file))
        (ert-fail (format "%s was loaded from %s, not source" feature file))))))

(defun tuned-pure-model--next (state)
  "Return (VALUE . NEXT-STATE) from the LCG STATE."
  (let ((next (logand (+ (* state 1103515245) 12345) #x7fffffff)))
    (cons next next)))

(defun tuned-pure-model--pick (items state)
  "Return (ITEM . NEXT-STATE) choosing from ITEMS with STATE."
  (let* ((step (tuned-pure-model--next state))
         (item (nth (mod (car step) (length items)) items)))
    (cons item (cdr step))))

(defun tuned-pure-model--string (alphabet length state)
  "Return (STRING . NEXT-STATE) of LENGTH characters from ALPHABET."
  (let ((parts nil)
        (state state))
    (dotimes (_ length)
      (let ((step (tuned-pure-model--pick alphabet state)))
        (push (car step) parts)
        (setq state (cdr step))))
    (cons (apply #'concat (nreverse parts)) state)))

(defun tuned-pure-model--lines (cases)
  "Write CASES to a temporary file and return its name.
The caller must delete the file."
  (let ((file (make-temp-file "tuned-pure-cases" nil ".txt")))
    (with-temp-file file
      (insert (mapconcat #'identity cases "\n") "\n"))
    file))

(defun tuned-pure-model--run (command cases)
  "Run COMMAND on CASES in the Lean checker and return its output lines."
  (let ((file (tuned-pure-model--lines cases)))
    (unwind-protect
        (let ((default-directory tuned-pure-model--lean-dir)
              (errors (generate-new-buffer " *tuned-check-stderr*")))
          (unwind-protect
              (with-temp-buffer
                (let ((proc (make-process
                             :name "tuned-check"
                             :buffer (current-buffer)
                             :stderr errors
                             :sentinel #'ignore
                             :command (list "lake" "exe" "tuned-check"
                                            command file))))
                  (while (process-live-p proc)
                    (accept-process-output proc 0.1))
                  (unless (eq (process-exit-status proc) 0)
                    (ert-fail
                     (format "lake exe tuned-check %s failed (%s): %s"
                             command (process-exit-status proc)
                             (with-current-buffer errors (buffer-string)))))
                  (split-string (buffer-string) "\n" t)))
            (kill-buffer errors)))
      (delete-file file))))

(defun tuned-pure-model--compare (command cases expected)
  "Compare the checker's output for COMMAND and CASES with EXPECTED."
  (tuned-pure-model--require-lake)
  (let ((actual (tuned-pure-model--run command cases)))
    (cl-loop for case in cases
             for want in expected
             for got in actual
             for index from 0
             unless (equal got want)
             do (ert-fail
                 (format "%s case %d %S\n  Lean: %s\n  Lisp: %s"
                         command index case got want)))
    (should (= (length actual) (length cases)))))

;;; Truncate

(defconst tuned-pure-model--truncate-alphabet
  '("a" "b" "c" " " "中" "文")
  "Characters whose display width the Lean model knows exactly.")

(ert-deftest tuned-pure-model-truncate-agrees ()
  "The Lean truncate model and `tuned-jobs--truncate' agree."
  (tuned-pure-model--assert-source 'tuned-jobs)
  (let ((state tuned-pure-model--seed)
        (cases nil)
        (expected nil))
    (cl-labels ((record (width text)
                  (push (format "%d\t%s" width text) cases)
                  (let ((out (tuned-jobs--truncate text width)))
                    (push (format "%s\t%d" out (string-width out)) expected)))
                (random-text (length)
                  (let ((step (tuned-pure-model--string
                               tuned-pure-model--truncate-alphabet
                               length state)))
                    (setq state (cdr step))
                    (car step)))
                (next-random ()
                  (let ((step (tuned-pure-model--next state)))
                    (setq state (cdr step))
                    (car step))))
      ;; The widths the jobs view really asks for: 38 and 82.  Use text
      ;; longer than the target so the cut, not just the guard, is exercised.
      (dolist (width '(38 82))
        (dotimes (index 16)
          (record width (random-text (+ width (* 3 index))))))
      ;; A batch of large widths, with text that reaches past some of them.
      (dotimes (_ 60)
        (let* ((width (mod (next-random) 4096))
               (length (mod (next-random) (min 300 (1+ width)))))
          (record width (random-text length))))
      ;; The boundary sweep, including width 0 with non-empty text.
      (dotimes (index 240)
        (record (mod index 14)
                (random-text (mod (+ (* index 5) 3) 14)))))
    (setq cases (nreverse cases))
    (setq expected (nreverse expected))
    (tuned-pure-model--compare "truncate" cases expected)))

;;; Wrap index

(ert-deftest tuned-pure-model-wrap-agrees ()
  "The Lean wrap model and `tuned-completion--wrap-index' agree."
  (tuned-pure-model--assert-source 'tuned-completion)
  (let ((cases nil)
        (expected nil))
    (cl-loop for count from 1 to 8 do
             (cl-loop for index from 0 below count do
                      (cl-loop for delta from -5 to 5 do
                               (push (format "%d\t%d\t%d" index delta count) cases)
                               (push (number-to-string
                                      (tuned-completion--wrap-index
                                       index delta count))
                                     expected))))
    (setq cases (nreverse cases))
    (setq expected (nreverse expected))
    (tuned-pure-model--compare "wrap" cases expected)))

;;; Completion window

(ert-deftest tuned-pure-model-window-agrees ()
  "The Lean window model and `tuned-completion--window' agree."
  (tuned-pure-model--assert-source 'tuned-completion)
  (let ((cases nil)
        (expected nil))
    (cl-loop for count from 1 to 10 do
             (cl-loop for height from 0 to 12 do
                      (cl-loop for index from 0 below count do
                               (push (format "%d\t%d\t%d" index height count) cases)
                               (let ((geometry
                                      (tuned-completion--window
                                       index height count)))
                                 (push (format "%d\t%d"
                                               (car geometry) (cdr geometry))
                                       expected)))))
    (setq cases (nreverse cases))
    (setq expected (nreverse expected))
    (tuned-pure-model--compare "window" cases expected)))

;;; Binary

(defconst tuned-pure-model--binary-alphabet
  '("a" "b" "\0" "\x01" "\x07" "\x08" "\t" "\n" "\x0b" "\x0c" "\r"
    "\x0e" "\x1f" "中")
  "Characters around the control-character boundary, including NUL.")

(defun tuned-pure-model--control-count (text)
  "Count the characters of TEXT that the binary regexp counts."
  (let ((count 0))
    (mapc (lambda (char)
            (when (or (<= 1 char 7) (= char 11) (<= 14 char 31))
              (cl-incf count)))
          text)
    count))

(ert-deftest tuned-pure-model-binary-agrees ()
  "The Lean binary model and `tuned-dired-preview--binary-text-p' agree."
  (tuned-pure-model--assert-source 'tuned-dired)
  (let ((state tuned-pure-model--seed)
        (cases nil)
        (expected nil))
    (dotimes (index 300)
      (let ((step (tuned-pure-model--string
                   tuned-pure-model--binary-alphabet
                   (mod (* index 11) 41)
                   state)))
        (setq state (cdr step))
        (let* ((text (car step))
               (nul (if (string-search "\0" text) 1 0)))
          (push (format "%d\t%d\t%d"
                        nul (length text) (tuned-pure-model--control-count text))
                cases)
          (push (if (tuned-dired-preview--binary-text-p text) "1" "0")
                expected))))
    (setq cases (nreverse cases))
    (setq expected (nreverse expected))
    (tuned-pure-model--compare "binary" cases expected)))

;;; Recent files

(ert-deftest tuned-pure-model-recent-agrees ()
  "The Lean loop and `tuned-home--recent-files' choose the same entries."
  (tuned-pure-model--assert-source 'tuned-home)
  (let ((state tuned-pure-model--seed)
        (recentf-exclude nil)
        (recentf-keep (list (lambda (file) (string-suffix-p "-1" file))))
        (tuned-home--recentf-unclean t)
        (cases nil)
        (expected nil))
    (dotimes (index 200)
      (let* ((step (tuned-pure-model--string
                    '("0" "1") (mod (* index 7) 23) state))
             (flags (car step))
             ;; At least one, and at least one kept entry, so that no
             ;; output line is empty.
             (flags (concat flags "1"))
             (tuned-home-recent-count (1+ (mod index 10)))
             (recentf-list
              (cl-loop for i from 0 below (length flags)
                       collect (format "/nowhere/f%d-%c" i (aref flags i)))))
        (setq state (cdr step))
        (push (format "%d\t%s" tuned-home-recent-count flags) cases)
        (push (mapconcat (lambda (file)
                           (number-to-string
                            (seq-position recentf-list file)))
                         (tuned-home--recent-files)
                         ",")
              expected)))
    (setq cases (nreverse cases))
    (setq expected (nreverse expected))
    (tuned-pure-model--compare "recent" cases expected)))

(defun tuned-pure-model--bits (count)
  "Every list of COUNT booleans."
  (if (zerop count)
      (list nil)
    (cl-loop for rest in (tuned-pure-model--bits (1- count))
             collect (cons nil rest)
             collect (cons t rest))))

(defun tuned-pure-model--row (values)
  "VALUES, booleans, as the checker's tab-separated 0 and 1."
  (mapconcat (lambda (value) (if value "1" "0")) values "\t"))

(ert-deftest tuned-pure-model-term-session-agrees ()
  "Every kind of start is judged as the Lean model judges it."
  (tuned-pure-model--assert-source 'tuned-core)
  (let (cases expected)
    (pcase-dolist (`(,display ,daemon ,batch ,zero ,author)
                   (tuned-pure-model--bits 5))
      (dolist (switch (if zero '("0") '(nil "" "1")))
        (push (tuned-pure-model--row (list display daemon batch zero author))
              cases)
        (cl-letf (((symbol-function 'tuned-author-config-enabled-p)
                   (lambda () author)))
          (push (if (tuned-term-session-p display daemon batch switch) "1" "0")
                expected))))
    (tuned-pure-model--compare "term" (nreverse cases) (nreverse expected))))

(ert-deftest tuned-pure-model-tmux-move-agrees ()
  "The window keys do what the model does, in the same order."
  (tuned-pure-model--assert-source 'tuned-tmux-terminal)
  (let (cases expected)
    (pcase-dolist (`(,window ,in-tmux ,save) (tuned-pure-model--bits 3))
      ;; `tuned-tmux--move' and `tuned-tmux-next' share the model.
      (dolist (command (list (lambda () (tuned-tmux--move 'left "-L"))
                             #'tuned-tmux-next))
        (let ((actions nil)
              (tuned-tmux-save-on-switch save))
          (cl-letf (((symbol-function 'tuned-tmux-p) (lambda () in-tmux))
                    ((symbol-function 'save-some-buffers)
                     (lambda (&rest _) (push "save" actions)))
                    ((symbol-function 'call-process)
                     (lambda (&rest _) (push "pane" actions) 0)))
            (save-window-excursion
              (delete-other-windows)
              ;; A window on the left, and so a next window too.
              (when window
                (select-window (split-window-right)))
              (let ((before (selected-window)))
                (funcall command)
                (unless (eq before (selected-window))
                  (push "select" actions)))))
          (push (tuned-pure-model--row (list window in-tmux save)) cases)
          (push (concat "move:" (string-join (reverse actions) ",")) expected))))
    (tuned-pure-model--compare "move" (nreverse cases) (nreverse expected))))

(ert-deftest tuned-pure-model-tmux-paste-agrees ()
  "The same clipboard contents count as new in Lisp and in the model."
  (tuned-pure-model--assert-source 'tuned-tmux-terminal)
  (let (cases expected)
    (dolist (status '(0 1))
      (dolist (text '("" "a" "b" "中 文"))
        (dolist (last '(nil "" "a" "中 文"))
          (push (format "%d\t%s\t%s" (if (zerop status) 1 0) text (or last "-"))
                cases)
          (let ((out (tuned-tmux--foreign-text status text last)))
            (push (if out (concat "some:" out) "none") expected)))))
    (tuned-pure-model--compare "paste" (nreverse cases) (nreverse expected))))

(ert-deftest tuned-pure-model-tmux-stale-agrees ()
  "The same buffers are read again in Lisp and in the model."
  (tuned-pure-model--assert-source 'tuned-tmux-terminal)
  (let (cases expected)
    (with-temp-buffer
      (pcase-dolist (`(,file ,modified ,remote ,readable ,current)
                     (tuned-pure-model--bits 5))
        (setq buffer-file-name (and file "/nowhere/file"))
        (cl-letf (((symbol-function 'buffer-modified-p)
                   (lambda (&rest _) modified))
                  ((symbol-function 'file-remote-p) (lambda (&rest _) remote))
                  ((symbol-function 'file-readable-p)
                   (lambda (&rest _) readable))
                  ((symbol-function 'verify-visited-file-modtime)
                   (lambda (&rest _) current)))
          (push (if (tuned-tmux--stale-p (current-buffer)) "1" "0") expected))
        (push (tuned-pure-model--row
               (list file modified remote readable current))
              cases))
      (setq buffer-file-name nil))
    (tuned-pure-model--compare "stale" (nreverse cases) (nreverse expected))))

(provide 'tuned-pure-model-tests)
;;; tuned-pure-model-tests.el ends here
