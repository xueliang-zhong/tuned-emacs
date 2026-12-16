;;; tuned-git-log-tests.el --- the log of one file -*- lexical-binding: t; -*-

;; The comparison with the Lean model is `tuned-pure-model-git-log-agrees'.

;;; Code:

(require 'ert)
(require 'cl-lib)
(require 'subr-x)
(require 'tuned-git-log)
(require 'tuned-panel)
(require 'tuned-git-test-kit)

(ert-deftest tuned-git-log-split-keeps-the-half-line ()
  (should (equal (tuned-git-log--split "" "a\nb") '(("a") . "b")))
  (should (equal (tuned-git-log--split "b" "c\n\n中") '(("bc" "") . "中")))
  (should (equal (tuned-git-log--split "" "") '(nil . ""))))

(ert-deftest tuned-git-log-ignores-an-older-run ()
  "Output that arrives after a refresh does not reach the new log."
  (with-temp-buffer
    (tuned-git-log-mode)
    (let ((old (tuned-git-log--begin)))
      (tuned-git-log--chunk old "1111111\t\told")
      (let ((new (tuned-git-log--begin)))
        (tuned-git-log--chunk old " tail\n2222222\t\tstale\n")
        (tuned-git-log--finish old 0)
        (tuned-git-log--chunk new "3333333\t\tfresh\n")
        (tuned-git-log--finish new 0)
        (tuned-git-log--chunk new "4444444\t\tlate\n")))
    (should (equal (cdr (split-string (buffer-string) "\n" t))
                   '("3333333 fresh")))))

(ert-deftest tuned-git-log-says-how-it-ended ()
  (with-temp-buffer
    (tuned-git-log-mode)
    (tuned-git-log--finish (tuned-git-log--begin) 0)
    (should (string-search "No commits" (buffer-string)))
    (tuned-git-log--finish (tuned-git-log--begin) 128)
    (should (string-search "git log failed (128)" (buffer-string)))
    (let ((tuned-git-log-limit 1)
          (run (tuned-git-log--begin)))
      (tuned-git-log--chunk run "1111111\t\tone\n")
      (tuned-git-log--finish run 0)
      (should (string-search "Only the newest 1 commits" (buffer-string))))))

(defun tuned-git-log-test--wait (buffer)
  "Wait until the log in BUFFER has ended."
  (let ((end (+ (float-time) 10)))
    (while (and (not (buffer-local-value 'tuned-git-log--finished buffer))
                (< (float-time) end))
      (accept-process-output nil 0.02))
    (should (buffer-local-value 'tuned-git-log--finished buffer))))

(ert-deftest tuned-git-log-lists-a-file-across-a-rename ()
  "Only the file's commits, newest first, the rename followed; the command
returns before git has answered; RET shows the commit at point."
  (skip-unless (executable-find "git"))
  (let* ((repo (file-name-as-directory (make-temp-file "tuned-log-" t)))
         (process-environment (tuned-git-test--environment))
         (vc-handled-backends nil)
         (said (make-temp-file "tuned-log-message-"))
         (log nil))
    (unwind-protect
        (cl-flet ((commit (file text message)
                    (write-region text nil (expand-file-name file repo) nil 'silent)
                    (tuned-git-test--run-ok repo "add" "-A")
                    ;; The message goes through a file: Windows Emacs passes
                    ;; only its ANSI code page on a command line.
                    (let ((coding-system-for-write 'utf-8-unix))
                      (write-region message nil said nil 'silent))
                    (tuned-git-test--run-ok repo "commit" "-qF" said)))
          (tuned-git-test--run-ok repo "init" "-q")
          (commit "old name.txt" "one\ntwo\nthree\n" "first 中文")
          (commit "other.txt" "x\n" "unrelated")
          (tuned-git-test--run-ok repo "mv" "old name.txt" "new name.txt")
          (tuned-git-test--run-ok repo "commit" "-qm" "rename")
          (commit "new name.txt" "one\ntwo\nthree\nfour\n" "fourth")
          (save-window-excursion
            (with-current-buffer
                (find-file-noselect (expand-file-name "new name.txt" repo))
              (tuned-git-log-file))
            (setq log (get-buffer "*git-log: new name.txt*"))
            (should (eq (window-buffer) log))
            (should-not (buffer-local-value 'tuned-git-log--finished log))
            (tuned-git-log-test--wait log)
            (with-current-buffer log
              (should (equal (mapcar (lambda (line)
                                       (car (last (split-string line ": "))))
                                     (cdr (split-string (buffer-string) "\n" t)))
                             '("fourth" "rename" "first 中文")))
              (goto-char (point-min))
              (forward-line 1)
              (let (shown)
                (cl-letf (((symbol-function 'tuned-git-show-commit)
                           (lambda (hash) (setq shown hash))))
                  (tuned-git-log-visit))
                (should (string-match-p "\\`[0-9a-f]+\\'" shown)))
              ;; Asked again, the same buffer is filled again.
              (tuned-git-log-refresh)
              (tuned-git-log-test--wait log)
              (should (= (count-lines (point-min) (point-max)) 4)))))
      (dolist (buffer (buffer-list))
        (when (or (eq buffer log)
                  (and (buffer-file-name buffer)
                       (file-in-directory-p (buffer-file-name buffer) repo)))
          (kill-buffer buffer)))
      (delete-file said)
      (delete-directory repo t))))

;;; The window

(defmacro tuned-git-log-test--with-logs (&rest body)
  "Run BODY with `log' and `list' buffers in a frame of one window."
  `(let ((log (generate-new-buffer "*git-log: f*"))
         (list (generate-new-buffer "*quickfix*")))
     (unwind-protect
         (save-window-excursion
           (delete-other-windows)
           (with-current-buffer log
             (tuned-git-log-mode)
             (setq tuned-git-log--file "/repo/f"))
           ,@body)
       (kill-buffer log)
       (kill-buffer list))))

(ert-deftest tuned-git-log-is-shown-at-the-bottom ()
  "The log takes the quickfix list's window; the file's window stays; `q'
closes the log's."
  (let ((tuned-panel-mode nil))
    (tuned-git-log-test--with-logs
     (let ((source (selected-window))
           (shown (window-buffer)))
       (display-buffer-in-side-window
        list '((side . bottom) (slot . 0) (dedicated . t)))
       (tuned-git-log--show log)
       (should (eq (window-buffer) log))
       (should (eq (window-parameter nil 'window-side) 'bottom))
       (should (= (count-windows) 2))
       (should (eq (window-buffer source) shown))
       (quit-window)
       (should (= (count-windows) 1))
       (should (eq (window-buffer source) shown))))))

(ert-deftest tuned-git-log-is-a-tab-of-the-bottom-panel ()
  "With the panel on, the log is a tab beside the quickfix list."
  (let ((mode tuned-panel-mode)
        (tuned-panel--pins nil))
    (tuned-panel-mode 1)
    (unwind-protect
        (tuned-git-log-test--with-logs
         (tuned-git-log--show log)
         (should (eq (window-buffer) log))
         (should (eq (window-parameter nil 'tuned-panel) 'bottom))
         (should (memq log (tuned-panel--buffers 'bottom)))
         (should (equal (tuned-panel--tab-name log) " Log f ")))
      (unless mode (tuned-panel-mode -1)))))

(ert-deftest tuned-git-log-needs-a-file ()
  (with-temp-buffer
    (should-error (tuned-git-log-file) :type 'user-error)))

(provide 'tuned-git-log-tests)
;;; tuned-git-log-tests.el ends here
