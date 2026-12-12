;;; tuned-tmux-terminal-tests.el --- tests for tmux support -*- lexical-binding: t; -*-

;; No test starts tmux or touches the clipboard: `call-process',
;; `call-process-region' and `executable-find' are replaced, so the suite runs
;; the same on Linux, macOS and Windows.

;;; Code:

(require 'ert)
(require 'cl-lib)
(require 'tuned-tmux-terminal)

(defmacro tuned-tmux-test--in-tmux (calls &rest body)
  "Run BODY as inside tmux, collecting each tmux argument list in CALLS."
  (declare (indent 1))
  `(let ((,calls nil))
     (cl-letf (((symbol-function 'tuned-tmux-p) (lambda () t))
               ((symbol-function 'call-process)
                (lambda (_program _in _out _display &rest args)
                  (push args ,calls)
                  0)))
       (let ((process-environment (cons "TMUX_PANE=%7" process-environment)))
         (save-window-excursion
           (delete-other-windows)
           ,@body)))))

(ert-deftest tuned-tmux-moves-between-windows-before-leaving ()
  "A window in that direction is selected, and tmux is not asked."
  (tuned-tmux-test--in-tmux calls
    (let ((left (selected-window))
          (right (split-window-right)))
      (tuned-tmux-right)
      (should (eq (selected-window) right))
      (tuned-tmux-left)
      (should (eq (selected-window) left))
      (should-not calls))))

(ert-deftest tuned-tmux-leaves-emacs-at-the-edge ()
  "With no window that way, tmux moves from this pane."
  (tuned-tmux-test--in-tmux calls
    (let ((tuned-tmux-save-on-switch nil))
      (tuned-tmux-left)
      (tuned-tmux-right)
      (tuned-tmux-up)
      (tuned-tmux-down)
      (should (equal (nreverse calls)
                     (mapcar (lambda (flag) (list "select-pane" "-t" "%7" flag))
                             '("-L" "-R" "-U" "-D")))))))

(ert-deftest tuned-tmux-next-cycles-then-goes-to-the-last-pane ()
  "C-w C-w cycles the windows; with one window it takes the last pane."
  (tuned-tmux-test--in-tmux calls
    (let ((tuned-tmux-save-on-switch nil)
          (first (selected-window))
          (second (split-window-right)))
      (tuned-tmux-next)
      (should (eq (selected-window) second))
      (should-not calls)
      (delete-window first)
      (tuned-tmux-next)
      (should (equal calls '(("select-pane" "-l")))))))

(ert-deftest tuned-tmux-next-without-a-last-pane-takes-the-next ()
  "When tmux has no last pane, C-w C-w still leaves for the next one."
  (let (calls)
    (cl-letf (((symbol-function 'tuned-tmux-p) (lambda () t))
              ((symbol-function 'call-process)
               (lambda (_program _in _out _display &rest args)
                 (push args calls)
                 (if (member "-l" args) 1 0))))
      (let ((tuned-tmux-save-on-switch nil))
        (save-window-excursion
          (delete-other-windows)
          (tuned-tmux-next))))
    (should (equal (nreverse calls)
                   '(("select-pane" "-l") ("select-pane" "-t" ":.+"))))))

(ert-deftest tuned-tmux-saves-files-before-leaving ()
  "A modified file is on disk before the other pane gets the keys."
  (let ((file (make-temp-file "tuned-tmux-test-")))
    (unwind-protect
        (tuned-tmux-test--in-tmux calls
          (find-file file)
          (insert "changed")
          (tuned-tmux-left)
          (should-not (buffer-modified-p))
          (should calls)
          (with-temp-buffer
            (insert-file-contents file)
            (should (string-prefix-p "changed" (buffer-string))))
          (kill-buffer (get-file-buffer file)))
      (delete-file file))))

(ert-deftest tuned-tmux-does-nothing-outside-tmux ()
  "Without tmux the edge is just the edge."
  (let (calls)
    (cl-letf (((symbol-function 'tuned-tmux-p) (lambda () nil))
              ((symbol-function 'call-process)
               (lambda (&rest args) (push args calls) 0)))
      (save-window-excursion
        (delete-other-windows)
        (tuned-tmux-left)
        (tuned-tmux-next)
        (should-not calls)))))

(ert-deftest tuned-tmux-copies-to-the-system-and-to-tmux ()
  "Both get the text; outside tmux only the system clipboard does."
  (cl-letf (((symbol-function 'executable-find)
             (lambda (name &rest _) (equal name "pbcopy"))))
    (cl-letf (((symbol-function 'tuned-tmux-p) (lambda () t)))
      (should (equal (tuned-tmux-copy-commands)
                     '(("pbcopy") ("tmux" "load-buffer" "-w" "-"))))
      (should (equal (tuned-tmux-paste-command) '("pbpaste"))))
    (cl-letf (((symbol-function 'tuned-tmux-p) (lambda () nil)))
      (should (equal (tuned-tmux-copy-commands) '(("pbcopy")))))))

(ert-deftest tuned-tmux-uses-the-tmux-buffer-without-a-system-clipboard ()
  "Over ssh, tmux is the clipboard; with neither there is no command."
  (cl-letf (((symbol-function 'executable-find) #'ignore))
    (cl-letf (((symbol-function 'tuned-tmux-p) (lambda () t)))
      (should (equal (tuned-tmux-paste-command) '("tmux" "save-buffer" "-"))))
    (cl-letf (((symbol-function 'tuned-tmux-p) (lambda () nil)))
      (should-not (tuned-tmux-copy-commands))
      (should-not (tuned-tmux-paste-command)))))

(ert-deftest tuned-tmux-paste-skips-our-own-copy ()
  "Our own text is not pasted back, another program's is, a failure is not."
  (let ((clipboard "mine")
        (status 0)
        (tuned-tmux--last-copy nil))
    (cl-letf (((symbol-function 'tuned-tmux-paste-command) (lambda () '("p")))
              ((symbol-function 'tuned-tmux-copy-commands) #'ignore)
              ((symbol-function 'call-process)
               (lambda (&rest _) (insert clipboard) status)))
      (tuned-tmux--cut "mine")
      (should-not (tuned-tmux--paste))
      (setq clipboard "theirs")
      (should (equal (tuned-tmux--paste) "theirs"))
      (setq status 1)
      (should-not (tuned-tmux--paste)))))

(ert-deftest tuned-tmux-reverts-only-unmodified-changed-files ()
  "A change on disk is read; a buffer with edits of its own is left alone."
  (let ((clean (make-temp-file "tuned-tmux-clean-"))
        (edited (make-temp-file "tuned-tmux-edited-")))
    (unwind-protect
        (let ((clean-buffer (find-file-noselect clean))
              (edited-buffer (find-file-noselect edited)))
          (with-current-buffer edited-buffer (insert "mine"))
          (dolist (file (list clean edited))
            (write-region "theirs" nil file nil 'quiet)
            ;; Beyond the resolution of any file system's clock.
            (set-file-times file (time-add (current-time) 10)))
          (tuned-tmux-revert-changed-files)
          (should (equal (with-current-buffer clean-buffer (buffer-string))
                         "theirs"))
          (should (equal (with-current-buffer edited-buffer (buffer-string))
                         "mine"))
          (with-current-buffer edited-buffer (set-buffer-modified-p nil))
          (kill-buffer clean-buffer)
          (kill-buffer edited-buffer))
      (delete-file clean)
      (delete-file edited))))

(ert-deftest tuned-tmux-mode-remaps-the-window-keys-and-restores ()
  "The mode takes over Evil's window commands and undoes all it set."
  (let ((cut interprogram-cut-function)
        (paste interprogram-paste-function))
    (cl-letf (((symbol-function 'executable-find)
               (lambda (name &rest _) (member name '("pbcopy" "pbpaste")))))
      (unwind-protect
          (progn
            (tuned-tmux-terminal-mode 1)
            (tuned-tmux-terminal-mode 1)
            (dolist (pair '((evil-window-left . tuned-tmux-left)
                            (evil-window-right . tuned-tmux-right)
                            (evil-window-up . tuned-tmux-up)
                            (evil-window-down . tuned-tmux-down)
                            (evil-window-next . tuned-tmux-next)))
              (should (eq (command-remapping (car pair)) (cdr pair))))
            (should (eq interprogram-cut-function #'tuned-tmux--cut)))
        (tuned-tmux-terminal-mode -1)))
    (should-not (command-remapping 'evil-window-left))
    (should (eq interprogram-cut-function cut))
    (should (eq interprogram-paste-function paste))))

(ert-deftest tuned-tmux-decodes-control-function-keys ()
  "Inside tmux C-<f4> arrives as a key; outside nothing is defined."
  (let ((input-decode-map (make-sparse-keymap)))
    (cl-letf (((symbol-function 'tuned-tmux-p) #'ignore))
      (tuned-tmux--decode-keys)
      (should-not (vectorp (lookup-key input-decode-map "\e[1;5S"))))
    (cl-letf (((symbol-function 'tuned-tmux-p) (lambda () t)))
      (tuned-tmux--decode-keys)
      (should (equal (lookup-key input-decode-map "\e[1;5S") [C-f4])))))

(provide 'tuned-tmux-terminal-tests)
;;; tuned-tmux-terminal-tests.el ends here
