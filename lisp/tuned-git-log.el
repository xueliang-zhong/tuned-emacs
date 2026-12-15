;;; tuned-git-log.el --- A file's Git log, drawn while git prints it -*- lexical-binding: t; -*-

;; Author: Xueliang Zhong
;; Version: 0.1.0
;; Package-Requires: ((emacs "30.1") (tuned-async "0.1.0"))
;; Keywords: tools, vc

;;; Commentary:
;; `tuned-git-log-file' lists the commits that touched the file in the current
;; buffer, renames followed.  The buffer is shown at once and git runs
;; asynchronously; each commit is inserted as it arrives, so a long history
;; shows its newest commits while git is still walking the old ones.  `RET'
;; shows the commit at point.
;;
;; lean/Tuned/GitLog.lean proves that where the pipe cuts the output does not
;; matter, that only whole lines are drawn before the end, and that an older
;; run cannot write into a newer log.

;;; Code:

(require 'tuned-help) ; the ? key
(require 'tuned-async)
(require 'tuned-spinner)
(require 'tuned-git-core)
(require 'tuned-git-show)
(require 'tuned-quickfix) ; the log is shown as the quickfix list is

(defvar tuned-panel-mode)
(declare-function tuned-panel-pin "tuned-panel" (buffer role label))
(declare-function tuned-panel-show "tuned-panel" (buffer &optional select))

(defgroup tuned-git-log nil
  "The Git log of a file."
  :group 'tools
  :prefix "tuned-git-log-")

(defcustom tuned-git-log-limit 5000
  "The most commits one log lists."
  :type 'natnum)

(defconst tuned-git-log-format "--format=%h%x09%D%x09%ad %an: %s"
  "`tuned-git-core-log-format' with the date and author before the subject.")

(defvar-local tuned-git-log--run 0
  "The number of the run that may write into this buffer.")
(defvar-local tuned-git-log--file nil
  "The file whose log this buffer shows.")
(defvar-local tuned-git-log--pending ""
  "The output after the last newline, not drawn yet.")
(defvar-local tuned-git-log--count 0
  "The lines drawn by this run.")
(defvar-local tuned-git-log--finished nil
  "Non-nil once the run has ended.")

;;; The log on screen

(defun tuned-git-log--split (pending chunk)
  "Return (LINES . REST) for CHUNK of output that follows PENDING.
LINES are the whole lines, without newlines; REST is what follows the last."
  (let* ((parts (split-string (concat pending chunk) "\n"))
         (rest (car (last parts))))
    (cons (butlast parts) rest)))

(defun tuned-git-log--insert (lines)
  "Append LINES to the log, leaving point where it is."
  (when lines
    (let ((inhibit-read-only t))
      (save-excursion
        (goto-char (point-max))
        (dolist (line lines)
          (tuned-git-show-insert-commit line)
          (setq tuned-git-log--count (1+ tuned-git-log--count)))))))

(defun tuned-git-log--begin ()
  "Empty the log for a new run and return the run's number."
  (let ((inhibit-read-only t))
    (erase-buffer)
    (insert (propertize (format "Log of %s\n"
                                (file-name-nondirectory
                                 (or tuned-git-log--file "")))
                        'face 'tuned-git-status-heading)))
  (goto-char (point-max))
  (setq tuned-git-log--pending ""
        tuned-git-log--count 0
        tuned-git-log--finished nil
        tuned-git-log--run (1+ tuned-git-log--run)))

(defun tuned-git-log--current-p (run)
  "Non-nil if RUN may still write into this buffer."
  (and (= run tuned-git-log--run) (not tuned-git-log--finished)))

(defun tuned-git-log--chunk (run chunk)
  "Draw the whole lines that CHUNK of RUN's output completes."
  (when (tuned-git-log--current-p run)
    (let ((split (tuned-git-log--split tuned-git-log--pending chunk)))
      (setq tuned-git-log--pending (cdr split))
      (tuned-git-log--insert (car split)))))

(defun tuned-git-log--finish (run code)
  "End RUN, whose git exited with CODE."
  (when (tuned-git-log--current-p run)
    (unless (equal tuned-git-log--pending "")
      (tuned-git-log--insert (list tuned-git-log--pending)))
    (setq tuned-git-log--pending ""
          tuned-git-log--finished t)
    (when-let* ((note (cond
                       ((not (eql code 0)) (format "git log failed (%s)" code))
                       ((= tuned-git-log--count 0) "No commits")
                       ((>= tuned-git-log--count tuned-git-log-limit)
                        (format "Only the newest %d commits"
                                tuned-git-log-limit)))))
      (let ((inhibit-read-only t))
        (save-excursion
          (goto-char (point-max))
          (insert (propertize note 'face 'tuned-git-status-comment) "\n"))))
    (tuned-spinner-mode-line-stop)))

;;; The run

(defun tuned-git-log-refresh (&rest _)
  "Read the log again."
  (interactive)
  (unless tuned-git-log--file
    (user-error "This buffer is not a Git log"))
  (let ((run (tuned-git-log--begin)))
    (tuned-spinner-mode-line-start "git log")
    ;; The slot stops the run this one replaces.
    (tuned-async-run
     :name "tuned-git-log"
     :command (tuned-git-core-git-command
               (list "log" "--no-color" "--decorate=full" "--follow"
                     "--date=short" "-n" (number-to-string tuned-git-log-limit)
                     tuned-git-log-format "--"
                     (file-name-nondirectory tuned-git-log--file)))
     :directory (file-name-directory tuned-git-log--file)
     :slot 'log
     :on-output (lambda (chunk) (tuned-git-log--chunk run chunk))
     :on-done (lambda (_output code) (tuned-git-log--finish run code)))))

(defun tuned-git-log-visit ()
  "Show the commit at point."
  (interactive)
  (if-let* ((commit (get-text-property (line-beginning-position)
                                       'tuned-git-status-commit)))
      (tuned-git-show-commit commit)
    (user-error "No commit at point")))

(defvar-keymap tuned-git-log-mode-map
  :doc "Keymap for `tuned-git-log-mode'."
  :parent special-mode-map
  "RET" #'tuned-git-log-visit
  "<return>" #'tuned-git-log-visit)

(define-derived-mode tuned-git-log-mode special-mode "Git-Log"
  "Major mode for `tuned-git-log-file' buffers."
  (tuned-spinner-mode-line-install)
  (setq-local truncate-lines t
              revert-buffer-function #'tuned-git-log-refresh))
(tuned-help-bind tuned-git-log-mode-map)

(tuned-help-define-menu tuned-git-log-mode
  ("Commit"
   ("RET" "Show the commit" tuned-git-log-visit))
  ("Move"
   ("<" "Go to the beginning" beginning-of-buffer)
   (">" "Go to the end" end-of-buffer)))

;;; The window

(defun tuned-git-log--show (buffer)
  "Show the log BUFFER where the quickfix list is shown, and select it.
With `tuned-panel-mode' on it is a tab of the quickfix list's panel, the
bottom one unless `tuned-panel-layout' says otherwise.  Without, it takes
the bottom side window, at the quickfix list's height."
  (if (bound-and-true-p tuned-panel-mode)
      (progn
        (tuned-panel-pin buffer 'quickfix
                         (format "Log %s"
                                 (file-name-nondirectory
                                  (buffer-local-value 'tuned-git-log--file
                                                      buffer))))
        (tuned-panel-show buffer t))
    (select-window
     (display-buffer-in-side-window
      buffer
      `((side . bottom)
        (slot . 0)
        (window-height . ,tuned-quickfix-height)
        (preserve-size . (nil . t))
        (dedicated . t))))))

;;;###autoload
(defun tuned-git-log-file ()
  "Show the commits that touched the file in this buffer.
The log opens at once at the bottom, as the quickfix list does, and fills
as git prints it."
  (interactive)
  (unless buffer-file-name
    (user-error "This buffer visits no file"))
  (let ((file (file-truename buffer-file-name)))
    (unless (locate-dominating-file file ".git")
      (user-error "Not inside a Git repository"))
    (let ((buffer (or (seq-find (lambda (buffer)
                                  (equal (buffer-local-value
                                          'tuned-git-log--file buffer)
                                         file))
                                (buffer-list))
                      (generate-new-buffer
                       (format "*git-log: %s*" (file-name-nondirectory file))))))
      (with-current-buffer buffer
        (unless (derived-mode-p 'tuned-git-log-mode)
          (tuned-git-log-mode))
        (setq tuned-git-log--file file
              default-directory (file-name-directory file))
        (tuned-git-log-refresh))
      (tuned-git-log--show buffer))))

(require 'evil nil t) ; evil-define-key* below is a function, safe in compiled code
(with-eval-after-load 'evil
  (evil-define-key* 'normal tuned-git-log-mode-map
    (kbd "RET") #'tuned-git-log-visit
    (kbd "<return>") #'tuned-git-log-visit
    "q" #'quit-window
    "gr" #'tuned-git-log-refresh))

(provide 'tuned-git-log)
;;; tuned-git-log.el ends here
