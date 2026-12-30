;;; tuned-tmux-terminal.el --- Emacs in a terminal, inside tmux -*- lexical-binding: t; -*-

;; Author: Xueliang Zhong
;; Version: 0.1.0
;; Package-Requires: ((emacs "30.1"))
;; Keywords: terminals, convenience

;;; Commentary:
;; `tuned-tmux-terminal-mode' gives `emacs -nw' what Neovim gets from
;; vim-tmux-navigator and `clipboard=unnamedplus':
;;
;;   C-w h/j/k/l   move between Emacs windows, and on to the tmux pane
;;                 beyond the edge (Evil's window keys, so SPC w h too)
;;   C-w C-w       next window; with one window, the last tmux pane
;;   clipboard     kills go to the system clipboard and the tmux buffer,
;;                 which tmux forwards to the terminal, over ssh too
;;   focus         files changed on disk are read again on return
;;
;; Leaving for another pane saves the modified files first.
;;
;; tmux must pass C-w through to Emacs.  A vim-tmux-navigator setup only
;; does that for processes it takes for Vim, so add Emacs to its `is_vim'
;; pattern in tmux.conf:
;;
;;   grep -iqE '^[^TXZ ]+ +(.*/)?(g?(view|n?vim?x?)(diff)?|emacs[^/]*)$'
;;
;; Write it without backslashes: inside tmux's double quotes `\\S' becomes
;; `S', and on macOS the process name of Emacs is its whole path.

;;; Code:

(eval-when-compile (require 'tuned-tel))

(require 'seq)

(defgroup tuned-tmux-terminal nil
  "Emacs in a terminal, inside tmux."
  :group 'terminals)

(defcustom tuned-tmux-save-on-switch t
  "Non-nil saves modified file buffers before leaving for a tmux pane."
  :type 'boolean)

;;; tmux

(defun tuned-tmux-p ()
  "Non-nil when this Emacs runs inside tmux."
  (let ((tmux (getenv "TMUX")))
    (and tmux (not (string-empty-p tmux)) (executable-find "tmux") t)))

(defun tuned-tmux--select-pane (flag)
  "Ask tmux to move from this pane: FLAG is -L, -R, -U, -D or -l.
-l, the last pane, goes to the next pane when there is no last one."
  (when (tuned-tmux-p)
    (when tuned-tmux-save-on-switch
      (let ((inhibit-message t))
        (save-some-buffers t)))
    (let ((pane (getenv "TMUX_PANE")))
      (if (equal flag "-l")
          ;; -l takes no target pane, and fails when the last pane is gone.
          (unless (eql 0 (call-process "tmux" nil nil nil "select-pane" "-l"))
            (call-process "tmux" nil 0 nil "select-pane" "-t" ":.+"))
        (apply #'call-process "tmux" nil 0 nil "select-pane"
               (if pane (list "-t" pane flag) (list flag)))))))

;;; Windows

(defun tuned-tmux--move (direction flag)
  "Select the window in DIRECTION, or the tmux pane FLAG names at the edge."
  (let ((window (window-in-direction direction nil t)))
    (if (and window (not (window-minibuffer-p window)))
        (select-window window)
      (tuned-tmux--select-pane flag))))

(defun tuned-tmux-left ()
  "Go to the window, or tmux pane, on the left."
  (interactive)
  (tuned-tmux--move 'left "-L"))

(defun tuned-tmux-right ()
  "Go to the window, or tmux pane, on the right."
  (interactive)
  (tuned-tmux--move 'right "-R"))

(defun tuned-tmux-up ()
  "Go to the window, or tmux pane, above."
  (interactive)
  (tuned-tmux--move 'above "-U"))

(defun tuned-tmux-down ()
  "Go to the window, or tmux pane, below."
  (interactive)
  (tuned-tmux--move 'below "-D"))

(defun tuned-tmux-next ()
  "Go to the next window, or with only one, to the last tmux pane."
  (interactive)
  (if (one-window-p 'nomini)
      (tuned-tmux--select-pane "-l")
    (select-window (next-window nil 'nomini))))

;;; Clipboard

(defun tuned-tmux-system-clipboard ()
  "Return (COPY . PASTE) command lists of this system's clipboard, or nil."
  (cond ((executable-find "pbcopy") '(("pbcopy") . ("pbpaste")))
        ((and (getenv "WAYLAND_DISPLAY") (executable-find "wl-copy"))
         '(("wl-copy") . ("wl-paste" "-n")))
        ((and (getenv "DISPLAY") (executable-find "xclip"))
         '(("xclip" "-selection" "clipboard")
           . ("xclip" "-selection" "clipboard" "-o")))))

(defun tuned-tmux-copy-commands ()
  "Return every command that should receive a kill."
  (delq nil
        (list (car (tuned-tmux-system-clipboard))
              ;; -w also sends it to the outer terminal's clipboard.
              (and (tuned-tmux-p) '("tmux" "load-buffer" "-w" "-")))))

(defun tuned-tmux-paste-command ()
  "Return the command that prints the clipboard, or nil."
  (or (cdr (tuned-tmux-system-clipboard))
      (and (tuned-tmux-p) '("tmux" "save-buffer" "-"))))

(defvar tuned-tmux--last-copy nil
  "The last text copied out, so it is not pasted back as a new kill.")

(defun tuned-tmux--cut (text)
  "Put TEXT on the clipboard."
  (setq tuned-tmux--last-copy text)
  (let ((coding-system-for-write 'utf-8))
    (dolist (command (tuned-tmux-copy-commands))
      (apply #'call-process-region text nil (car command) nil 0 nil
             (cdr command)))))

(defun tuned-tmux--foreign-text (status text last)
  "TEXT when another program put it on the clipboard, else nil.
STATUS is the exit of the paste command and LAST our own last copy."
  (declare (ftype (function (integer string (or null string)) (or null string))))
  (and (eql status 0)
       (not (string-empty-p text))
       (not (equal text last))
       text))

(tel-declare tuned-tmux--foreign-text
  ((status int) (text string) (last (or null string))) (or null string))

(tel-theorem tmux-paste-is-foreign
    ((status int) (text string) (out string) (last (or null string)))
  :prop (iff (equal (tuned-tmux--foreign-text status text last) out)
             (and (equal out text)
                  (= status 0)
                  (not (equal text ""))
                  (not (equal text last))))
  :by ((unfold tuned-tmux--foreign-text) (grind)))

(defun tuned-tmux--paste ()
  "Return the clipboard's text when another program put it there."
  (when-let* ((command (tuned-tmux-paste-command)))
    (with-temp-buffer
      (let* ((coding-system-for-read 'utf-8)
             (status (apply #'call-process (car command) nil t nil
                            (cdr command))))
        (tuned-tmux--foreign-text status (buffer-string)
                                  tuned-tmux--last-copy)))))

;;; Files changed outside Emacs

(defun tuned-tmux--stale-p (buffer)
  "Non-nil when BUFFER should be read again from its file.
A buffer with edits of its own never is."
  (with-current-buffer buffer
    (and buffer-file-name
         (not (buffer-modified-p))
         (not (file-remote-p buffer-file-name))
         (file-readable-p buffer-file-name)
         (not (verify-visited-file-modtime buffer)))))

(defun tuned-tmux-revert-changed-files ()
  "Read again every unmodified file buffer whose file changed on disk."
  (dolist (buffer (buffer-list))
    (when (tuned-tmux--stale-p buffer)
      (with-current-buffer buffer
        (with-demoted-errors "tuned-tmux revert: %S"
          (revert-buffer t t t))))))

(defun tuned-tmux--focus-changed ()
  "Check the files when the terminal gets the focus back."
  (when (seq-some (lambda (frame) (eq (frame-focus-state frame) t))
                  (frame-list))
    (tuned-tmux-revert-changed-files)))

;;; Keys

(defconst tuned-tmux--keys '(("\e[1;5P" . [C-f1]) ("\e[1;5Q" . [C-f2])
                             ("\e[1;5R" . [C-f3]) ("\e[1;5S" . [C-f4]))
  "What tmux sends for Control with F1 to F4.
Emacs does not decode these under a screen or tmux TERM.")

(defun tuned-tmux--decode-keys ()
  "Teach this terminal `tuned-tmux--keys'."
  (when (tuned-tmux-p)
    (dolist (key tuned-tmux--keys)
      (define-key input-decode-map (car key) (cdr key)))))

;;; Mode

(defvar tuned-tmux--saved-clipboard nil
  "The clipboard functions from before the mode was turned on.")

(defvar-keymap tuned-tmux-terminal-mode-map
  :doc "Evil's window movements, carried on into tmux."
  "<remap> <evil-window-left>"  #'tuned-tmux-left
  "<remap> <evil-window-right>" #'tuned-tmux-right
  "<remap> <evil-window-up>"    #'tuned-tmux-up
  "<remap> <evil-window-down>"  #'tuned-tmux-down
  "<remap> <evil-window-next>"  #'tuned-tmux-next)

;;;###autoload
(define-minor-mode tuned-tmux-terminal-mode
  "Window keys, clipboard and file refresh for Emacs inside tmux."
  :global t
  :group 'tuned-tmux-terminal
  (if tuned-tmux-terminal-mode
      (progn
        (unless tuned-tmux--saved-clipboard
          (setq tuned-tmux--saved-clipboard
                (cons interprogram-cut-function interprogram-paste-function)))
        ;; With no command to run, the terminal's own way (OSC 52) stays.
        (when (tuned-tmux-copy-commands)
          (setq interprogram-cut-function #'tuned-tmux--cut))
        (when (tuned-tmux-paste-command)
          (setq interprogram-paste-function #'tuned-tmux--paste))
        (add-function :after after-focus-change-function
                      #'tuned-tmux--focus-changed)
        (tuned-tmux--decode-keys))
    (when tuned-tmux--saved-clipboard
      (setq interprogram-cut-function (car tuned-tmux--saved-clipboard)
            interprogram-paste-function (cdr tuned-tmux--saved-clipboard)
            tuned-tmux--saved-clipboard nil))
    (remove-function after-focus-change-function #'tuned-tmux--focus-changed)))

(provide 'tuned-tmux-terminal)
;;; tuned-tmux-terminal.el ends here
