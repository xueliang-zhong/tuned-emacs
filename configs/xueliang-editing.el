;;; xueliang-editing.el --- how my editor behaves, in a window or a terminal -*- lexical-binding: t; -*-

;;; Commentary:

;; Loaded by xueliang-config.el in a window and in a terminal, so typing
;; does the same thing in both: the Evil settings and keys, the minibuffer
;; keys, history, and what happens on save.  `xueliang-editing-setup' needs
;; Evil loaded.  What only one of them can do stays in that file.

;;; Code:

(require 'seq)

(defvar ivy-minibuffer-map)
(defvar tuned-panel-buffer-mode-map)
(defvar evil-shift-width)
(declare-function savehist-mode "savehist")
(declare-function evil-ex-define-cmd "evil-ex")
(declare-function pulse-momentary-highlight-region "pulse")
(declare-function org-tempo-complete-tag "org-tempo")

;; Flash yanked text briefly, like Vim's highlight-on-yank
(defface xueliang-yank-flash '((t (:background "#e0af68" :foreground "#1a1b26")))
  "Face for flashing yanked text." :group 'faces)

;; On some macOS keyboard layouts # is Option-3.  Emacs treats Option as Meta, so the
;; key arrives as M-3 (`digit-argument') and # cannot be typed.  Insert it
;; wherever text is entered; normal state keeps M-3 as a numeric prefix.
(defun xueliang-insert-hash ()
  "Insert `#', the Option-3 character on a UK Mac keyboard."
  (interactive)
  (let ((last-command-event ?#))
    (self-insert-command 1)))

(defun xueliang-isearch-insert-hash ()
  "Add `#' to the current isearch string."
  (interactive)
  (isearch-printing-char ?#))

;; Saving a file in a new folder creates the folder, like `mkdir -p'
(defun xueliang-create-missing-directories-h ()
  "Create missing parent directories before saving current file."
  (when (and buffer-file-name (not (file-remote-p buffer-file-name)))
    (make-directory (file-name-directory buffer-file-name) t)))

(defun xueliang-flash-yanked-text (beg end &rest _)
  (when (called-interactively-p 'any)
    (pulse-momentary-highlight-region beg end 'xueliang-yank-flash)))

;; Vim's `x' on an empty line does nothing.  Evil's operator motion instead
;; signals `end-of-line', and `evil-motion-range' logs it as a message for
;; every keypress, which fills *Messages* with "End of line".  The error
;; happens while `evil-delete-char' reads its interactive range, before its
;; body, so an advice on the function cannot stop it.  Bind normal-state `x'
;; to a command that returns before calling the operator.
(defun xueliang-evil-delete-char ()
  "Delete the character at point, doing nothing at end of line.
Visual state keeps Evil's own command, which deletes the selection."
  (interactive)
  (unless (eolp)
    (call-interactively #'evil-delete-char)))

;; Vim's `u' and `C-r' at the end of the undo history do nothing; Emacs's
;; `undo-only' and `undo-redo' signal a user-error, and the command loop
;; logs it as "No further undo information" for every keypress.  Swallow
;; only those history-end errors; a real error is signalled as before.
(defun xueliang-evil-undo--around (command &rest args)
  "Call COMMAND; an exhausted undo or redo history is a silent no-op.
The informational \"Undo\"/\"Redo\" messages are suppressed too."
  (condition-case err
      (let ((inhibit-message t)
            (message-log-max nil))
        (apply command args))
    (user-error
     (if (string-match-p
          "\\`\\(No .*\\(undo\\|redo\\)\\|Nothing to \\(undo\\|redo\\)\\)"
          (error-message-string err))
         nil
       (signal (car err) (cdr err))))))

;; TAB inserts two spaces, the common Vim indentation.  In Org it also expands
;; structure templates: `<s' + TAB is a src block, which `org-cycle' does in
;; normal state but this command would hide.
(defun xueliang-org-tempo-expand ()
  "Expand the Org structure template at point; non-nil when it did."
  (when (and (derived-mode-p 'org-mode)
             (fboundp 'org-tempo-complete-tag))
    (org-tempo-complete-tag)))

(defun xueliang-tab-indent ()
  (interactive)
  (unless (xueliang-org-tempo-expand)
    (insert "  ")))

;; Golden ratio: the candidate list takes 38.2% of the frame height, like
;; the F6 sidebar.  Computed for every minibuffer, so a resized frame gets
;; a resized list, exactly like the old `ivy-height-alist' function.
(defun xueliang-ivy-golden-height ()
  "Size the ivy list to the golden ratio of the frame height.
Not in a posframe: its size is fixed in `tuned-ivy', so `ivy-height' stays."
  (unless (bound-and-true-p ivy-posframe-mode)
    (setq ivy-height (max 5 (round (* 0.382 (frame-height)))))))

;; `ivy-switch-buffer' starts on the buffer you are in, not on the one before
;; it: RET keeps you here, and moving down browses the other buffers.  ivy
;; preselects `other-buffer' for it, so the preselection is replaced: the
;; buffer current when the list opens is the one you are in.
(defun xueliang-ivy-preselect-current-buffer (args)
  "Make the `ivy-switch-buffer' list in ARGS preselect the current buffer.
ARGS are the arguments of `ivy-read'; other callers' are left as they are."
  (let ((keys (cddr args)))
    (if (eq (plist-get keys :caller) 'ivy-switch-buffer)
        (append (list (car args) (cadr args))
                (plist-put (copy-sequence keys) :preselect (buffer-name)))
      args)))

(defun xueliang-editing-setup ()
  "Make Evil, the minibuffer and saving behave my way.
Safe to call again, after something else has bound the same keys."
  ;; make sure M-x works on MacOS
  (when (eq system-type 'darwin)
    (keymap-global-set "s-x" #'execute-extended-command)
    ;; Cmd-. shows and hides the panel (Command is super), as in the Claude
    ;; Code app; SPC . does the same everywhere.  Inside the panel Cmd-w
    ;; closes the tab and Cmd-t opens a new one.
    (keymap-global-set "s-." #'tuned-panel-toggle)
    (with-eval-after-load 'tuned-panel
      (keymap-set tuned-panel-buffer-mode-map "s-w" #'tuned-panel-close-tab)
      (keymap-set tuned-panel-buffer-mode-map "s-t" #'tuned-panel-new-tab)))
  ;; The stock C-h a reads a pattern first, then builds a buffer;
  ;; `describe-symbol' offers the candidates while typing.
  (keymap-set help-map "a" #'describe-symbol)
  (when (eq system-type 'darwin)
    (with-eval-after-load 'evil
      (dolist (map (list evil-insert-state-map
                         evil-replace-state-map
                         evil-emacs-state-map
                         ;; Ex and evil-search command lines do not inherit
                         ;; from `minibuffer-local-map'.
                         evil-command-line-map
                         evil-eval-map))
        (keymap-set map "M-3" #'xueliang-insert-hash)))
    (keymap-set minibuffer-local-map "M-3" #'xueliang-insert-hash)
    (keymap-set isearch-mode-map "M-3" #'xueliang-isearch-insert-hash))
  ;; Kill ring survives restarts, like savehist keeps search history.  Text
  ;; properties are stripped before saving: propertized strings bloat the
  ;; history file and can fail to load.  Duplicate kills are not stored twice.
  ;; Explicit on purpose: savehist must not depend on crafted's defaults.
  (require 'savehist)
  (add-to-list 'savehist-additional-variables 'kill-ring)
  (add-hook 'savehist-save-hook
            (lambda ()
              (setq kill-ring
                    (mapcar #'substring-no-properties
                            (seq-filter #'stringp kill-ring)))))
  (setq kill-do-not-save-duplicates t)
  (savehist-mode 1)
  (setq auto-revert-verbose nil
        global-auto-revert-non-file-buffers t) ; keep dired etc. fresh too
  ;; Long lines stay on one line, like Vim's `set nowrap': no wrapping
  ;; by default in any buffer, not only dired, org and prog modes.
  (setq-default truncate-lines t)

  (add-hook 'before-save-hook #'xueliang-create-missing-directories-h)
  ;; better evil behaviour: every buffer starts in normal state
  (setq evil-emacs-state-modes nil
        evil-insert-state-modes nil
        evil-motion-state-modes nil
        evil-shift-width 2
        evil-want-fine-undo t)          ; undo in small steps, not whole inserts
  ;; Y yanks to end of line.  A terminal sets this before Evil loads, and
  ;; does without Customize; in a window Evil is loaded, and only the setter
  ;; moves the key.
  (unless (bound-and-true-p tuned-term-session)
    (customize-set-variable 'evil-want-Y-yank-to-eol t))
  ;; * and # take the whole symbol: foo-bar is one word, not foo
  (setq-default evil-symbol-word-search t)

  ;; It has no autoload of its own.
  (autoload 'comint-dynamic-complete-filename "comint" nil t)
  (define-keymap :keymap evil-insert-state-map
    "C-v"     #'yank                    ; modern style 'paste' in insert mode
    "C-g"     #'evil-normal-state
    "TAB"     #'tuned-completion-tab   ; cycle the menu, else two spaces
    ;; Vim style completions: file names, and whole lines.  `cape' is one of
    ;; my packages; without it, Emacs's own file name completion.
    "C-x C-f" (if (fboundp 'cape-file) #'cape-file
                #'comint-dynamic-complete-filename)
    "C-x C-l" #'xueliang-complete-line)
  (define-keymap :keymap evil-normal-state-map
    "C-x C-l" #'xueliang-complete-line
    ;; Vim-style: C-u scrolls up half a page (C-d already scrolls down).
    ;; Direct rebind: `evil-want-C-u-scroll' must be set before evil loads,
    ;; which is too late here. Motion state keeps C-u as universal-argument.
    "C-u"     #'evil-scroll-up)
  (keymap-set evil-visual-state-map "C-u" #'evil-scroll-up)

  ;; Make vs and sp behave like vim
  (dolist (cmd '("vs" "vsplit")) (evil-ex-define-cmd cmd #'xueliang-split-right))
  (dolist (cmd '("sp" "split")) (evil-ex-define-cmd cmd #'xueliang-split-below))

  (advice-add 'evil-yank :after #'xueliang-flash-yanked-text)
  (keymap-set evil-normal-state-map "x" #'xueliang-evil-delete-char)
  (dolist (command '(evil-undo evil-redo))
    (advice-add command :around #'xueliang-evil-undo--around))
  (with-eval-after-load 'ivy
    (add-hook 'minibuffer-setup-hook #'xueliang-ivy-golden-height)
    ;; minibuffer may grow past the default 25%
    (setq max-mini-window-height 0.5)
    (advice-add 'ivy-read :filter-args #'xueliang-ivy-preselect-current-buffer)
    ;; Minibuffer keys as the old vertico map had them: C-k deletes to the end of
    ;; the line, C-q and M-w turn the candidates into an *ivy-occur* buffer so the
    ;; result is visible rather than only in the kill ring, and C-. offers the
    ;; actions of the candidate (ivy's dispatch menu).  C-. is only bound here: in
    ;; normal state Evil keeps it for `evil-repeat-pop'.
    (keymap-set ivy-minibuffer-map "C-k"  #'evil-delete-line)
    (keymap-set ivy-minibuffer-map "C-q"  #'ivy-occur)
    (keymap-set ivy-minibuffer-map "M-w"  #'ivy-occur)
    (keymap-set ivy-minibuffer-map "C-."  #'ivy-dispatching-done)))

(provide 'xueliang-editing)
;;; xueliang-editing.el ends here
