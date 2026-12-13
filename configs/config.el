;;; config.el --- your own Emacs settings -*- lexical-binding: t; no-byte-compile: t; -*-

;;; Commentary:

;; This is your file.  The distribution loads it last, after its own modules,
;; so anything here wins over the defaults.  It starts with a few settings
;; most people expect, then turns on what makes this distribution its own:
;; change or delete any of them.  Settings that are a matter of taste are at
;; the end, commented out.
;;
;; Try these first (each tool key opens it, and pressed again hides it):
;;   F5  shell            F8  Git status: s stage, u unstage, TAB fold, ? help
;;   F6  files (Dired)    F9  the home screen
;;   F7  tags (tagbar)    SPC .  hide or show every panel
;;   SPC ?  find any key  ?  the keys of the tool you are in
;;   C-<tab> or gt        the next tab of a panel
;;
;; The user folder is looked up in this order:
;;   1. the profile stub's `tuned-user-dir';
;;   2. $TUNED_EMACS_USER_DIR;
;;   3. $XDG_CONFIG_HOME/tuned-emacs/ (usually ~/.config/tuned-emacs/);
;;   4. ~/.tuned-emacs.d/.
;;
;; It holds three optional files:
;;   local.el     machine-specific paths, loaded first;
;;   packages.el  extra packages, loaded before selection;
;;   config.el    this file, loaded last.
;;
;; Where to start:
;; - `SPC ?' finds any key, `SPC b h' opens the home screen.
;; - `SPC f e d' opens this file, or a copy of it when no user folder exists.
;; - Put machine-specific paths in local.el, not here.
;; - Put extra packages in packages.el as `tuned-user-packages'.
;; - Language modes use installed tree-sitter grammars only.  Build missing
;;   grammars with `M-x tuned-languages-install-grammars'; it runs in the
;;   background and never prompts while you open a file.
;;
;; Rules that keep this file safe to edit:
;; - Use only plain Emacs APIs and the modules in tuned-emacs/lisp/.
;;   Crafted functions and variables exist only when Crafted has loaded,
;;   which is before this file, but they can change between releases.
;; - Keep the no-byte-compile cookie on the first line.  This file is loaded
;;   from source, so a stale .elc can never be used.
;; - Keep the file small; move anything that grows into its own file in the
;;   user folder and require it from here.

;;; Code:

;; ============================================================
;; Look
;; ============================================================
;; A built-in theme, so no package is needed.  A theme you saved with
;; Customize wins; `SPC T s' chooses another.
(unless custom-enabled-themes
  (load-theme 'modus-vivendi-tinted t))

;; Line numbers where code is edited.
(add-hook 'prog-mode-hook #'display-line-numbers-mode)
(add-hook 'conf-mode-hook #'display-line-numbers-mode)

;; ============================================================
;; Editing
;; ============================================================
(electric-pair-mode 1)                  ; close brackets and quotes
(setq use-short-answers t               ; y or n, not yes or no
      ring-bell-function #'ignore)

;; Backup files (name~) go in one folder, not beside your files.
(setq backup-directory-alist
      `(("." . ,(expand-file-name "backups" user-emacs-directory)))
      backup-by-copying t)

;; Escape leaves any prompt, as it leaves insert state.
(keymap-set minibuffer-local-map "<escape>" #'abort-recursive-edit)

;; A file changed on disk, by Git or another program, is read again.
(global-auto-revert-mode 1)

;; ============================================================
;; Panels: tools around your code, as in an IDE
;; ============================================================
;; Files and tags on the left, the shell and the quickfix list (C-c C-o in a
;; search, then ]q and [q) at the bottom, Git status and the rest on the right.
;; Each panel has a tab per tool; + opens a page of all of them.
(setq switch-to-buffer-obey-display-actions t   ; buffers keep to their panels
      switch-to-buffer-in-dedicated-window 'pop)
(when (fboundp 'tuned-panel-mode)
  (setq tuned-tagbar-side 'left
        tuned-panel-layout
        '((left dired tagbar)
          (bottom quickfix eshell async-compile)
          (right git-status scratch jobs doctor byte-compile native-compile)))
  (tuned-panel-mode 1))

;; One key per tool.  It opens the tool with the cursor in it; while the tool
;; is showing, the same key hides it.
(defun my-toggle-tool (mode open)
  "Hide the window showing a MODE buffer, else call OPEN and go there."
  (let ((showing (lambda ()
                   (seq-find (lambda (window)
                               (with-current-buffer (window-buffer window)
                                 (derived-mode-p mode)))
                             (window-list nil 'nomini)))))
    (if-let* ((window (funcall showing)))
        (if-let* ((side (window-parameter window 'window-side)))
            (tuned-panel-toggle-side side)
          (quit-window nil window))
      (call-interactively open)
      (when-let* ((window (funcall showing)))
        (select-window window)))))

(defun my-toggle-shell ()
  "Show or hide the shell of this folder."
  (interactive)
  (my-toggle-tool 'eshell-mode #'tuned-eshell))

(defun my-toggle-files ()
  "Show or hide Dired."
  (interactive)
  (my-toggle-tool 'tuned-dired-mode #'tuned-panel-dired))

(defun my-toggle-tags ()
  "Show or hide the tags of this file."
  (interactive)
  (my-toggle-tool 'tuned-tagbar-mode #'tuned-tagbar-toggle))

(defun my-toggle-git-status ()
  "Show or hide the Git status of this repository."
  (interactive)
  (my-toggle-tool 'tuned-git-status-mode #'tuned-git-status))

(keymap-global-set "<f5>" #'my-toggle-shell)
(keymap-global-set "<f6>" #'my-toggle-files)
(keymap-global-set "<f7>" #'my-toggle-tags)
(keymap-global-set "<f8>" #'my-toggle-git-status)
(keymap-global-set "<f9>" #'tuned-home)

;; The home screen lists these under "Side Panels:".
(setq tuned-home-panel-help
      '("F5    show or hide the shell"
    "F6    show or hide the files"
    "F7    show or hide the tags"
    "F8    show or hide Git status"
    "F9    this home screen"))

;; ============================================================
;; Help while typing
;; ============================================================
;; A small completion menu, two characters into a word; C-n, C-p and TAB move.
(when (fboundp 'tuned-completion-mode)
  (setopt tuned-completion-style 'prefix
          tuned-completion-auto-prefix 2)
  (tuned-completion-mode 1))
(which-key-mode 1)                      ; wait after SPC to see what follows
(repeat-mode 1)                         ; repeat a command with its last key
(winner-mode 1)                         ; SPC w u undoes a window change

;; ============================================================
;; In a terminal (emacs -nw)
;; ============================================================
;; Kills reach the system clipboard, the mouse works, and inside tmux Evil's
;; C-w keys go on into the neighbouring panes.  tmux has to pass C-w to
;; Emacs: see the top of lisp/tuned-tmux-terminal.el.
(unless (or (display-graphic-p) (daemonp) noninteractive)
  (xterm-mouse-mode 1)
  (setq tuned-tmux-save-on-switch nil)  ; t saves your files on leaving a pane
  (require 'tuned-tmux-terminal)
  (tuned-tmux-terminal-mode 1))

;; ============================================================
;; A matter of taste: uncomment what you like
;; ============================================================

;; Cut long lines at the window's edge instead of wrapping (`SPC t l').
;; (setq-default truncate-lines t)

;; Relative line numbers, as in Vim's `set relativenumber'.
;; (setq display-line-numbers-type 'relative)

;; A tab is shown four columns wide.
;; (setq-default tab-width 4)

;; Keep a few lines visible above and below the cursor.
;; (setq scroll-margin 3)

;; Save files by themselves after a few idle seconds.
;; (auto-save-visited-mode 1)

;; No .#name lock files.  They warn when two Emacs edit the same file.
;; (setq create-lockfiles nil)

;; A font, when you have it installed.
;; (set-face-attribute 'default nil :family "JetBrains Mono" :height 140)

;; Your own key under SPC.
;; (keymap-set tuned-leader-map "o t" (cons "terminal" #'term))

;;; config.el ends here
