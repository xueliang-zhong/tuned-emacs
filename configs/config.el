;;; config.el --- your own Emacs settings -*- lexical-binding: t; no-byte-compile: t; -*-

;;; Commentary:

;; This is your file.  The distribution loads it last, after its own modules,
;; so anything here wins over the defaults.  It starts with a few settings
;; most people expect: change or delete any of them.  Settings that are a
;; matter of taste are at the end, commented out.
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
