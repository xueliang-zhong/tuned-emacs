;;; xueliang-term-config.el --- the terminal editor: emacs -nw -*- lexical-binding: t; -*-

;;; Commentary:

;; `emacs -nw' loads this file instead of the whole distribution (see init.el
;; and `tuned-term-session-p'): a light code editor with Evil, and the tuned
;; Git status and Dired.  No Crafted, no package activation, no Org, no
;; eshell.  TUNED_TERM=0 starts the full profile in a terminal instead.
;;
;; The SPC keys are the full profile's own: `tuned-key-bindings' and
;; xueliang-commands.el, so a key added there is here too.
;;
;; Keep the start fast.  Only what the first screen needs loads before it: the
;; theme and the file.  Evil loads right after that screen is drawn, keys
;; typed meanwhile wait in the input queue.  The rest loads on first use.

;;; Code:

(defvar recentf-max-saved-items)
(defvar recentf-auto-cleanup)
(defvar evil-want-keybinding)
(defvar evil-want-C-u-scroll)
(defvar evil-want-Y-yank-to-eol)
(defvar evil-want-fine-undo)
(defvar evil-undo-system)
(defvar evil-symbol-word-search)
(defvar evil-shift-width)
(defvar evil-intercept-esc)
(defvar ivy-minibuffer-map)
(defvar evil-insert-state-map)
(defvar xterm-extra-capabilities)
(declare-function evil-mode "evil")
(declare-function evil-define-key* "evil-core")
(declare-function evil-ex-define-cmd "evil-ex")
(declare-function tuned-windows-mode "tuned-windows")

;; ============================================================
;; The terminal
;; ============================================================
;; Emacs asks the terminal about itself while starting and waits for the
;; answers: 200 ms or more when the terminal (or tmux) is silent.  Ask
;; nothing, and turn the mouse on here, which skips the last query.
(setq xterm-extra-capabilities '(modifyOtherKeys setSelection)
      frame-background-mode 'dark)
(unless noninteractive
  (xterm-mouse-mode 1))
(menu-bar-mode -1)
(setq inhibit-startup-screen t
      initial-scratch-message nil
      ring-bell-function #'ignore
      inhibit-startup-echo-area-message t
      use-short-answers t)

;; ============================================================
;; Editing
;; ============================================================
(setq-default indent-tabs-mode nil
              tab-width 2)
(setq backup-directory-alist
      `(("." . ,(expand-file-name "backups" user-emacs-directory)))
      backup-by-copying t
      create-lockfiles nil
      vc-follow-symlinks t
      scroll-margin 3
      scroll-conservatively 101)
(electric-pair-mode 1)
;; Long lines are cut at the window's edge, as in the full profile.
;; `SPC t l' wraps them.
(setq-default truncate-lines t)
(column-number-mode 1)

;; Point places and recent files are shared with the full profile.  The first
;; file needs `save-place' at once; `recentf' costs more and waits until idle.
(defun xueliang-term-remember-places ()
  "Turn on `save-place-mode' and `recentf-mode' for the first file."
  (remove-hook 'find-file-hook #'xueliang-term-remember-places)
  (save-place-mode 1)
  (save-place-find-file-hook)
  (run-with-idle-timer 0.5 nil #'xueliang-term-recentf))
(declare-function save-place-find-file-hook "saveplace")

(defun xueliang-term-recentf ()
  "Turn on `recentf-mode', with the files already open."
  (setq recentf-max-saved-items 1000
        recentf-auto-cleanup 'never)
  (let ((inhibit-message t))
    (recentf-mode 1))
  (dolist (buffer (reverse (buffer-list)))
    (when-let* ((file (buffer-file-name buffer)))
      (recentf-add-file file))))
(declare-function recentf-add-file "recentf")
(add-hook 'find-file-hook #'xueliang-term-remember-places)

;; Asking git for a file's state costs about 37 ms: do it once idle.
(defun xueliang-term-vc-when-idle ()
  "Refresh this buffer's VC state after a moment of idle time."
  (let ((buffer (current-buffer)))
    (run-with-idle-timer
     0.3 nil (lambda ()
               (when (buffer-live-p buffer)
                 (with-current-buffer buffer (vc-refresh-state)))))))
(with-eval-after-load 'vc-hooks
  (remove-hook 'find-file-hook #'vc-refresh-state)
  (add-hook 'find-file-hook #'xueliang-term-vc-when-idle))

;; ============================================================
;; Packages: only their directories, no activation
;; ============================================================
(defun xueliang-term-add-packages (directory names)
  "Add the newest version of each of NAMES in DIRECTORY to `load-path'."
  (when (file-directory-p directory)
    (let ((installed (directory-files directory nil "-[0-9][0-9.]*\\'")))
      (dolist (name names)
        (let ((regexp (concat "\\`" (regexp-quote name) "-[0-9]"))
              found)
          (dolist (entry installed)
            (when (string-match-p regexp entry)
              (setq found entry)))
          (when found
            (add-to-list 'load-path (expand-file-name found directory))))))))

;; Needed before the first screen.
(xueliang-term-add-packages package-user-dir '("doom-themes" "markdown-mode"))

(defconst xueliang-term-key-packages
  '("evil" "goto-chg" "evil-surround" "evil-escape" "evil-nerd-commenter"
    "ivy" "swiper" "counsel" "orderless" "avy" "winum" "golden-ratio"
    "yasnippet" "yasnippet-snippets" "spacemacs-theme"
    "evil-collection" "magit" "magit-section" "dash" "transient" "with-editor" "llama"
    "cond-let" "compat" "cape")
  "The packages the keys call, activated after the first screen.")

(defun xueliang-term-activate-packages ()
  "Add `xueliang-term-key-packages' to `load-path' and read their autoloads."
  (xueliang-term-add-packages package-user-dir xueliang-term-key-packages)
  (dolist (directory load-path)
    (when (string-prefix-p package-user-dir directory)
      (let ((name (replace-regexp-in-string
                   "-[0-9][0-9.]*\\'" "" (file-name-nondirectory directory))))
        (when (member name xueliang-term-key-packages)
          (load (expand-file-name (concat name "-autoloads") directory)
                t t))))))

;; Eshell (F5, SPC ') gets the full profile's defaults when it loads.
(with-eval-after-load 'eshell
  (tuned-load-module 'tuned-eshell))

;; Generated from the `;;;###autoload' cookies: the Git status, blame and
;; Dired load on first use.
(tuned-load-file (expand-file-name "tuned-autoloads" tuned-lisp-dir)
                 "tuned-autoloads")
(with-eval-after-load 'tuned-git-status
  (tuned-protect "tuned-windows-mode" (lambda () (tuned-windows-mode 1))))

;; tuned-git-commands has no autoload cookies: the full profile loads it.
(autoload 'tuned-gblame "tuned-git-commands" nil t)

(autoload 'markdown-mode "markdown-mode" nil t)
(add-to-list 'auto-mode-alist '("\\.\\(?:md\\|markdown\\)\\'" . markdown-mode))
;; Installed tree-sitter grammars.  Loading `tuned-languages' brings in
;; treesit and Customize (45 ms): only when there are grammars to map, and
;; only when the first file needs its mode.
(defun xueliang-term-languages (&rest _)
  "Map the installed tree-sitter grammars, once."
  (advice-remove 'set-auto-mode #'xueliang-term-languages)
  (with-demoted-errors "tuned-languages: %S"
    (require 'tuned-languages)
    (tuned-languages-enable)))
(declare-function tuned-languages-enable "tuned-languages")
(when (file-directory-p (locate-user-emacs-file "tree-sitter"))
  (advice-add 'set-auto-mode :before #'xueliang-term-languages))

;; A theme from the installed doom-themes, else a built-in one.
(add-to-list 'custom-theme-load-path
             (or (seq-find (lambda (dir) (string-match-p "doom-themes" dir))
                           load-path)
                 data-directory))
;; `load-theme' returns nil even when it works, so test for the error.
(condition-case nil
    (progn
      (load-theme 'doom-moonlight t)
      ;; The theme boxes Customize's buttons with `:style none', which Emacs
      ;; 31 rejects when the faces are declared: `winner-mode' failed on it.
      (dolist (face '(custom-button custom-button-mouse custom-button-pressed
                      custom-button-unraised custom-button-pressed-unraised))
        (custom-theme-set-faces 'doom-moonlight
                                `(,face ((t :inverse-video t))))))
  (error (load-theme 'wombat t)))

;; ============================================================
;; Minibuffer: ivy, loaded once idle or by the first command that needs it
;; ============================================================
(defun xueliang-term-ivy ()
  "Load `tuned-ivy' if its packages are installed."
  (unless (featurep 'tuned-ivy)
    (with-demoted-errors "tuned-ivy: %S"
      (require 'tuned-ivy))))

(defmacro xueliang-term-defcommand (name command fallback)
  "Define NAME to run the ivy COMMAND, or FALLBACK when ivy is missing."
  `(defun ,name ()
     ,(format "Run `%s', loading ivy first." command)
     (interactive)
     (xueliang-term-ivy)
     (call-interactively (if (fboundp ',command) #',command #',fallback))))

(xueliang-term-defcommand xueliang-term-switch-buffer
                          ivy-switch-buffer switch-to-buffer)
(xueliang-term-defcommand xueliang-term-find-file counsel-find-file find-file)
(xueliang-term-defcommand xueliang-term-recent counsel-recentf recentf-open)
(xueliang-term-defcommand xueliang-term-project-file
                          project-find-file project-find-file)
(xueliang-term-defcommand xueliang-term-M-x
                          counsel-M-x execute-extended-command)
(xueliang-term-defcommand xueliang-term-swiper swiper isearch-forward)

(defun xueliang-term-search-project ()
  "Search the project, with ripgrep through counsel when both exist."
  (interactive)
  (xueliang-term-ivy)
  (if (and (fboundp 'counsel-rg) (executable-find "rg"))
      (counsel-rg nil (when-let* ((project (project-current)))
                        (project-root project)))
    (call-interactively #'project-find-regexp)))
(declare-function counsel-rg "counsel")
(declare-function project-root "project")

(unless noninteractive
  (run-with-idle-timer 0.5 nil #'xueliang-term-ivy))

;; ============================================================
;; The mode line: the full profile's, loaded once idle
;; ============================================================
;; It brings `tuned-spinner' along, about 30 ms in all: not on the way to the
;; first screen, nor before the keys typed meanwhile.
(defvar tuned-modeline-icons)
(declare-function tuned-modeline-mode "tuned-modeline")

(defun xueliang-term-modeline ()
  "Turn on `tuned-modeline-mode'."
  ;; A terminal cannot say what its font has; this one has a Nerd Font.
  (setq tuned-modeline-icons t)
  (when (tuned-load-module 'tuned-modeline)
    (tuned-protect "tuned-modeline-mode" (lambda () (tuned-modeline-mode 1)))))

;; ============================================================
;; Evil and the keys
;; ============================================================
(setq evil-want-keybinding nil
      ;; Every buffer starts in normal state, so C-w works everywhere.
      evil-emacs-state-modes nil
      evil-insert-state-modes nil
      evil-motion-state-modes nil
      evil-want-C-u-scroll t
      evil-want-Y-yank-to-eol t
      evil-want-fine-undo t
      evil-undo-system 'undo-redo
      evil-symbol-word-search t
      evil-shift-width 2
      ;; A terminal sends ESC as the Meta prefix.  Read a lone ESC as the
      ;; Escape key everywhere, the minibuffer included, as Vim does.
      evil-intercept-esc 'always)

(keymap-set minibuffer-local-map "<escape>" #'abort-recursive-edit)
(with-eval-after-load 'ivy
  (keymap-set ivy-minibuffer-map "<escape>" #'minibuffer-keyboard-quit))

;; The same keys run these, which load ivy with its settings first.
(keymap-global-set "<remap> <ivy-switch-buffer>" #'xueliang-term-switch-buffer)
(keymap-global-set "<remap> <find-file>" #'xueliang-term-find-file)
(keymap-global-set "<remap> <counsel-recentf>" #'xueliang-term-recent)
(keymap-global-set "<remap> <project-find-file>" #'xueliang-term-project-file)
(keymap-global-set "<remap> <execute-extended-command>" #'xueliang-term-M-x)
(keymap-global-set "<remap> <swiper>" #'xueliang-term-swiper)

(defun xueliang-term-tab ()
  "Indent by two spaces: TAB with no completion menu."
  (interactive)
  (insert "  "))

(defun xueliang-term-completion ()
  "The completion menu and keys of the full profile.
The menu opens by itself two characters into a word; C-n, C-p and TAB move
in it.  C-x C-f completes a file name and C-x C-l a whole line."
  (require 'tuned-completion)
  (setq tuned-completion-tab-fallback #'xueliang-term-tab)
  (setopt tuned-completion-style 'prefix
          tuned-completion-auto-prefix 2)
  (tuned-completion-mode 1)
  (keymap-set evil-insert-state-map "TAB" #'tuned-completion-tab)
  ;; `cape' is one of the author's packages; without it, Emacs's own.
  (autoload 'comint-dynamic-complete-filename "comint" nil t)
  (keymap-set evil-insert-state-map "C-x C-f"
              (if (fboundp 'cape-file) #'cape-file
                #'comint-dynamic-complete-filename))
  (keymap-set evil-insert-state-map "C-x C-l" #'xueliang-complete-line)
  (keymap-set evil-normal-state-map "C-x C-l" #'xueliang-complete-line))
(defvar tuned-completion-tab-fallback)
(defvar tuned-completion-style)
(defvar tuned-completion-auto-prefix)
(defvar evil-normal-state-map)
(defvar evil-collection-key-blacklist)
(declare-function tuned-completion-mode "tuned-completion")

(defun xueliang-term-keys ()
  "Load Evil and every SPC key of the full profile."
  (xueliang-term-activate-packages)
  (if (not (tuned-load-module 'evil))
      (message "Evil is not installed; run `bin/tuned install'")
    (evil-mode 1)
    (tuned-load-module 'tuned-key-bindings)
    (tuned-load-file (expand-file-name "configs/xueliang-commands" tuned-root)
                     "xueliang-commands.el")
    (tuned-protect "leader keys" #'xueliang-leader-setup)
    ;; F3 to F12 and C-F4, as in the full profile.  F5 and F12 reach Emacs
    ;; through tmux only when tmux.conf passes them on.
    (tuned-protect "function keys" #'xueliang-function-keys-setup)
    (keymap-set evil-insert-state-map "C-v" #'yank)
    (tuned-protect "completion" #'xueliang-term-completion)
    ;; C-w on into tmux panes, the system clipboard, changed files.
    (when (tuned-load-module 'tuned-tmux-terminal)
      (tuned-protect "tuned-tmux-terminal-mode"
                     (lambda () (tuned-tmux-terminal-mode 1))))
    ;; SPC and , stay the leader keys where `evil-collection' has its own.
    (setq evil-collection-key-blacklist '("SPC" ","))
    ;; Magit's keys under Evil, as in the full profile, when Magit loads.
    (with-eval-after-load 'magit
      (when (require 'evil-collection nil t)
        (evil-collection-init 'magit)))
    ;; Built-in Dired (`emacs -nw DIRECTORY'): the full profile's keys, h, l
    ;; and RET among them.  `evil-collection' first, so ours win.
    (with-eval-after-load 'dired
      (when (require 'evil-collection nil t)
        (evil-collection-init 'dired)))
    (tuned-protect "dired keys" #'xueliang-dired-setup)
    ;; Commands without an autoload of their own: SPC ; and SPC w u/U.
    (autoload 'evilnc-comment-operator "evil-nerd-commenter-operator" nil t)
    (tuned-protect "winner-mode" (lambda () (winner-mode 1)))
    ;; There is no Org here.
    (keymap-unset tuned-leader-map "n s" t)
    ;; The home screen is SPC b h; a terminal starts in *scratch* or the file.
    (setq initial-buffer-choice nil)
    ;; SPC . and SPC o: the panels, as in the full profile.
    (tuned-protect "tuned-windows-mode" (lambda () (tuned-windows-mode 1)))
    (tuned-protect "tuned-panel-mode" (lambda () (tuned-panel-mode 1)))
    (evil-define-key* '(normal visual motion) 'global
      (kbd "C-u") #'evil-scroll-up)
    (evil-define-key* 'normal 'global
      "-" #'tuned-dired-jump)
    (keymap-set evil-insert-state-map "C-g" #'evil-normal-state)
    (evil-ex-define-cmd "Gstatus" #'xueliang-git-status-window)
    (evil-ex-define-cmd "Gblame" #'tuned-gblame)
    (dolist (cmd '("vs" "vsplit")) (evil-ex-define-cmd cmd #'xueliang-split-right))
    (dolist (cmd '("sp" "split")) (evil-ex-define-cmd cmd #'xueliang-split-below))
    ;; After the key bindings: winum, on there, edits the mode line it finds.
    (if noninteractive
        (xueliang-term-modeline)
      (run-with-idle-timer 0.1 nil #'xueliang-term-modeline))
    ;; Personal files add their own SPC keys (SPC y).
    (run-with-idle-timer 0.5 nil #'xueliang-term-load-personal)))
(declare-function xueliang-leader-setup "xueliang-commands")
(declare-function xueliang-function-keys-setup "xueliang-commands")
(declare-function xueliang-dired-setup "xueliang-commands")
(declare-function tuned-panel-mode "tuned-panel")
(declare-function evil-collection-init "evil-collection")
(declare-function tuned-tmux-terminal-mode "tuned-tmux-terminal")
(defvar xueliang-personal-el-pattern)

(defun xueliang-term-load-personal ()
  "Load the files of `xueliang-personal-el-pattern'."
  (dolist (file (sort (file-expand-wildcards xueliang-personal-el-pattern)
                      #'string<))
    (tuned-load-file file (file-name-nondirectory file))))

(defun xueliang-term-after-first-screen ()
  "Draw the file, then load the keys before any typed one is read."
  (fset 'display-startup-echo-area-message #'ignore)
  (redisplay t)
  (xueliang-term-keys))

;; Batch Emacs has no first screen.
(if noninteractive
    (xueliang-term-keys)
  (add-hook 'window-setup-hook #'xueliang-term-after-first-screen))

(provide 'xueliang-term-config)
;;; xueliang-term-config.el ends here
