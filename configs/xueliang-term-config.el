;;; xueliang-term-config.el --- the terminal editor: emacs -nw -*- lexical-binding: t; -*-

;;; Commentary:

;; `emacs -nw' loads this file instead of the whole distribution (see init.el
;; and `tuned-term-session-p'): a light code editor with Evil, and the tuned
;; Git status and Dired.  No Crafted, no package activation, no Org, no
;; eshell.  TUNED_TERM=0 starts the full profile in a terminal instead.
;;
;; Typing behaves as in the full profile: the keys are its own
;; (`tuned-key-bindings', xueliang-commands.el, xueliang-editing.el), so one
;; added there is here too, and tests/tuned-config-parity-tests.el fails when
;; the two differ anywhere not listed there with its reason.
;;
;; Keep the start fast.  Only what the first screen needs loads before it: the
;; theme, the file and the mode line.  Evil loads right after that screen is drawn, keys
;; typed meanwhile wait in the input queue.  The rest loads on first use.

;;; Code:

(defvar recentf-max-saved-items)
(defvar recentf-auto-cleanup)
(defvar evil-want-keybinding)
(defvar evil-want-integration)
(defvar evil-respect-visual-line-mode)
(defvar evil-want-C-i-jump)
(defvar evil-undo-system)
(defvar evil-intercept-esc)
(defvar ivy-minibuffer-map)
(defvar evil-insert-state-map)
(defvar xterm-extra-capabilities)
(declare-function evil-mode "evil")
(declare-function evil-global-set-key "evil-core")
(declare-function evil-select-search-module "evil-search")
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
      inhibit-startup-echo-area-message t)

;; ============================================================
;; Editing
;; ============================================================
(setq-default indent-tabs-mode nil
              tab-width 2)
(setq backup-directory-alist
      `(("." . ,(expand-file-name "backups" user-emacs-directory)))
      backup-by-copying t
      scroll-conservatively 101
      initial-major-mode 'text-mode)
(delete-selection-mode 1)
(column-number-mode 1)
;; Crafted's defaults that change what keys and commands do.  The panels
;; need the first two: `switch-to-buffer' then follows their display rules.
(setq switch-to-buffer-obey-display-actions t
      switch-to-buffer-in-dedicated-window 'pop
      tab-always-indent 'complete
      completion-cycle-threshold 3
      dired-dwim-target t)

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

;; Magit's autoloads turn on `magit-auto-revert-mode', which loads all of
;; Magit (200 ms) before the first key is read.  `global-auto-revert-mode',
;; on once idle, does its work.
(defvar magit-auto-revert-mode nil)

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
(defconst xueliang-term-ivy-remaps
  '((ivy-switch-buffer . xueliang-term-switch-buffer)
    (find-file . xueliang-term-find-file)
    (counsel-recentf . xueliang-term-recent)
    (project-find-file . xueliang-term-project-file)
    (execute-extended-command . xueliang-term-M-x)
    (swiper . xueliang-term-swiper))
  "Commands whose keys load ivy first, while it is not loaded.")

(defun xueliang-term-ivy ()
  "Load `tuned-ivy' if its packages are installed."
  (unless (featurep 'tuned-ivy)
    (with-demoted-errors "tuned-ivy: %S"
      (require 'tuned-ivy)
      (pcase-dolist (`(,command . ,_) xueliang-term-ivy-remaps)
        (keymap-global-unset (format "<remap> <%s>" command) t)))))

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


;; ============================================================
;; The mode line: the full profile's, on the first screen
;; ============================================================
;; It is drawn before Evil loads, so it never changes its looks on the way:
;; it shows the state Evil will start in, and Evil is not to put its own tag
;; into it.
(defvar tuned-modeline-icons)
(defvar tuned-modeline-pending-state)
(defvar evil-mode-line-format)
(setq evil-mode-line-format nil)
(declare-function tuned-modeline-mode "tuned-modeline")

(defun xueliang-term-modeline ()
  "Turn on `tuned-modeline-mode'."
  ;; A terminal cannot say what its font has; this one has a Nerd Font.
  (setq tuned-modeline-icons t
        tuned-modeline-pending-state 'normal)
  (when (tuned-load-module 'tuned-modeline)
    (tuned-protect "tuned-modeline-mode" (lambda () (tuned-modeline-mode 1)))))

;; ============================================================
;; Evil and the keys
;; ============================================================
;; The same start as Crafted gives the full profile.
(setq evil-want-keybinding nil
      evil-want-integration t
      evil-want-C-i-jump nil            ; TAB indents, as in the full profile
      evil-respect-visual-line-mode t
      evil-undo-system 'undo-redo
      ;; A terminal sends ESC as the Meta prefix.  Read a lone ESC as the
      ;; Escape key everywhere, the minibuffer included, as Vim does.
      evil-intercept-esc 'always)

(keymap-set minibuffer-local-map "<escape>" #'abort-recursive-edit)
(with-eval-after-load 'ivy
  (keymap-set ivy-minibuffer-map "<escape>" #'minibuffer-keyboard-quit))

;; Until ivy is loaded these keys run wrappers that load it first; after
;; that they name ivy's own commands, as in the full profile.
(pcase-dolist (`(,command . ,wrapper) xueliang-term-ivy-remaps)
  (keymap-global-set (format "<remap> <%s>" command) wrapper))

(defun xueliang-term-completion ()
  "The completion menu and keys of the full profile.
The menu opens by itself two characters into a word; C-n, C-p and TAB move
in it; its insert-state keys are in `xueliang-editing-setup'."
  (require 'tuned-completion)
  (setq tuned-completion-tab-fallback #'xueliang-tab-indent)
  (setopt tuned-completion-style 'prefix
          tuned-completion-auto-prefix 2)
  (tuned-completion-mode 1))
(defvar tuned-completion-tab-fallback)
(defvar tuned-completion-style)
(defvar tuned-completion-auto-prefix)
(declare-function tuned-completion-mode "tuned-completion")

(defun xueliang-term-keys ()
  "Load Evil and every SPC key of the full profile."
  (xueliang-term-activate-packages)
  (if (not (tuned-load-module 'evil))
      (message "Evil is not installed; run `bin/tuned install'")
    (evil-mode 1)
    (setq tuned-modeline-pending-state nil)
    ;; Crafted's comment keys.  Not `evilnc-default-hotkeys', which loads the
    ;; package now (30 ms) and whose `,' keys the key bindings take over.
    (keymap-global-set "M-;" #'evilnc-comment-or-uncomment-lines)
    (keymap-global-set "C-c l" #'evilnc-quick-comment-or-uncomment-to-the-line)
    (keymap-global-set "C-c c" #'evilnc-copy-and-comment-lines)
    (keymap-global-set "C-c p" #'evilnc-comment-or-uncomment-paragraphs)
    (tuned-load-module 'tuned-key-bindings)
    (tuned-load-file (expand-file-name "configs/xueliang-commands" tuned-root)
                     "xueliang-commands.el")
    (tuned-load-file (expand-file-name "configs/xueliang-editing" tuned-root)
                     "xueliang-editing.el")
    (tuned-protect "leader keys" #'xueliang-leader-setup)
    ;; F3 to F12 and C-F4, as in the full profile.  F5 and F12 reach Emacs
    ;; through tmux only when tmux.conf passes them on.
    (tuned-protect "function keys" #'xueliang-function-keys-setup)
    (evil-select-search-module 'evil-search-module 'evil-search)
    ;; Crafted's: j and k move by screen lines.
    (evil-global-set-key 'motion "j" #'evil-next-visual-line)
    (evil-global-set-key 'motion "k" #'evil-previous-visual-line)
    (keymap-global-set "C-M-u" #'universal-argument)
    (keymap-global-set "M-#" #'dictionary-lookup-definition)
    (keymap-global-set "<f2>" #'xueliang-term-chinese-input)
    ;; Crafted's window keys.
    (keymap-global-set "C-c w" (define-keymap
                                 "u" #'winner-undo "r" #'winner-redo
                                 "n" #'windmove-down "p" #'windmove-up
                                 "b" #'windmove-left "f" #'windmove-right))
    (keymap-global-set "<remap> <list-buffers>" #'ibuffer-list-buffers)
    ;; Commands without an autoload of their own: SPC ; and SPC w u/U.
    (autoload 'evilnc-comment-operator "evil-nerd-commenter-operator" nil t)
    ;; SPC n s: the full profile has Org loaded by now, a terminal on demand.
    (autoload 'org-narrow-to-subtree "org" nil t)
    (tuned-protect "winner-mode" (lambda () (winner-mode 1)))
    ;; The home screen is SPC b h; a terminal starts in *scratch* or the file.
    (setq initial-buffer-choice nil)
    ;; SPC . and SPC o: the panels, as in the full profile.
    (tuned-protect "tuned-windows-mode" (lambda () (tuned-windows-mode 1)))
    (tuned-protect "tuned-panel-mode" (lambda () (tuned-panel-mode 1)))
    ;; `evil-collection' registers Dired's keys before mine are, so mine win.
    (setq evil-collection-key-blacklist '("SPC" ","))
    (when (require 'evil-collection nil t)
      (tuned-protect "evil-collection dired"
                     (lambda () (evil-collection-init 'dired))))
    (xueliang-term-my-keys)
    (tuned-protect "completion" #'xueliang-term-completion)
    ;; C-w on into tmux panes, the system clipboard, changed files.
    (when (tuned-load-module 'tuned-tmux-terminal)
      (tuned-protect "tuned-tmux-terminal-mode"
                     (lambda () (tuned-tmux-terminal-mode 1))))
    (if noninteractive
        (xueliang-term-load-rest)
      (run-with-idle-timer 0.1 nil #'xueliang-term-load-rest))))

(defun xueliang-term-chinese-input ()
  "Say how Chinese is typed here: F2's pyim is not loaded in a terminal."
  (interactive)
  (message "In a terminal, use the system's input method"))

(defun xueliang-term-my-keys ()
  "The full profile's own keys and editing behaviour."
  (tuned-protect "dired keys" #'xueliang-dired-setup)
  (tuned-protect "editing" #'xueliang-editing-setup))
(declare-function xueliang-editing-setup "xueliang-editing")

(defun xueliang-term-comment-objects ()
  "Load the commenter and add its text object, as in `dac' and `dic'."
  (when (tuned-load-module 'evil-nerd-commenter)
    (keymap-set evil-inner-text-objects-map evilnc-comment-text-object
                #'evilnc-inner-commenter)
    (keymap-set evil-outer-text-objects-map evilnc-comment-text-object
                #'evilnc-outer-commenter)))
(defvar evilnc-comment-text-object)
(defvar evil-inner-text-objects-map)
(defvar evil-outer-text-objects-map)

(defun xueliang-term-load-rest ()
  "Load what the full profile has that the first keys do not need."
  (tuned-load-module 'tuned-git-commands)    ; :Gstatus, :Gwrite, :Gcommit
  (tuned-protect "comment text object" #'xueliang-term-comment-objects)
  ;; Evil's keys in the other modes.  SPC and , stay the leader keys.
  (when (require 'evil-collection nil t)
    (tuned-protect "evil-collection" #'evil-collection-init)
    ;; Mine again, over the collection's.
    (xueliang-term-my-keys))
  ;; After the collection, whose [q and ]q these replace.
  (tuned-load-module 'tuned-quickfix)        ; :copen, [q, ]q
  (tuned-protect "global-auto-revert-mode"
                 (lambda () (global-auto-revert-mode 1)))
  (tuned-protect "which-key-mode" (lambda () (which-key-mode 1)))
  (tuned-protect "repeat-mode" (lambda () (repeat-mode 1)))
  (xueliang-term-ivy)
  ;; Personal files add their own SPC keys (SPC y).
  (xueliang-term-load-personal))
(declare-function xueliang-leader-setup "xueliang-commands")
(defvar evil-collection-key-blacklist)
(declare-function xueliang-tab-indent "xueliang-editing")
(declare-function xueliang-function-keys-setup "xueliang-commands")
(declare-function xueliang-dired-setup "xueliang-commands")
(declare-function tuned-sk-restore-restart "tuned-key-bindings")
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
  ;; Now that the terminal has its colours.
  (xueliang-term-modeline)
  (redisplay t)
  (xueliang-term-keys)
  ;; SPC q r comes back to its file.  The keys load too late for the hooks
  ;; that do this in the full profile.
  (when (fboundp 'tuned-sk-restore-restart)
    (tuned-protect "restart place" #'tuned-sk-restore-restart)))

;; Batch Emacs has no first screen.
(if noninteractive
    (progn (xueliang-term-modeline)
           (xueliang-term-keys))
  (add-hook 'window-setup-hook #'xueliang-term-after-first-screen))

(provide 'xueliang-term-config)
;;; xueliang-term-config.el ends here
