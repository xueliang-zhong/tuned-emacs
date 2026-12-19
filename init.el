;;; init.el --- tuned-emacs manifest -*- lexical-binding: t; -*-

;; Target Emacs 31; 30 is the floor (built-in which-key, `restart-emacs').
(when (< emacs-major-version 30)
  (error "This profile needs Emacs 30+, this is %s" emacs-version))

(require 'tuned-core)
(require 'cl-lib)

;; Off for now, in a window and in a terminal alike.
(tuned-disable-native-compilation)

;; `emacs -nw' is the light terminal editor, the last section of
;; configs/xueliang-config.el, and nothing below loads: no Crafted, no package activation, no modules.  TUNED_TERM=0 asks
;; for the full profile.
(if (tuned-term-session-p initial-window-system (daemonp) noninteractive
                          (getenv "TUNED_TERM"))
    (progn
      (setq tuned-term-session t)
      (tuned-load-file (expand-file-name "configs/xueliang-config" tuned-root)
                       "xueliang-config.el"))

  ;; Every load below goes through `tuned-load-module', `tuned-load-file' or
  ;; `tuned-protect': a broken module or user file is recorded and startup
  ;; continues.  The end of this file repeats the failures and points at
  ;; M-x tuned-doctor.  Only `tuned-core' itself is unguarded: without it no
  ;; later step has paths or version information to work with.

  ;; A user folder, when one exists, is on load-path and its machine-local file
  ;; loads before anything else.  No user folder is not an error.
  (let ((user (tuned-user-folder)))
    (when user
      ;; Append: distribution modules still win if a helper has the same name.
      (add-to-list 'load-path (cdr user) t)
      (let ((local (tuned-user-file "local.el")))
	(when (and local (file-exists-p local))
          (tuned-load-file local "local.el")))))

  ;; Customize writes into its own file, never into this one.
  (setq custom-file (expand-file-name "custom.el" user-emacs-directory))
  (when (file-exists-p custom-file)
    (tuned-load-file custom-file "custom.el"))

  ;; User packages load before selection.  Crafted's base and package sets,
  ;; then our own packages, are all selected before tuned-bootstrap installs.
  (let ((packages (tuned-user-file "packages.el")))
    (when (and packages (file-exists-p packages))
      (tuned-load-file packages "packages.el")))

  (tuned-load-module 'tuned-crafted)
  (when (fboundp 'tuned-crafted-select-packages)
    (tuned-protect "Crafted package selection"
                   #'tuned-crafted-select-packages))

  (defconst tuned-packages
    '(evil-escape evil-surround winum avy yasnippet yasnippet-snippets
		  magit evil-org golden-ratio))
  (dolist (pkg (append tuned-packages tuned-user-packages))
    (add-to-list 'package-selected-packages pkg))

  (tuned-protect "package activation" #'package-activate-all)

  ;; early-init already put lisp/ on load-path, without a trailing slash.  Add
  ;; it here only when init.el is loaded on its own (tests, another profile),
  ;; and do not reorder an existing entry: init.el must not move lisp/ ahead of
  ;; a fixture or another deliberately prepended directory.
  (unless (seq-some (lambda (dir)
                      (equal (file-name-as-directory dir)
                             (file-name-as-directory tuned-lisp-dir)))
                    load-path)
    (add-to-list 'load-path tuned-lisp-dir))

  ;; The install path: refresh, fetch, check and install missing packages.
  ;; `tuned-install-missing-packages' still signals when packages stay missing
  ;; (offline, a broken ELPA keyring); the wrapper records that and lets the
  ;; rest of the profile start with whatever is installed.
  ;; A worker child (TUNED_WORKER=1, see tuned-worker.el) never installs: two
  ;; Emacs installing at once would corrupt the package directory.
  (unless (equal (getenv "TUNED_WORKER") "1")
    (tuned-load-module 'tuned-bootstrap)
    (when (fboundp 'tuned-bootstrap)
      (tuned-protect "package bootstrap" #'tuned-bootstrap)))

  ;; Generated from the `;;;###autoload' cookies by `bin/tuned sync'.
  (tuned-load-file (expand-file-name "tuned-autoloads" tuned-lisp-dir)
                   "tuned-autoloads")

  ;; Crafted's modules load after the packages they need.
  (when (fboundp 'tuned-crafted-load-modules)
    (tuned-protect "Crafted modules" #'tuned-crafted-load-modules))

  ;; Always load the newer of each .el and its .elc.  A patched source then takes
  ;; effect at the next start, with no rebuild step.  Without this, Emacs loads
  ;; a stale .elc in preference to a newer .el.  Native compilation is not used,
  ;; so there is no trampoline cost to avoid, and the check is one file-time
  ;; comparison per load.  Crafted's modules also set this, and
  ;; `customize-set-variable' keeps it set when a theme is enabled, so the same
  ;; call is used here.
  (customize-set-variable 'load-prefer-newer t)

  ;; ============================================================
  ;; The distribution's modules
  ;; ============================================================
  ;; The minibuffer first: the key bindings below name its commands.
  (tuned-load-module 'tuned-ivy)          ; ivy lists, counsel commands, swiper search
  (tuned-load-module 'tuned-quickfix)     ; one quickfix list and window, as in Vim
  (tuned-load-module 'tuned-key-bindings)
  ;; After the key bindings: winum, on there, edits the mode line it finds.
  (tuned-load-module 'tuned-modeline)   ; a light mode line in the lualine style
  (when (featurep 'tuned-modeline)
    (tuned-protect "tuned-modeline-mode" (lambda () (tuned-modeline-mode 1))))
  (tuned-load-module 'tuned-languages)  ; tree-sitter modes, no language server
  (tuned-load-module 'tuned-lean)       ; Lean 4 highlighting only, no Lean process
  ;; Formulas in Markdown read as mathematics; loaded with the first such file.
  (add-hook 'markdown-mode-hook #'tuned-markdown-math-mode)
  ;; In Org, only the markdown source blocks.
  (add-hook 'org-mode-hook #'tuned-markdown-math-mode)
  (tuned-load-module 'tuned-windows) ; source and special buffers keep their windows
  (when (featurep 'tuned-windows)
    (tuned-protect "tuned-windows-mode" (lambda () (tuned-windows-mode 1))))
  (tuned-load-module 'tuned-panel)   ; tools in a right-hand panel with tabs (off by default)
  (tuned-load-module 'tuned-completion) ; the C-n/C-p word completion menu
  (tuned-load-module 'tuned-home)       ; recentf must record files from the start
  (tuned-load-module 'tuned-git-status)
  (tuned-load-module 'tuned-git-commands)
  (tuned-load-module 'tuned-context)    ; the enclosing definitions on top
  (when (featurep 'tuned-context)
    (tuned-protect "tuned-context-mode" (lambda () (tuned-context-mode 1))))
  (tuned-load-module 'tuned-git-gutter) ; change signs; runs nothing until idle
  (when (featurep 'tuned-git-gutter)
    (tuned-protect "tuned-git-gutter-mode" (lambda () (tuned-git-gutter-mode 1))))
  (with-eval-after-load 'org
    (tuned-load-module 'tuned-org-babel-async))
  (with-eval-after-load 'eshell
    (tuned-load-module 'tuned-eshell))  ; eshell defaults, and the shell tab of the panel
  (tuned-load-module 'tuned-ivy-spinner)
  (tuned-load-module 'tuned-lookup)     ; K, without WoMan's synchronous formatting
  (tuned-load-module 'tuned-elisp-doc)  ; K and a note under the cursor in Emacs Lisp
  ;; Idle preloader: warms the themes while Emacs is idle.  Its feature list
  ;; is empty by default; a feature listed there loads while idle, not on use.
  (tuned-load-module 'tuned-idle-preload)
  (when (featurep 'tuned-idle-preload)
    (tuned-protect "idle preload" #'tuned-idle-preload-start))
  ;; A child Emacs writes slow listing data for this one while it is idle.
  (tuned-load-module 'tuned-worker)
  (when (featurep 'tuned-worker)
    (tuned-protect "worker cache" #'tuned-worker-schedule))

  ;; ============================================================
  ;; The user's configuration
  ;; ============================================================
  ;; No user folder, or one without config.el, is not an error: the
  ;; distribution defaults still work.  A broken config.el is recorded like a
  ;; broken module, so the profile still starts and doctor names the error.
  (let ((config (tuned-user-file "config.el")))
    (when (and config (file-exists-p config))
      (tuned-load-file config "config.el")))

  ;; Language modes start last, so the user's `config.el' can set
  ;; `tuned-languages-enabled-modes' and `tuned-languages-auto-install' with
  ;; plain `setq' before the tree-sitter mappings are built.
  (when (fboundp 'tuned-languages-enable-on-first-file)
    (tuned-protect "tuned-languages-enable" #'tuned-languages-enable-on-first-file))

  ;; ============================================================
  ;; Keep the package list complete
  ;; ============================================================
  (defun tuned-refresh-selected-packages (&rest _)
    "Add every package in `tuned-packages' to `package-selected-packages'."
    (dolist (pkg (append tuned-packages tuned-user-packages))
      (add-to-list 'package-selected-packages pkg))
    (customize-set-variable 'package-selected-packages package-selected-packages))

  (tuned-protect "package selection refresh" #'tuned-refresh-selected-packages)
  (add-hook 'enable-theme-functions #'tuned-refresh-selected-packages)

  ;; One line when something above was broken, with the next step.  The doctor
  ;; shows the same failures with their full errors.
  (tuned-report-load-failures)

  ) ; the full profile
