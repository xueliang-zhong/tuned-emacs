;;; tuned-term-tests.el --- tests for the terminal editor -*- lexical-binding: t; -*-

;; The switch is a pure function.  The config itself loads in a child batch
;; Emacs, so its global settings do not reach this one.

;;; Code:

(require 'ert)
(require 'seq)
(require 'tuned-core)

(defconst tuned-term-test--root
  (file-name-as-directory
   (expand-file-name ".." (file-name-directory
                           (or load-file-name buffer-file-name))))
  "The tuned-emacs checkout, captured while this file is loaded.")

(ert-deftest tuned-term-session-only-for-a-terminal ()
  "Only `emacs -nw' with the author's configuration gets the terminal editor."
  (let ((tuned-load-author-config t))
    (should (tuned-term-session-p nil nil nil nil))
    (should (tuned-term-session-p nil nil nil "1"))
    (should-not (tuned-term-session-p 'ns nil nil nil))
    (should-not (tuned-term-session-p nil t nil nil))
    (should-not (tuned-term-session-p nil nil t nil))
    (should-not (tuned-term-session-p nil nil nil "0"))))

(ert-deftest tuned-term-session-not-for-other-users ()
  "A profile with its own user folder keeps the full profile in a terminal."
  (let ((tuned-load-author-config nil)
        (process-environment (cons "TUNED_AUTHOR_CONFIG" process-environment)))
    (should-not (tuned-term-session-p nil nil nil nil))))

(defun tuned-term-test--package-dir ()
  "Return a package directory that has Evil, or nil."
  (let ((name (format "elpa-%d.%d" emacs-major-version emacs-minor-version)))
    (seq-find
     (lambda (dir)
       (and (file-directory-p dir)
            (directory-files dir nil "\\`evil-[0-9]")))
     (list (expand-file-name name user-emacs-directory)
           (expand-file-name (concat "~/.emacs-profiles/tuned-emacs/" name))))))

(ert-deftest tuned-term-config-loads-editor-and-git ()
  "The config loads cleanly, with Evil, the keys and the lazy commands."
  (let ((packages (tuned-term-test--package-dir)))
    (skip-unless packages)
    (let* ((home (make-temp-file "tuned-term-test-" t))
           (form
            `(progn
               (setq tuned-root ,tuned-term-test--root
                     user-emacs-directory ,(file-name-as-directory home)
                     package-user-dir ,packages)
               (require 'tuned-core)
               (defvar theme-fix-first 'never)
               (advice-add 'load-theme :before
                           (lambda (&rest _)
                             (when (eq theme-fix-first 'never)
                               (setq theme-fix-first
                                     (featurep 'tuned-themes)))))
               ;; Batch loads the rest at once: look just before it does,
               ;; where the first typed key would be read.
               (defvar customize-at-keys 'unseen)
               (advice-add 'xueliang-term-load-rest :before
                           (lambda ()
                             (setq customize-at-keys (featurep 'cus-edit))))
               (setq tuned-term-session t
                     load-prefer-newer t
                     ;; A start runs .elc.  Loading source would expand the
                     ;; window half's `setopt' and load Customize for that.
                     macroexp--pending-eager-loads '(skip))
               (load (expand-file-name "configs/xueliang-config" tuned-root)
                     nil t)
               (prin1
                (list :failures tuned-load-failures
                      :customize-at-keys customize-at-keys
                      :themes custom-enabled-themes
                      :y (evil-get-command-property 'evil-yank-line :motion)
                      :winner (bound-and-true-p winner-mode)
                      :evil (bound-and-true-p evil-mode)
                      :keys (length (tuned-leader--collect tuned-leader-map "SPC"))
                      :status (eq (keymap-lookup tuned-leader-map "g g")
                                  'xueliang-git-status-window)
                      :keys-f
                      (seq-remove
                       (lambda (key) (commandp (keymap-lookup global-map key)))
                       '("<f3>" "<f4>" "<f5>" "<f6>" "<f7>" "<f8>" "<f9>" "<f10>"
                         "<f11>" "<f12>" "C-<f4>"))
                      :truncate (default-value 'truncate-lines)
                      :modeline (bound-and-true-p tuned-modeline-mode)
                      ;; Without its fix a doom theme fails on a real terminal,
                      ;; which batch Emacs does not show: the fix comes first.
                      :theme-fix theme-fix-first
                      :completion
                      (list (bound-and-true-p tuned-completion-mode)
                            (bound-and-true-p tuned-completion-style)
                            (keymap-lookup evil-insert-state-map "TAB")
                            (commandp (keymap-lookup evil-insert-state-map
                                                     "C-x C-f"))
                            (commandp (keymap-lookup evil-insert-state-map
                                                     "C-x C-l")))
                      :dired
                      (progn
                        (require 'dired)
                        (mapcar (lambda (key)
                                  (keymap-lookup (evil-get-auxiliary-keymap
                                                  dired-mode-map 'normal)
                                                 key))
                                '("h" "l" "RET" "SPC")))
                      :unbound
                      (seq-remove
                       (lambda (row) (commandp (nth 2 row)))
                       (tuned-leader--collect tuned-leader-map "SPC"))
                      :commands (seq-remove
                                 #'commandp
                                 '(tuned-git-status tuned-gblame
                                   tuned-dired-jump xueliang-term-find-file
                                   ;; The shell's own words, as in a window.
                                   eshell/e eshell/vi eshell/vim eshell/fzf))
                      :heavy (seq-filter #'featurep '(org magit)))))))
      (unwind-protect
          (with-temp-buffer
            (should (zerop (call-process
                            (expand-file-name invocation-name
                                              invocation-directory)
                            nil (list t nil) nil "-Q" "--batch"
                            "-L" (expand-file-name "lisp" tuned-term-test--root)
                            "--eval" (prin1-to-string form))))
            (goto-char (point-min))
            (let ((result (read (current-buffer))))
              ;; The theme comes from doom-themes, which a CI profile does
              ;; not install: then the start reports it and falls back.
              (if (directory-files packages nil "\\`doom-themes-[0-9]")
                  (progn (should-not (plist-get result :failures))
                         ;; The author's choice differs by platform.
                         (should (string-prefix-p
                                  "doom-"
                                  (symbol-name
                                   (car (plist-get result :themes))))))
                (should (equal (mapcar (lambda (f) (plist-get f :label))
                                       (plist-get result :failures))
                               '("theme")))
                (should (equal (plist-get result :themes) '(wombat))))
              (should (plist-get result :evil))
              (should-not (plist-get result :customize-at-keys))
              (should (eq (plist-get result :y)
                          'evil-end-of-line-or-visual-line))
              (should (plist-get result :winner))
              (should (plist-get result :status))
              (should-not (plist-get result :commands))
              (should (> (plist-get result :keys) 100))
              (should (equal (plist-get result :completion)
                             '(t prefix tuned-completion-tab t t)))
              (should (equal (plist-get result :dired)
                             ;; SPC stays the leader key.
                             '(dired-up-directory xueliang-dired-open
                                                  xueliang-dired-open nil)))
              (should-not (plist-get result :unbound))
              (should-not (plist-get result :keys-f))
              (should (plist-get result :truncate))
              (should (plist-get result :modeline))
              (should (eq (plist-get result :theme-fix) t))
              (should-not (plist-get result :heavy))))
        (delete-directory home t)))))

;; `restart-emacs' keeps the command line, so the file being edited comes back
;; only if the config reads the place `SPC q r' saved.
(ert-deftest tuned-term-restart-comes-back-to-the-file ()
  "After the first screen the saved file and point are shown, once."
  (let ((packages (tuned-term-test--package-dir)))
    (skip-unless packages)
    (let* ((home (make-temp-file "tuned-term-test-" t))
           (file (expand-file-name "work.txt" home))
           (form
            `(progn
               (setq tuned-root ,tuned-term-test--root
                     user-emacs-directory ,(file-name-as-directory home)
                     package-user-dir ,packages)
               (require 'tuned-core)
               (setq tuned-term-session t
                     load-prefer-newer t)
               (load (expand-file-name "configs/xueliang-config" tuned-root)
                     nil t)
               (find-file ,file)
               (goto-char 9)
               (tuned-sk--save-restart-place)
               (kill-buffer)
               (switch-to-buffer "*scratch*")
               ;; The keys are loaded already; run only what follows them.
               (fset 'xueliang-term-keys #'ignore)
               (xueliang-term-after-first-screen)
               (prin1 (list (buffer-file-name (window-buffer))
                            (window-point)
                            (file-exists-p tuned-sk-restart-file)
                            (tuned-sk-restore-restart)
                            (and tuned-ready-time t))))))
      (unwind-protect
          (with-temp-buffer
            (with-temp-file file (insert "one\ntwo\nthree\n"))
            (should (zerop (call-process
                            (expand-file-name invocation-name
                                              invocation-directory)
                            nil (list t nil) nil "-Q" "--batch"
                            "-L" (expand-file-name "lisp" tuned-term-test--root)
                            "--eval" (prin1-to-string form))))
            (goto-char (point-min))
            (let ((result (read (current-buffer))))
              (should (file-equal-p file (nth 0 result)))
              (should (equal (cdr result) '(9 nil nil t)))))
        (delete-directory home t)))))

;; A compile without Evil must not leave a call to one of its macros.
(ert-deftest tuned-term-commands-compiled-without-evil-bind-dired-keys ()
  (let* ((dir (make-temp-file "tuned-commands-test-" t))
         (source (expand-file-name "xueliang-commands.el" dir))
         (emacs (expand-file-name invocation-name invocation-directory))
         (form `(progn
                  (defun evil-define-key* (&rest _))
                  (load ,(concat source "c") nil t t)
                  (xueliang-dired-setup)
                  (require 'dired))))
    (unwind-protect
        (progn
          (copy-file (expand-file-name "configs/xueliang-commands.el"
                                       tuned-term-test--root)
                     source)
          (should (zerop (call-process emacs nil nil nil "-Q" "--batch"
                                       "-f" "batch-byte-compile" source)))
          (should (zerop (call-process
                          emacs nil nil nil "-Q" "--batch"
                          "-L" (expand-file-name "lisp" tuned-term-test--root)
                          "--eval" (prin1-to-string form)))))
      (delete-directory dir t))))

(provide 'tuned-term-tests)
;;; tuned-term-tests.el ends here
