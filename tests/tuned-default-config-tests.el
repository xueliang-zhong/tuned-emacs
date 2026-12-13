;;; tuned-default-config-tests.el --- tests for a new user's start -*- lexical-binding: t; -*-

;; configs/config.el is what a new user starts from.  It loads in a child
;; batch Emacs, so its global settings do not reach this one.

;;; Code:

(require 'ert)

(defconst tuned-default-config-test--root
  (file-name-as-directory
   (expand-file-name ".." (file-name-directory
                           (or load-file-name buffer-file-name))))
  "The tuned-emacs checkout, captured while this file is loaded.")

(defun tuned-default-config-test--load (before)
  "Evaluate BEFORE, load config.el in a child Emacs and return its settings."
  (let* ((root tuned-default-config-test--root)
         (home (make-temp-file "tuned-default-config-test-" t))
         (form
          `(progn
             (setq user-emacs-directory ,(file-name-as-directory home))
             ,before
             (load ,(expand-file-name "configs/config.el" root) nil t)
             (prin1
              (list :themes custom-enabled-themes
                    :pairs (bound-and-true-p electric-pair-mode)
                    :short use-short-answers
                    :backups (cdar backup-directory-alist)
                    :numbers (and (memq 'display-line-numbers-mode
                                        prog-mode-hook)
                                  t)
                    :truncate (default-value 'truncate-lines)
                    :tmux (featurep 'tuned-tmux-terminal))))))
    (unwind-protect
        (with-temp-buffer
          (should (zerop (call-process
                          (expand-file-name invocation-name
                                            invocation-directory)
                          nil (list t nil) nil "-Q" "--batch"
                          "-L" (expand-file-name "lisp" root)
                          "--eval" (prin1-to-string form))))
          (goto-char (point-min))
          (cons (file-name-as-directory home) (read (current-buffer))))
      (delete-directory home t))))

(ert-deftest tuned-default-config-sets-the-expected-defaults ()
  "A new user gets a theme, pairs, line numbers and tidy backups."
  (let* ((result (tuned-default-config-test--load nil))
         (home (car result))
         (settings (cdr result)))
    (should (equal (plist-get settings :themes) '(modus-vivendi-tinted)))
    (should (plist-get settings :pairs))
    (should (plist-get settings :short))
    (should (equal (plist-get settings :backups)
                   (expand-file-name "backups" home)))
    (should (plist-get settings :numbers))
    ;; Matters of taste stay at Emacs's own defaults.
    (should-not (plist-get settings :truncate))
    (should-not (plist-get settings :tmux))))

;; What shows the distribution off: the panels, one key per tool.
(ert-deftest tuned-default-config-function-keys-toggle-the-tools ()
  (let* ((root tuned-default-config-test--root)
         (form
          `(progn
             (require 'tuned-windows)
             (require 'tuned-panel)
             (require 'tuned-tagbar)
             (require 'tuned-home)
             (tuned-windows-mode 1)
             (load ,(expand-file-name "configs/config.el" root) nil t)
             (switch-to-buffer "new-user.el")
             (emacs-lisp-mode)
             (insert "(defun hello () 1)\n")
             (let (seen)
               (dotimes (_ 3)
                 (call-interactively (keymap-lookup global-map "<f7>"))
                 (push (buffer-name) seen))
               (prin1 (nreverse seen))
               (prin1 (seq-remove
                       (lambda (key)
                         (commandp (keymap-lookup global-map key)))
                       '("<f5>" "<f6>" "<f7>" "<f8>" "<f9>")))
               (princ " ")
               (with-current-buffer (tuned-home)
                 (prin1 (and (string-match-p "\\[F8\\] show or hide Git status"
                                             (buffer-string))
                             t)))))))
    (with-temp-buffer
      (should (zerop (call-process
                      (expand-file-name invocation-name invocation-directory)
                      nil (list t nil) nil "-Q" "--batch"
                      ;; A compiled file older than its source is not it.
                      "--eval" "(setq load-prefer-newer t)"
                      "-L" (expand-file-name "lisp" root)
                      "--eval" (prin1-to-string form))))
      (goto-char (point-min))
      ;; Opened with the cursor in it, hidden again, opened again.
      (should (equal (read (current-buffer))
                     '("*Tagbar*" "new-user.el" "*Tagbar*")))
      ;; Every tool key is bound, and the home screen names them.
      (should-not (read (current-buffer)))
      (should (read (current-buffer))))))

(ert-deftest tuned-default-config-keeps-a-saved-theme ()
  "A theme already on, from custom.el, is not replaced."
  (let ((settings (cdr (tuned-default-config-test--load
                        '(load-theme 'wombat t)))))
    (should (equal (plist-get settings :themes) '(wombat)))))

(ert-deftest tuned-default-config-shared-keys-name-no-personal-command ()
  "Everyone loads lisp/, so none of it may call the author's own commands."
  (let (found)
    (dolist (file (directory-files
                   (expand-file-name "lisp" tuned-default-config-test--root)
                   t "\\`tuned-.*\\.el\\'"))
      (with-temp-buffer
        (insert-file-contents file)
        (when (re-search-forward "#'xueliang-[a-z-]+" nil t)
          (push (list (file-name-nondirectory file) (match-string 0)) found))))
    (should-not found)))

;; The author's config does not ask git about an ordinary file when it opens.
(ert-deftest tuned-author-config-refreshes-vc-only-for-links ()
  (let ((file (expand-file-name
               "../configs/xueliang-config.el"
               (file-name-directory (symbol-file
                                     'tuned-author-config-refreshes-vc-only-for-links
                                     'ert--test))))
        (scheduled 0)
        (dir (make-temp-file "tuned-vc-" t)))
    (unwind-protect
        (progn
          (with-temp-buffer
            (insert-file-contents file)
            (search-forward "(defvar xueliang-vc-idle-delay")
            (goto-char (match-beginning 0))
            (eval (read (current-buffer)) t)
            (eval (read (current-buffer)) t))
          (cl-letf (((symbol-function 'run-with-idle-timer)
                     (lambda (&rest _) (setq scheduled (1+ scheduled)))))
            (with-temp-buffer
              (setq buffer-file-name (expand-file-name "plain" dir))
              (write-region "" nil buffer-file-name nil 'silent)
              (xueliang-vc-refresh-when-idle)
              (should (= 0 scheduled))
              (let ((link (expand-file-name "link" dir)))
                ;; Windows may refuse to make links: then only the plain
                ;; file is checked.
                (when (ignore-errors (make-symbolic-link buffer-file-name link)
                                     t)
                  (setq buffer-file-name link)
                  (xueliang-vc-refresh-when-idle)
                  (should (= 1 scheduled))))
              (setq buffer-file-name nil))))
      (delete-directory dir t))))

;; A character without a font of its own makes macOS search all of them.
(ert-deftest tuned-author-config-maps-the-slow-characters-to-fonts ()
  (require 'tuned-modeline)
  (require 'tuned-tagbar)
  (let ((file (expand-file-name
               "../configs/xueliang-config.el"
               (file-name-directory
                (symbol-file 'tuned-author-config-maps-the-slow-characters-to-fonts
                             'ert--test))))
        ranges)
    (with-temp-buffer
      (let ((coding-system-for-read 'utf-8))
        (insert-file-contents file))
      (search-forward "(defvar xueliang-mac-symbol-fonts")
      (goto-char (match-beginning 0))
      (setq ranges (mapcar #'car (eval (nth 2 (read (current-buffer))) t))))
    (cl-flet ((mapped (char)
                (seq-some (lambda (range)
                            (<= (car range) char (cdr range)))
                          ranges)))
      ;; The window numbers, and every Nerd Font icon of the tagbar.
      (mapc (lambda (char) (should (mapped char)))
            (string-to-list tuned-modeline-window-digits))
      (dolist (entry tuned-tagbar-icons)
        (mapc (lambda (char) (should (mapped char)))
              (string-to-list (nth 1 entry)))
        ;; The default symbols: those past the Greek letters, which the main
        ;; font lacks more often.
        (mapc (lambda (char) (when (> char #x2000) (should (mapped char))))
              (string-to-list (nth 2 entry)))))))

(provide 'tuned-default-config-tests)
;;; tuned-default-config-tests.el ends here
