;;; tuned-eshell.el --- Eshell with saner defaults and a tab in the side panel -*- lexical-binding: t; -*-

;; Author: Xueliang Zhong
;; Version: 0.2.0
;; Package-Requires: ((emacs "30.1"))
;; Keywords: processes, terminals

;;; Commentary:

;; Defaults for eshell, each set only while the user has not set it:
;;
;;   eshell-history-size              10000 (was 128)
;;   eshell-hist-ignoredups           t
;;   eshell-buffer-maximum-lines      10000, with `eshell-truncate-buffer'
;;                                    on the output, so a long output does
;;                                    not slow the buffer down forever
;;   eshell-scroll-to-bottom-on-input this
;;   eshell-modules-list              without `eshell-banner', `eshell-script'
;;                                    and `eshell-extpipe': nothing in them is
;;                                    used at a prompt, and each costs 4 to 5
;;                                    ms of the first call, which loads them
;;
;; C-r in Evil's insert and normal states searches the history with
;; `counsel-esh-history'.  evil-collection already moves point to the prompt on
;; insert, so nothing else is bound.
;;
;; `tuned-eshell' shows the shell as a tab of the side panel.
;;
;; Nothing here runs in the background: the first call loads eshell, and that
;; is the whole cost.

;;; Code:

(require 'seq)
(require 'subr-x)
(require 'evil nil t) ; optional: evil-define-key* below is a function
(eval-when-compile (require 'tuned-tel))

(defvar eshell-output-filter-functions)
(defvar eshell-mode-map)
(defvar eshell-modules-list)
(declare-function eshell-truncate-buffer "esh-mode" ())
(declare-function eshell-previous-matching-input "em-hist" (regexp arg))

(defgroup tuned-eshell nil
  "Eshell with saner defaults."
  :group 'eshell
  :prefix "tuned-eshell-")

(defcustom tuned-eshell-unused-modules '(eshell-banner eshell-script eshell-extpipe)
  "Eshell modules left out of `eshell-modules-list' while it is the standard one.
Each module is a file loaded at the first eshell, so each costs time there."
  :type '(repeat symbol)
  :group 'tuned-eshell)

;;; Searching the history

(tel-type eshell-history-command
  (member counsel-esh-history eshell-previous-matching-input))

(defun tuned-eshell--history-command (has-counsel)
  "Return the history search command to call, counsel when HAS-COUNSEL."
  (declare (ftype (function (boolean) (member counsel-esh-history eshell-previous-matching-input))))
  (if has-counsel 'counsel-esh-history 'eshell-previous-matching-input))

(tel-declare tuned-eshell--history-command
  ((has-counsel bool)) eshell-history-command)

(tel-theorem eshell-history-command-counsel ((has-counsel bool))
  :prop (iff (equal (tuned-eshell--history-command has-counsel)
                    'counsel-esh-history)
             (equal has-counsel t))
  :by ((unfold tuned-eshell--history-command) (split) (all-goals (grind))))

(tel-theorem eshell-history-command-fallback ((has-counsel bool))
  :prop (implies (not has-counsel)
                 :then (equal (tuned-eshell--history-command has-counsel)
                              'eshell-previous-matching-input))
  :by ((intro h) (unfold tuned-eshell--history-command) (simp h)))

(defun tuned-eshell-history-search ()
  "Search the eshell history and insert the choice."
  (interactive)
  (call-interactively
   (tuned-eshell--history-command (fboundp 'counsel-esh-history))))

;;; Defaults

(defun tuned-eshell--set-default-p (unbound same)
  "Return non-nil when the default should be set: UNBOUND or SAME."
  (declare (ftype (function (boolean boolean) boolean)))
  (or unbound same))

(tel-declare tuned-eshell--set-default-p ((unbound bool) (same bool)) bool)

(tel-theorem eshell-set-default-p-iff ((unbound bool) (same bool))
  :prop (iff (equal (tuned-eshell--set-default-p unbound same) t)
             (or unbound same))
  :by ((unfold tuned-eshell--set-default-p) (grind)))

(defun tuned-eshell--default (symbol value standard)
  "Set SYMBOL to VALUE while it is unset or still STANDARD."
  (let ((unbound (not (boundp symbol))))
    (when (tuned-eshell--set-default-p
           unbound
           (and (not unbound)
                (equal (default-value symbol) standard)))
      (set-default symbol value))))

(tuned-eshell--default 'eshell-history-size 10000 128)
(tuned-eshell--default 'eshell-hist-ignoredups t nil)
(tuned-eshell--default 'eshell-buffer-maximum-lines 10000 1024)
(tuned-eshell--default 'eshell-scroll-to-bottom-on-input 'this nil)

(with-eval-after-load 'esh-mode
  (add-hook 'eshell-output-filter-functions #'eshell-truncate-buffer 'append)
  (when (fboundp 'evil-define-key*)
    (evil-define-key* '(insert normal) eshell-mode-map
      (kbd "C-r") #'tuned-eshell-history-search)))

(tel-type eshell-module
  (or eshell-banner eshell-script eshell-extpipe :other))

(defun tuned-eshell--trim-modules-list (modules unused)
  "Return MODULES without the modules in UNUSED."
  (declare (ftype (function (list list) list)))
  (seq-remove (lambda (module) (member module unused)) modules))

(tel-declare tuned-eshell--trim-modules-list
  ((modules (list eshell-module)) (unused (list eshell-module)))
  (list eshell-module))

(tel-theorem eshell-trim-removes-unused
    ((module eshell-module) (modules (list eshell-module))
     (unused (list eshell-module)))
  :prop (implies (and (member module modules) (member module unused))
                 :then (not (member module
                                    (tuned-eshell--trim-modules-list
                                     modules unused))))
  :by ((intro h)
       (unfold tuned-eshell--trim-modules-list)
       (grind)))

(tel-theorem eshell-trim-keeps-used
    ((module eshell-module) (modules (list eshell-module))
     (unused (list eshell-module)))
  :prop (implies (and (member module modules) (not (member module unused)))
                 :then (member module
                               (tuned-eshell--trim-modules-list
                                modules unused)))
  :by ((intro h)
       (unfold tuned-eshell--trim-modules-list)
       (grind)))

(tel-theorem eshell-trim-membership
    ((module eshell-module) (modules (list eshell-module))
     (unused (list eshell-module)))
  :prop (iff (member module (tuned-eshell--trim-modules-list modules unused))
             (and (member module modules) (not (member module unused))))
  :by ((unfold tuned-eshell--trim-modules-list)
       (grind)))

(tel-theorem eshell-trim-idempotent ((modules (list eshell-module))
                                    (unused (list eshell-module)))
  :prop (equal (tuned-eshell--trim-modules-list
                (tuned-eshell--trim-modules-list modules unused) unused)
               (tuned-eshell--trim-modules-list modules unused))
  :by ((induction modules
         (nil (simp tuned-eshell--trim-modules-list))
         ((cons module rest ih)
          (simp tuned-eshell--trim-modules-list)))))

(defun tuned-eshell--trim-modules ()
  "Leave `tuned-eshell-unused-modules' out of the standard `eshell-modules-list'."
  (when (and (boundp 'eshell-modules-list)
             (not (get 'eshell-modules-list 'saved-value))
             (equal eshell-modules-list
                    (eval (car (get 'eshell-modules-list 'standard-value)) t)))
    (setq eshell-modules-list
          (tuned-eshell--trim-modules-list
           eshell-modules-list tuned-eshell-unused-modules))))

;; Runs now when eshell is loaded already, else right after it loads.
(with-eval-after-load 'eshell (tuned-eshell--trim-modules))

;;; The shell as a tool of the side panel

(declare-function tuned-panel-pin "tuned-panel" (buffer role label))
(declare-function tuned-panel-show "tuned-panel" (buffer &optional select))
(declare-function tuned-panel--role "tuned-panel" (buffer))
(declare-function tuned-panel--buffers "tuned-panel" (&optional side))
(defvar tuned-panel-mode)

(tel-type eshell-panel-role (or eshell :other))

(defun tuned-eshell--shell-entry-p (role folder wanted)
  "Return non-nil when ROLE is eshell and FOLDER is WANTED."
  (declare (ftype (function (symbol string string) boolean)))
  (and (eq role 'eshell) (equal folder wanted)))

(tel-declare tuned-eshell--shell-entry-p
  ((role eshell-panel-role) (folder string) (wanted string)) bool)

(tel-theorem eshell-shell-entry-p-iff
    ((role eshell-panel-role) (folder string) (wanted string))
  :prop (iff (equal (tuned-eshell--shell-entry-p role folder wanted) t)
             (and (equal role 'eshell) (equal folder wanted)))
  :by ((unfold tuned-eshell--shell-entry-p) (grind)))

(defun tuned-eshell--find-shell (candidates folder)
  "Return the first eshell candidate in CANDIDATES in FOLDER, or nil.
Each candidate is (ROLE FOLDER . BUFFER)."
  (declare (ftype (function (list string) (or null cons))))
  (when candidates
    (if (tuned-eshell--shell-entry-p
         (car (car candidates)) (cadr (car candidates)) folder)
        (car candidates)
      (tuned-eshell--find-shell (cdr candidates) folder))))

(tel-declare tuned-eshell--find-shell
  ((candidates (list (cons eshell-panel-role (cons string buf))))
   (folder string))
  (or null (cons eshell-panel-role (cons string buf)))
  :types (buf)
  :termination-by (length candidates))

(tel-theorem eshell-find-shell-sound
    ((candidates (list (cons eshell-panel-role (cons string buf))))
     (folder string)
     (found (cons eshell-panel-role (cons string buf))))
  :types (buf)
  :prop (implies (equal (tuned-eshell--find-shell candidates folder) found)
                 :then (and (member found candidates)
                            (equal (car found) 'eshell)
                            (equal (cadr found) folder)))
  :by ((induction candidates
         (nil (intro h)
              (unfold tuned-eshell--find-shell :at h)
              (simp :at h))
         ((cons first rest ih)
          (intro h)
          (unfold tuned-eshell--find-shell :at h)
          (by-cases hit (tuned-eshell--shell-entry-p
                         (car first) (cadr first) folder)
            (t (simp hit :at h)
               (have hfound (equal first found) :by (exact h))
               (subst hfound)
               (have ht (equal (tuned-eshell--shell-entry-p
                                (car first) (cadr first) folder) t)
                 :by (exact hit))
               (have hp (iff (equal (tuned-eshell--shell-entry-p
                                     (car first) (cadr first) folder) t)
                             (and (equal (car first) 'eshell)
                                  (equal (cadr first) folder)))
                 :by (exact (eshell-shell-entry-p-iff
                             (car first) (cadr first) folder)))
               (grind))
            (nil (simp hit :at h)
                 (have hrec (equal (tuned-eshell--find-shell rest folder) found)
                   :by (exact h))
                 (have hs (and (member found rest)
                               (equal (car found) 'eshell)
                               (equal (cadr found) folder))
                   :by (exact (ih hrec)))
                 (grind)))))))

(tel-theorem eshell-find-shell-finds
    ((candidates (list (cons eshell-panel-role (cons string buf))))
     (folder string)
     (candidate (cons eshell-panel-role (cons string buf))))
  :types (buf)
  :prop (implies (and (member candidate candidates)
                      (tuned-eshell--shell-entry-p
                       (car candidate) (cadr candidate) folder))
                 :then (tuned-eshell--find-shell candidates folder))
  :by ((induction candidates
         (nil (intro h) (simp :at h))
         ((cons first rest ih)
          (intro h)
          (unfold tuned-eshell--find-shell)
          (by-cases hit (tuned-eshell--shell-entry-p
                         (car first) (cadr first) folder)
            (t (simp hit))
            (nil (simp hit)
                 (have hrest (and (member candidate rest)
                                  (tuned-eshell--shell-entry-p
                                   (car candidate) (cadr candidate) folder))
                   :by (grind))
                 (exact (ih hrest))))))))

;;;###autoload
(defun tuned-eshell ()
  "Show a shell in the current buffer's folder as a tab of the side panel.
With `tuned-panel-mode' on, a panel shell already in that folder is shown
again; otherwise a new shell is made there, as its own tab, named after the
folder.  Without the panel, this is `eshell', and the stock `eshell' is
unchanged."
  (interactive)
  (if (not (bound-and-true-p tuned-panel-mode))
      (eshell)
    (let* ((folder (tuned-eshell--folder default-directory))
           (existing (tuned-eshell--find-shell
                      (mapcar
                       (lambda (buffer)
                         (cons (tuned-panel--role buffer)
                               (cons (tuned-eshell--folder
                                      (buffer-local-value 'default-directory buffer))
                                     buffer)))
                       (tuned-panel--buffers))
                      folder)))
      (if existing
          (tuned-panel-show (cddr existing) t)
        ;; `(eshell t)' makes a new buffer.  It must show it nowhere: showing
        ;; it and putting the windows back afterwards would also put back a
        ;; panel filling the frame, after the panel mode had left it.
        (let ((buffer (save-current-buffer
                        (let ((display-buffer-overriding-action
                               '((display-buffer-no-window)
                                 (allow-no-window . t))))
                          (eshell t)
                          (current-buffer)))))
          ;; No label: the tab names the shell after its folder, as the Dired tab does.
          (tuned-panel-pin buffer 'eshell nil)
          (tuned-panel-show buffer t))))))

(defun tuned-eshell--with-trailing-slash (name)
  "Return NAME with a slash at its end."
  (declare (ftype (function (string) string)))
  (if (string-suffix-p "/" name) name (concat name "/")))

(tel-declare tuned-eshell--with-trailing-slash ((name string)) string)

(tel-theorem eshell-folder-trailing-slash ((name string))
  :prop (string-suffix-p "/" (tuned-eshell--with-trailing-slash name))
  :by ((by-cases h (string-suffix-p "/" name)
         (t (unfold tuned-eshell--with-trailing-slash)
            (simp h))
         (nil (unfold tuned-eshell--with-trailing-slash)
              (simp h)))))

(tel-theorem eshell-folder-keeps-slash ((name string))
  :prop (implies (string-suffix-p "/" name)
                 :then (equal (tuned-eshell--with-trailing-slash name) name))
  :by ((intro h) (unfold tuned-eshell--with-trailing-slash) (simp h)))

(tel-theorem eshell-folder-adds-slash ((name string))
  :prop (implies (not (string-suffix-p "/" name))
                 :then (equal (tuned-eshell--with-trailing-slash name)
                              (concat name "/")))
  :by ((intro h) (unfold tuned-eshell--with-trailing-slash) (simp h)))

(defun tuned-eshell--folder (directory)
  "Return DIRECTORY as an absolute folder name, with its trailing slash."
  (tuned-eshell--with-trailing-slash (expand-file-name directory)))

(provide 'tuned-eshell)
;;; tuned-eshell.el ends here
