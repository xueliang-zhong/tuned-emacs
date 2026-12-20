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

(defun tuned-eshell-history-search ()
  "Search the eshell history and insert the choice."
  (interactive)
  (if (fboundp 'counsel-esh-history)
      (call-interactively #'counsel-esh-history)
    (call-interactively #'eshell-previous-matching-input)))

;;; Defaults

(defun tuned-eshell--default (symbol value standard)
  "Set SYMBOL to VALUE while it is unset or still STANDARD."
  (when (or (not (boundp symbol)) (equal (default-value symbol) standard))
    (set-default symbol value)))

(tuned-eshell--default 'eshell-history-size 10000 128)
(tuned-eshell--default 'eshell-hist-ignoredups t nil)
(tuned-eshell--default 'eshell-buffer-maximum-lines 10000 1024)
(tuned-eshell--default 'eshell-scroll-to-bottom-on-input 'this nil)

(with-eval-after-load 'esh-mode
  (add-hook 'eshell-output-filter-functions #'eshell-truncate-buffer 'append)
  (when (fboundp 'evil-define-key*)
    (evil-define-key* '(insert normal) eshell-mode-map
      (kbd "C-r") #'tuned-eshell-history-search)))

(defun tuned-eshell--trim-modules ()
  "Leave `tuned-eshell-unused-modules' out of the standard `eshell-modules-list'."
  (when (and (boundp 'eshell-modules-list)
             (not (get 'eshell-modules-list 'saved-value))
             (equal eshell-modules-list
                    (eval (car (get 'eshell-modules-list 'standard-value)) t)))
    (setq eshell-modules-list
          (seq-remove (lambda (module) (memq module tuned-eshell-unused-modules))
                      eshell-modules-list))))

;; Runs now when eshell is loaded already, else right after it loads.
(with-eval-after-load 'eshell (tuned-eshell--trim-modules))

;;; The shell as a tool of the side panel

(declare-function tuned-panel-pin "tuned-panel" (buffer role label))
(declare-function tuned-panel-show "tuned-panel" (buffer &optional select))
(declare-function tuned-panel--role "tuned-panel" (buffer))
(declare-function tuned-panel--buffers "tuned-panel" (&optional side))
(defvar tuned-panel-mode)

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
           (existing (seq-find
                      (lambda (buffer)
                        (and (eq (tuned-panel--role buffer) 'eshell)
                             (equal (tuned-eshell--folder
                                     (buffer-local-value 'default-directory buffer))
                                    folder)))
                      (tuned-panel--buffers))))
      (if existing
          (tuned-panel-show existing t)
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

(defun tuned-eshell--folder (directory)
  "Return DIRECTORY as an absolute folder name, with its trailing slash."
  (file-name-as-directory (expand-file-name directory)))

(provide 'tuned-eshell)
;;; tuned-eshell.el ends here
