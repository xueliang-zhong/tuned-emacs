;;; tuned-completion.el --- buffer completion: completion-at-point, listed by ivy -*- lexical-binding: t; -*-

;; Author: Xueliang Zhong
;; Version: 0.2.0
;; Package-Requires: ((emacs "30.1"))
;; Keywords: convenience

;;; Commentary:
;; C-n / C-p in Evil insert state, and TAB in a text buffer, complete the word
;; before point with `completion-at-point': the sources are the functions in
;; `completion-at-point-functions' (cape's dabbrev and file names, the mode's
;; own).  The candidates are listed in ivy, the same list M-x and find-file use,
;; so typing narrows them and RET inserts the choice.  The list is ivy's, so it
;; is the floating frame in a graphical Emacs and the minibuffer in a terminal.
;;
;; This replaces the earlier menu of its own (a bounded scan, an overlay or a
;; posframe that cycled the candidates in place).  Nothing opens by itself while
;; typing any more: completion starts with C-n, C-p or TAB.

;;; Code:

(require 'ivy nil t) ; optional: the list is ivy's; loaded by tuned-ivy
(declare-function ivy-completion-in-region "ivy" (start end collection &optional predicate))

(declare-function evil-define-key* "evil-core")
;; Evil's C-n and C-p are functions of its own; set them while this mode is on.
(defvar evil-complete-next-func)
(defvar evil-complete-previous-func)

(defgroup tuned-completion nil
  "Buffer completion through `completion-at-point', listed by ivy."
  :group 'convenience
  :prefix "tuned-completion-")

(defcustom tuned-completion-tab-fallback #'indent-for-tab-command
  "Command run by `tuned-completion-tab' when there is nothing to complete.
Set it to the command TAB should normally run in your editing style."
  :type 'function)

(defcustom tuned-completion-tab-before nil
  "Function tried before `tuned-completion-tab' completes.
It is called with no arguments and should return non-nil when it handled
TAB itself, for example by expanding an Org structure template."
  :type '(choice (const :tag "None" nil) function))

(defun tuned-completion--cjk-word-char-p (char)
  "Non-nil when CHAR is a word character of a CJK script."
  (and char
       (memq (char-syntax char) '(?w ?_))
       (memq (aref char-script-table char)
             '(han kana bopomofo hangul cjk-misc))))

(defun tuned-completion--completable-p ()
  "Non-nil when the word before point can be completed.
CJK text is left alone: the word sources have nothing useful for it."
  (and (not buffer-read-only)
       (let ((char (char-before)))
         (and char
              (memq (char-syntax char) '(?w ?_))
              (not (tuned-completion--cjk-word-char-p char))))))

(defun tuned-completion-complete ()
  "Complete the word before point, listing the candidates in ivy.
Uses `completion-at-point' and its sources; the choice is inserted, and
nothing is inserted when there are no candidates."
  (interactive)
  (let ((completion-in-region-function #'ivy-completion-in-region))
    (completion-at-point)))

(defun tuned-completion-next (&optional _arg)
  "Complete the word before point, like Vim's C-n: the list is ivy's."
  (interactive "P")
  (tuned-completion-complete))

(defun tuned-completion-previous (&optional _arg)
  "Complete the word before point, like Vim's C-p: the list is ivy's."
  (interactive "P")
  (tuned-completion-complete))

(defun tuned-completion-tab ()
  "Complete the word before point, or run `tuned-completion-tab-fallback'.
`tuned-completion-tab-before' gets the first chance, so an Org structure
template can expand before anything is completed."
  (interactive)
  (cond
   ((and tuned-completion-tab-before (funcall tuned-completion-tab-before)))
   ((tuned-completion--completable-p)
    (tuned-completion-complete))
   (t
    (call-interactively tuned-completion-tab-fallback))))

;;;###autoload
(define-minor-mode tuned-completion-mode
  "Buffer completion with `completion-at-point', listed by ivy.
Evil's C-n and C-p in insert state complete the word before point through
`tuned-completion-next' and `tuned-completion-previous'."
  :global t
  :lighter nil
  :group 'tuned-completion
  (if tuned-completion-mode
      (tuned-completion--set-evil-funcs t)
    (tuned-completion--set-evil-funcs nil)))

(defvar tuned-completion--evil-next-original nil
  "Evil's `evil-complete-next-func' before this mode replaced it.")

(defvar tuned-completion--evil-previous-original nil
  "Evil's `evil-complete-previous-func' before this mode replaced it.")

(defun tuned-completion--set-evil-funcs (enable)
  "Point Evil's C-n/C-p at this completion when ENABLE is non-nil."
  (when (boundp 'evil-complete-next-func)
    (if enable
        (progn
          (unless (eq evil-complete-next-func #'tuned-completion-next)
            (setq tuned-completion--evil-next-original evil-complete-next-func))
          (unless (eq evil-complete-previous-func #'tuned-completion-previous)
            (setq tuned-completion--evil-previous-original
                  evil-complete-previous-func))
          (setq evil-complete-next-func #'tuned-completion-next
                evil-complete-previous-func #'tuned-completion-previous))
      (when (eq evil-complete-next-func #'tuned-completion-next)
        (setq evil-complete-next-func tuned-completion--evil-next-original))
      (when (eq evil-complete-previous-func #'tuned-completion-previous)
        (setq evil-complete-previous-func
              tuned-completion--evil-previous-original)))))

;; If the mode was enabled before Evil loaded, install the keys now.
(with-eval-after-load 'evil
  (when tuned-completion-mode
    (tuned-completion--set-evil-funcs t)))

(provide 'tuned-completion)
;;; tuned-completion.el ends here
