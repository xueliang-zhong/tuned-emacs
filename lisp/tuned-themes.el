;;; tuned-themes.el --- Theme switching that replaces, and Emacs 31 fixes for themes -*- lexical-binding: t; -*-

;; Author: Xueliang Zhong
;; Version: 0.1.0
;; Package-Requires: ((emacs "30.1"))
;; Keywords: faces

;;; Commentary:
;; `load-theme' replaces the theme that is on instead of stacking on it.
;; Two theme packages stop half way on Emacs 31; the fixes here let them load
;; whole: doom-themes' `:style none' boxes, and spacemacs-theme's outline/org
;; face inheritance cycle.  A theme that stops half way leaves its faces half
;; set under whatever theme loads next.

;;; Code:

(require 'seq)

(defun tuned-themes--replace (_theme &optional _no-confirm no-enable)
  "Disable the enabled themes before a theme is loaded, unless NO-ENABLE.
`load-theme' does not replace the theme that is on: both stay enabled, and
the faces of the earlier theme show through the later one.  So every theme
switch, `SPC T s' included, starts from no theme."
  (unless no-enable
    (mapc #'disable-theme custom-enabled-themes)))
(advice-add 'load-theme :before #'tuned-themes--replace)

(defun tuned-themes--drop-box-style-none (spec)
  "Return SPEC with every `:style none' pair removed, at any depth.
Emacs 31 signals \"Invalid face box\" for that style, where earlier versions
drew the plain line box that no :style gives."
  (if (not (consp spec))
      spec
    ;; Walk along the list, recursing only into its elements: the face lists
    ;; are a thousand entries long, too deep to recurse along.
    (let (out)
      (while (consp spec)
        (if (and (eq (car spec) :style) (consp (cdr spec)) (eq (cadr spec) 'none))
            (setq spec (cddr spec))
          (push (tuned-themes--drop-box-style-none (car spec)) out)
          (setq spec (cdr spec))))
      (nconc (nreverse out) spec))))

;; doom-themes 2.3 gives the custom-button faces `:style none': on Emacs 31
;; every doom theme stopped at that face while loading, Tokyo Night included,
;; and left its faces half set under the fallback theme.
(defun tuned-themes--drop-outline-cycle (args)
  "Drop outline-N from a spacemacs theme's `custom-theme-set-faces' ARGS.
spacemacs-theme makes outline-N inherit org-level-N, and Org's own
org-level-N inherits outline-N: once Org is loaded, Emacs 31 refuses the
cycle and the theme stops loading half way.  outline-N keep their defaults."
  (if (string-prefix-p "spacemacs-" (symbol-name (car args)))
      (cons (car args)
            (seq-remove (lambda (spec)
                          (and (consp spec)
                               (string-match-p "\\`outline-[1-8]\\'"
                                               (symbol-name (car spec)))))
                        (cdr args)))
    args))
(advice-add 'custom-theme-set-faces :filter-args #'tuned-themes--drop-outline-cycle)

(defvar doom-themes-base-faces)
(with-eval-after-load 'doom-themes-base
  (setq doom-themes-base-faces
        (tuned-themes--drop-box-style-none doom-themes-base-faces)))

(provide 'tuned-themes)
;;; tuned-themes.el ends here
