;;; tuned-ivy.el --- the minibuffer: ivy lists, counsel commands, swiper search -*- lexical-binding: t; -*-

;; Author: Xueliang Zhong
;; Version: 0.1.0
;; Package-Requires: ((emacs "30.1") (ivy "0.15") (counsel "0.15") (swiper "0.15"))
;; Keywords: convenience, completion

;;; Commentary:
;; The minibuffer's completion lists are ivy's.  `ivy-mode' takes over
;; `completing-read'; `counsel-mode' gives the commands M-x, find-file and the
;; rest their counsel versions; swiper is the search (C-s and the leader keys
;; that used to be consult-line).  Matching is ivy's own: the words typed match
;; in any order, like orderless.  The list is the default minibuffer: no posframe,
;; which would add a layer that is hard to debug.
;;
;; Replaces Crafted's vertico, consult, orderless, marginalia and embark
;; minibuffer setup: tuned-crafted no longer loads them.  cape stays, for the
;; completion-at-point sources in buffers.

;;; Code:

(require 'ivy)
(require 'counsel)
(require 'swiper)

(setq ivy-use-virtual-buffers t          ; recent files appear in switch-buffer
      ivy-count-format "(%d/%d) "
      ivy-wrap t
      ivy-height 12
      ;; Words in any order, like orderless: "fo ba" finds "foo-bar".
      ivy-re-builders-alist '((t . ivy--regex-plus)))

(ivy-mode 1)
(counsel-mode 1)

;; C-s searches the buffer with swiper, as C-s did with consult-line.
(keymap-global-set "C-s" #'swiper-isearch)
;; C-r in the minibuffer lists the minibuffer history, as it did with consult.
(keymap-set minibuffer-local-map "C-r" #'counsel-minibuffer-history)

(provide 'tuned-ivy)
;;; tuned-ivy.el ends here
