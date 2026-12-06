;;; tuned-scratch-buffer.el --- a scratch buffer of its own, as a panel tab -*- lexical-binding: t; -*-

;; Author: Xueliang Zhong
;; Version: 0.1.0
;; Package-Requires: ((emacs "30.1") (tuned-panel "0.1.0"))
;; Keywords: convenience

;;; Commentary:

;; `tuned-scratch-buffer' shows *tuned-scratch*, a scratch buffer of its own.
;; It is not the traditional *scratch*: that buffer, its `scratch-buffer'
;; command and `persistent-scratch' are left exactly as they are.  With
;; `tuned-panel-mode' on, *tuned-scratch* is a tab of the side panel; with it
;; off, it is shown in the selected window.

;;; Code:

(require 'tuned-panel)

(defconst tuned-scratch-buffer-name "*tuned-scratch*"
  "Name of the scratch buffer this module shows.")

(defun tuned-scratch-buffer--buffer ()
  "Return the *tuned-scratch* buffer, made in `text-mode' when it is new."
  (let ((buffer (get-buffer-create tuned-scratch-buffer-name)))
    (with-current-buffer buffer
      (unless (derived-mode-p 'text-mode)
        (text-mode)))
    buffer))

;;;###autoload
(defun tuned-scratch-buffer ()
  "Show *tuned-scratch* as a tab of the side panel, or in the selected window.
With `tuned-panel-mode' on, *tuned-scratch* is pinned as a panel tab and
selected.  Otherwise it is shown as `switch-to-buffer' shows a buffer.
The traditional *scratch* is not touched."
  (interactive)
  (let ((buffer (tuned-scratch-buffer--buffer)))
    (if (bound-and-true-p tuned-panel-mode)
        (tuned-panel-show (tuned-panel-pin buffer 'scratch "Scratch") t)
      (switch-to-buffer buffer))))

(provide 'tuned-scratch-buffer)
;;; tuned-scratch-buffer.el ends here
