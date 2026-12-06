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
;;
;; Its text is kept between sessions in `tuned-scratch-buffer-file': it is read
;; back when the buffer is made, and written when Emacs exits and while Emacs
;; is idle.

;;; Code:

(require 'tuned-panel)

(defconst tuned-scratch-buffer-name "*tuned-scratch*"
  "Name of the scratch buffer this module shows.")

(defgroup tuned-scratch-buffer nil
  "The *tuned-scratch* buffer, kept between sessions."
  :group 'convenience)

(defcustom tuned-scratch-buffer-file
  (expand-file-name "tuned-scratch.txt" user-emacs-directory)
  "File where the text of *tuned-scratch* is kept between sessions."
  :type 'file
  :group 'tuned-scratch-buffer)

(defun tuned-scratch-buffer--restore ()
  "Fill the current buffer from `tuned-scratch-buffer-file', when it exists."
  (when (file-readable-p tuned-scratch-buffer-file)
    (let ((inhibit-read-only t))
      (erase-buffer)
      (insert-file-contents tuned-scratch-buffer-file)
      (goto-char (point-min)))))

(defun tuned-scratch-buffer-save ()
  "Write the text of *tuned-scratch* to `tuned-scratch-buffer-file'.
Does nothing while the buffer does not exist."
  (when-let* ((buffer (get-buffer tuned-scratch-buffer-name)))
    (with-current-buffer buffer
      (write-region (point-min) (point-max) tuned-scratch-buffer-file nil 'silent))))

(defun tuned-scratch-buffer--buffer ()
  "Return the *tuned-scratch* buffer, made in `text-mode' when it is new.
A new buffer is filled from the file the text was kept in."
  (let ((new (not (get-buffer tuned-scratch-buffer-name)))
        (buffer (get-buffer-create tuned-scratch-buffer-name)))
    (with-current-buffer buffer
      (unless (derived-mode-p 'text-mode)
        (text-mode))
      (when new
        (tuned-scratch-buffer--restore)))
    buffer))

;; Keep the text across restarts: save it when Emacs exits, and while idle.
;; Batch runs (the tests) do not write the file.
(unless noninteractive
  (add-hook 'kill-emacs-hook #'tuned-scratch-buffer-save)
  (run-with-idle-timer 30 t #'tuned-scratch-buffer-save))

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
