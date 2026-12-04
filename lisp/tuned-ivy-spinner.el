;;; tuned-ivy-spinner.el --- Animate counsel's asynchronous search state -*- lexical-binding: t; -*-

;; Author: Xueliang Zhong
;; Version: 0.1.0
;; Package-Requires: ((emacs "30.1") (counsel "0.15") (tuned-spinner "0.2.0"))
;; Keywords: convenience, completion

;;; Commentary:
;; counsel runs a search as an asynchronous process and fills the ivy list as
;; its output arrives (counsel-rg, counsel-git-grep, ...).  While that process
;; runs, one cell in front of the minibuffer prompt animates with the same
;; clock and frames as the other loaders of this config; when the process ends
;; the cell is cleared.  The frames are one cell wide, so the typed text never
;; moves.

;;; Code:

(require 'cl-lib)
(require 'tuned-spinner)

(declare-function counsel--async-command-1 "counsel")
(declare-function counsel--async-sentinel "counsel")

(defvar-local tuned-ivy-spinner--overlay nil
  "The one-cell overlay in front of the prompt that shows the frame.")

(defun tuned-ivy-spinner--overlay ()
  "Return this minibuffer's frame overlay, made at the start of the prompt."
  (unless (and (overlayp tuned-ivy-spinner--overlay)
               (overlay-buffer tuned-ivy-spinner--overlay))
    (setq tuned-ivy-spinner--overlay
          (make-overlay (point-min) (point-min) nil t nil)))
  tuned-ivy-spinner--overlay)

(defun tuned-ivy-spinner--draw (frame)
  "Show FRAME in front of the prompt; nil removes the overlay."
  (if (null frame)
      (when (overlayp tuned-ivy-spinner--overlay)
        (delete-overlay tuned-ivy-spinner--overlay))
    (overlay-put (tuned-ivy-spinner--overlay) 'before-string frame)))

(defun tuned-ivy-spinner--start (&rest _)
  "Animate this minibuffer's frame while counsel's search process runs."
  (when (minibufferp)
    (unless (tuned-spinner-running-p)
      (tuned-spinner-start #'tuned-ivy-spinner--draw
                           :frames tuned-spinner-one-dot-frames
                           :interval tuned-spinner-one-dot-interval))))

(defun tuned-ivy-spinner--stop (process _message)
  "Stop the frame when counsel's search PROCESS has exited."
  (when (memq (process-status process) '(exit signal))
    (let ((window (active-minibuffer-window)))
      (when window
        (with-current-buffer (window-buffer window)
          (when (tuned-spinner-running-p)
            (tuned-spinner-stop))
          (tuned-ivy-spinner--draw nil))))))

(defun tuned-ivy-spinner--redraw (&rest _)
  "Draw the running frame again when the candidates change, so both stay in step."
  (when (tuned-spinner-running-p)
    (tuned-ivy-spinner--draw (tuned-spinner-current-frame))))

(with-eval-after-load 'counsel
  (advice-add 'counsel--async-command-1 :after #'tuned-ivy-spinner--start)
  (advice-add 'counsel--async-sentinel :after #'tuned-ivy-spinner--stop))

(with-eval-after-load 'ivy
  (advice-add 'ivy--set-candidates :after #'tuned-ivy-spinner--redraw))

(provide 'tuned-ivy-spinner)
;;; tuned-ivy-spinner.el ends here
