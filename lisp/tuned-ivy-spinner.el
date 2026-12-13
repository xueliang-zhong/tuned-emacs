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

(defvar tuned-ivy-spinner--process nil
  "The newest counsel search process: only its end stops the frame.
counsel kills the previous search when a new one starts, and the killed
process's sentinel can run after the new one has started.")

(defun tuned-ivy-spinner--start-here ()
  "Animate the frame in this minibuffer, unless it already runs."
  (unless (tuned-spinner-running-p nil #'tuned-ivy-spinner--draw)
    (tuned-spinner-start #'tuned-ivy-spinner--draw
                         :frames tuned-spinner-one-dot-frames
                         :interval tuned-spinner-one-dot-interval)))

(defun tuned-ivy-spinner--start-when-shown ()
  "Start the frame in the minibuffer just set up, if the search still runs.
The first search of counsel-rg starts before `ivy-read' enters the
minibuffer, so its frame starts here."
  (remove-hook 'minibuffer-setup-hook #'tuned-ivy-spinner--start-when-shown)
  (when (process-live-p tuned-ivy-spinner--process)
    (tuned-ivy-spinner--start-here)))

(defun tuned-ivy-spinner--start (process)
  "Animate the minibuffer's frame while counsel's search PROCESS runs.
Return PROCESS, as `counsel--async-command-1' does."
  (setq tuned-ivy-spinner--process process)
  (if (minibufferp)
      (tuned-ivy-spinner--start-here)
    (add-hook 'minibuffer-setup-hook #'tuned-ivy-spinner--start-when-shown))
  process)

(defun tuned-ivy-spinner--stop-in (buffer)
  "Stop the frame in BUFFER and clear it."
  (when (buffer-live-p buffer)
    (with-current-buffer buffer
      (when (tuned-spinner-running-p nil #'tuned-ivy-spinner--draw)
        (tuned-spinner-stop nil #'tuned-ivy-spinner--draw))
      (tuned-ivy-spinner--draw nil))))

(defun tuned-ivy-spinner--stop (process _message)
  "Stop the frame when counsel's newest search PROCESS has exited."
  (when (and (eq process tuned-ivy-spinner--process)
             (memq (process-status process) '(exit signal)))
    (setq tuned-ivy-spinner--process nil)
    (let ((window (active-minibuffer-window)))
      (when window
        (tuned-ivy-spinner--stop-in (window-buffer window))))))

(defun tuned-ivy-spinner--exit ()
  "Clear the frame when the minibuffer exits while a search still runs.
The minibuffer buffer is reused, so a frame left running would go on
drawing in it."
  (remove-hook 'minibuffer-setup-hook #'tuned-ivy-spinner--start-when-shown)
  (tuned-ivy-spinner--stop-in (current-buffer)))

(add-hook 'minibuffer-exit-hook #'tuned-ivy-spinner--exit)

(defun tuned-ivy-spinner--redraw (&rest _)
  "Draw the running frame again when the candidates change, so both stay in step."
  (when (tuned-spinner-running-p nil #'tuned-ivy-spinner--draw)
    (tuned-ivy-spinner--draw
     (tuned-spinner-current-frame nil #'tuned-ivy-spinner--draw))))

(with-eval-after-load 'counsel
  (advice-add 'counsel--async-command-1 :filter-return #'tuned-ivy-spinner--start)
  (advice-add 'counsel--async-sentinel :after #'tuned-ivy-spinner--stop))

(with-eval-after-load 'ivy
  (advice-add 'ivy--set-candidates :after #'tuned-ivy-spinner--redraw))

(provide 'tuned-ivy-spinner)
;;; tuned-ivy-spinner.el ends here
