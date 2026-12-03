;;; tuned-find-file.el --- Open a file without waiting for git -*- lexical-binding: t; -*-

;; Author: Xueliang Zhong
;; Version: 0.1.0
;; Package-Requires: ((emacs "30.1"))
;; Keywords: files, convenience

;;; Commentary:
;; Opening a file runs `find-file-hook', and one of its functions,
;; `vc-refresh-state', asks git for the file's state and the branch name.
;; Each of those is a synchronous git process: on this profile the hook
;; alone took 37 ms of the 42 ms `find-file' needed, and the first open of a
;; session 85 ms.  Reading the file and choosing its mode take under 1 ms.
;;
;; `tuned-find-file' opens the file without that hook, so the open itself
;; does not wait for git.  Once Emacs has been idle for
;; `tuned-find-file-vc-delay' seconds, the buffer's VC state is refreshed, so
;; the mode line gains its branch and status a moment later, while nothing is
;; typed.  The window handling is `find-file's own, so `display-buffer-alist'
;; and the tuned-windows roles apply as before.
;;
;; Emacs runs Lisp in one thread, so parallel Lisp (threads) does not make
;; this faster.  The git processes are the part that can run in the
;; background, and `tuned-async' is the layer for that; VC's own refresh
;; cannot yet use it, which is why the refresh waits for idle time instead.

;;; Code:

(require 'vc-hooks)

(defgroup tuned-find-file nil
  "Opening files without waiting for git."
  :group 'files)

(defcustom tuned-find-file-vc-delay 0.3
  "Seconds of idle time before a newly opened file's VC state is refreshed."
  :type 'number
  :group 'tuned-find-file)

(defun tuned-find-file--refresh-vc (buffer)
  "Refresh the VC state of BUFFER, if it is still live and visits a file."
  (when (and (buffer-live-p buffer)
             (buffer-local-value 'buffer-file-name buffer))
    (with-current-buffer buffer
      (vc-refresh-state))))

(defun tuned-find-file--schedule (buffer)
  "Refresh BUFFER's VC state once Emacs is idle.  A list of buffers is skipped."
  (when (bufferp buffer)
    (run-with-idle-timer tuned-find-file-vc-delay nil
                         #'tuned-find-file--refresh-vc buffer)))

;;;###autoload
(defun tuned-find-file (filename &optional wildcards)
  "Visit FILENAME like `find-file', without waiting for git.
The VC state follows once Emacs is idle for `tuned-find-file-vc-delay'."
  (interactive (find-file-read-args "Find file: " nil))
  (let* ((find-file-hook (remq 'vc-refresh-state find-file-hook))
         (buffer (progn (find-file filename wildcards) (current-buffer))))
    (tuned-find-file--schedule buffer)
    buffer))

;;;###autoload
(defun tuned-find-file-noselect (filename &optional nowarn rawfile wildcards)
  "Return the buffer visiting FILENAME, like `find-file-noselect', without git.
Nothing is selected or displayed.  The VC state follows once Emacs is idle.
Use it wherever a file is read into a buffer for later, such as a preview,
a session restore or a Dired entry."
  (let* ((find-file-hook (remq 'vc-refresh-state find-file-hook))
         (buffer (find-file-noselect filename nowarn rawfile wildcards)))
    (tuned-find-file--schedule buffer)
    buffer))

(provide 'tuned-find-file)
;;; tuned-find-file.el ends here
