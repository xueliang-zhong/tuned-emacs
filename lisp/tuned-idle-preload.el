;;; tuned-idle-preload.el --- load heavy features while Emacs is idle -*- lexical-binding: t; -*-

;; Package-Requires: ((emacs "30.1"))

;;; Commentary:

;; Some commands load a large feature the first time they run: `eshell' is
;; about 150 ms, `dired' about 30 ms.  This module loads the features in
;; `tuned-idle-preload-features' while Emacs is idle instead, one per idle
;; tick, so a key pressed in the middle waits for at most one of them.  Then
;; it runs the functions in `tuned-idle-preload-functions', one per tick, for
;; the work that is not a load: eshell's first-use setup, for one.  A feature
;; that is already loaded costs nothing, and one that fails is skipped, not
;; retried.

;;; Code:

(defcustom tuned-idle-preload-features '(dired eshell tuned-dired tuned-eshell diff-mode)
  "Features to load while Emacs is idle, in this order.
`eshell' loads `tuned-eshell' by itself, through `with-eval-after-load';
listing it again only makes sure it is loaded.  `diff-mode' is the library
`tuned-git-show-mode' requires when it is first activated (about 11 ms)."
  :type '(repeat symbol)
  :group 'tuned-idle-preload)

(defcustom tuned-idle-preload-delay 2
  "Seconds of idle time before the first feature is loaded."
  :type 'number
  :group 'tuned-idle-preload)

(defcustom tuned-idle-preload-functions '(tuned-eshell-warm-up tuned-sk-warm-themes)
  "Functions to run while Emacs is idle, after the features, in this order.
A function that is not defined yet is skipped."
  :type '(repeat function)
  :group 'tuned-idle-preload)

(defvar tuned-idle-preload--pending nil
  "The features still waiting to be loaded by the idle preloader.")

(defvar tuned-idle-preload--pending-functions nil
  "The functions still waiting to be run by the idle preloader.")

(defun tuned-idle-preload--report (what error)
  "Say that WHAT failed with ERROR."
  (message "tuned-idle-preload: %s failed: %s" what (error-message-string error)))

(defun tuned-idle-preload--next ()
  "Do the next waiting step, then wait for the next idle tick."
  (cond
   (tuned-idle-preload--pending
    (let ((feature (pop tuned-idle-preload--pending)))
      (condition-case err
          (require feature nil t)
        (error (tuned-idle-preload--report feature err)))))
   (tuned-idle-preload--pending-functions
    (let ((function (pop tuned-idle-preload--pending-functions)))
      (when (fboundp function)
        (condition-case err
            (funcall function)
          (error (tuned-idle-preload--report function err)))))))
  (when (or tuned-idle-preload--pending tuned-idle-preload--pending-functions)
    (run-with-idle-timer 0.5 nil #'tuned-idle-preload--next)))

(defun tuned-idle-preload-start ()
  "Start the idle work once Emacs has been idle a while."
  (setq tuned-idle-preload--pending (copy-sequence tuned-idle-preload-features)
        tuned-idle-preload--pending-functions
        (copy-sequence tuned-idle-preload-functions))
  (run-with-idle-timer tuned-idle-preload-delay nil #'tuned-idle-preload--next))

(defun tuned-idle-preload-now ()
  "Do all the idle work at once: the features, then the functions.
This is the same work as the idle preloader, without waiting for idle."
  (dolist (feature tuned-idle-preload-features)
    (condition-case err
        (require feature nil t)
      (error (tuned-idle-preload--report feature err))))
  (dolist (function tuned-idle-preload-functions)
    (when (fboundp function)
      (condition-case err
          (funcall function)
        (error (tuned-idle-preload--report function err)))))
  (setq tuned-idle-preload--pending nil
        tuned-idle-preload--pending-functions nil))

(provide 'tuned-idle-preload)
;;; tuned-idle-preload.el ends here
