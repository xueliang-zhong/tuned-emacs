;;; tuned-core.el --- what tuned-emacs knows about itself -*- lexical-binding: t; -*-

;; Author: Xueliang Zhong
;; Version: 0.1.0
;; Package-Requires: ((emacs "30.1"))
;; Keywords: tools

;;; Commentary:
;; Version, paths and progress reporting.  init.el loads this before any
;; other module, so later files do not build the distribution paths by hand.

;;; Code:

(require 'seq)
(require 'subr-x)

;; package.el is not loaded on a normal start until a package is missing.
;; These declarations let the helpers below read its data without loading it.
(defvar package-alist)
(defvar package-selected-packages)
(declare-function package-desc-version "package" (desc))
(declare-function package-version-join "package" (version))

(defconst tuned-root
  (file-name-as-directory
   (expand-file-name ".." (file-name-directory
                           (or load-file-name buffer-file-name))))
  "The tuned-emacs checkout: the directory above lisp/.")

(defconst tuned-lisp-dir (expand-file-name "lisp/" tuned-root)
  "The directory holding the distribution's Lisp files.")

(defconst tuned-version
  (string-trim
   (with-temp-buffer
     (insert-file-contents (expand-file-name "VERSION" tuned-root))
     (buffer-string)))
  "Version of this tuned-emacs distribution.")

(defun tuned-version ()
  "Show the version of this tuned-emacs distribution."
  (interactive)
  (message "tuned-emacs %s" tuned-version))

(defvar tuned-user-dir nil
  "User folder from the profile stub, or nil when it is not set.")

(defvar tuned-user-packages nil
  "Extra packages from the user folder's packages.el.")

(defvar tuned-user-vc-packages nil
  "Git packages from the user folder's packages.el.")

(defvar tuned-load-author-config nil
  "Non-nil uses the author's configuration in configs/ instead of a user folder.
The profile stub sets it when the profile was installed with
TUNED_AUTHOR_CONFIG=1.")

(defun tuned-author-config-enabled-p ()
  "Non-nil when configs/xueliang-*.el should stand in for a user folder.
The profile stub is authoritative.  The environment is a fallback for
`just emacs-try' and the other just recipes, which set
TUNED_AUTHOR_CONFIG=1: a profile stub rewritten without the author setting
must not silently fall back to the blank user-folder defaults (and lose the
author's font and theme)."
  (or tuned-load-author-config
      (member (getenv "TUNED_AUTHOR_CONFIG") '("1" "true" "yes"))))

(defvar native-comp-jit-compilation)
(defvar native-comp-enable-subr-trampolines)
(defvar package-native-compile)

(defun tuned-native-compile-disabled (&rest _)
  "Say that native compilation is turned off for now, in a buffer."
  (interactive)
  (with-current-buffer (get-buffer-create "*Native Compile*")
    (let ((inhibit-read-only t))
      (erase-buffer)
      (insert "Native compilation is turned off for now; nothing was compiled.\n"))
    (special-mode)
    (goto-char (point-min))
    (display-buffer (current-buffer))
    nil))

(defconst tuned-native-compile-commands
  '(emacs-lisp-native-compile emacs-lisp-native-compile-and-load
    tuned-native-compile-selection tuned-async-native-compile)
  "Commands that only say native compilation is off.")

(defun tuned-disable-native-compilation ()
  "Turn native compilation off: its settings, functions and commands."
  (setq native-comp-jit-compilation nil
        native-comp-enable-subr-trampolines nil
        package-native-compile nil)
  (dolist (command tuned-native-compile-commands)
    (advice-add command :override #'tuned-native-compile-disabled))
  ;; Called by other code too: they do nothing, without a buffer.
  (dolist (function '(native-compile native-compile-async))
    (advice-add function :override #'ignore)))

(defvar tuned-term-session nil
  "Non-nil when this start is the light terminal editor.  init.el sets it.")

(defvar tuned-ready-time nil
  "When the keys could first be used, if that was after `after-init-time'.
The terminal editor loads them after its first screen and sets this; the
home screen then counts the start up to here.")

(defun tuned-term-session-p (display daemon batch switch)
  "Non-nil when this start should load the light terminal editor.
DISPLAY is `initial-window-system', DAEMON is (daemonp), BATCH is
`noninteractive' and SWITCH is $TUNED_TERM, where \"0\" asks for the full
profile.  Only the author's configuration has a terminal editor."
  (and (not display)
       (not daemon)
       (not batch)
       (not (equal switch "0"))
       (tuned-author-config-enabled-p)
       t))

;; configs/ holds the blank starting point (config.el, packages.el), which
;; `tuned install' copies into a new user folder, and the author's files with
;; the same names behind a prefix (xueliang-config.el, xueliang-packages.el).
;; local.el has no stand-in: the author's machine paths are set in
;; configs/xueliang-config.el.
(defconst tuned-author-prefix "xueliang-"
  "Prefix of the author's files in configs/.
With `tuned-load-author-config', NAME in the user folder is
configs/PREFIXNAME.")

(defun tuned-user-folder ()
  "Return (SOURCE . DIR) for the user folder in use, or nil.
SOURCE is `author' when `tuned-load-author-config' is set, else the first
of `stub', `environment', `xdg' or `home' whose folder exists."
  (if (tuned-author-config-enabled-p)
      (cons 'author (expand-file-name "configs/" tuned-root))
    (tuned-user-folder--lookup)))

(defun tuned-user-folder--lookup ()
  "Return (SOURCE . DIR) for the first user folder that exists, or nil."
  (let* ((xdg (or (getenv "XDG_CONFIG_HOME")
                  (expand-file-name "~/.config")))
         ;; An empty variable means unset; "" would expand to the current
         ;; directory and pick up whatever config.el lies there.
         (environment (let ((dir (getenv "TUNED_EMACS_USER_DIR")))
                        (and dir (not (string-empty-p dir)) dir)))
         (candidates
          (list (cons 'stub tuned-user-dir)
                (cons 'environment environment)
                (cons 'xdg (expand-file-name "tuned-emacs/" xdg))
                (cons 'home (expand-file-name "~/.tuned-emacs.d/")))))
    (when-let* ((candidate
                 (seq-find (lambda (candidate)
                             (let ((dir (cdr candidate)))
                               (and dir
                                    (file-directory-p (expand-file-name dir)))))
                           candidates)))
      (cons (car candidate)
            (file-name-as-directory
             (expand-file-name (cdr candidate)))))))

(defun tuned-user-file (name)
  "Return the absolute path of NAME in the user folder, or nil.
In configs/, NAME is the author's file `tuned-author-prefix'NAME, or nil
when there is no such file."
  (when-let* ((user (tuned-user-folder)))
    (if (eq (car user) 'author)
        (let ((file (expand-file-name (concat tuned-author-prefix name)
                                      (cdr user))))
          (and (file-exists-p file) file))
      (expand-file-name name (cdr user)))))

(defvar tuned-progress (equal (getenv "TUNED_PROGRESS") "1")
  "Non-nil when the tuned CLI asked for step-by-step progress output.")

(defun tuned-report (format-string &rest args)
  "Print a progress line when `tuned-progress' is set.
Written to stderr one character at a time: batch stdout is buffered, so
progress written to it appears only at exit.  stderr is unbuffered, so
every character appears as soon as it is written."
  (when tuned-progress
    (mapc #'external-debugging-output
          (concat (apply #'format format-string args) "\n"))))

;; ============================================================
;; Fault isolation
;; ============================================================
;; init.el loads the distribution one step at a time.  A broken module or a
;; user file must not stop the rest of the profile from loading: `init.el'
;; wraps each step in one of the functions below, which record the error and
;; let startup continue.  `tuned-doctor' reports what failed.

(defvar tuned-load-failures nil
  "Load steps that failed during this session, newest first.
Each entry is a plist with :label (a string), :error (the message) and
:time (a float).  See `tuned-load-module', `tuned-load-file' and
`tuned-protect'.")

(defun tuned--record-load-failure (label err)
  "Record that LABEL failed with ERR, message it, and return nil."
  (let ((entry (list :label (if (stringp label) label (format "%s" label))
                     :error (error-message-string err)
                     :time (float-time))))
    (push entry tuned-load-failures)
    (message "tuned-emacs: %s failed: %s"
             (plist-get entry :label) (plist-get entry :error))
    nil))

(defun tuned-load-module (feature &optional label)
  "Require FEATURE, recording an error instead of signalling it.
LABEL names the step in the report; it defaults to FEATURE's name.  This is
`require' with `condition-case' around it, so a broken module leaves the
rest of `init.el' working.  Return non-nil when FEATURE is available."
  (condition-case err
      (progn (require feature) t)
    (error (tuned--record-load-failure (or label (symbol-name feature)) err))))

(defun tuned-load-file (file &optional label)
  "Load FILE, recording an error instead of signalling it.
LABEL names the step in the report; it defaults to FILE's name.  A missing
FILE is not an error, as with `load' and NOERROR.  Return non-nil when FILE
loaded."
  (condition-case err
      ;; Prefer the newer of FILE and its .elc: an edited source must never
      ;; lose to a stale byte-compiled copy.
      (let ((load-prefer-newer t))
        (load file nil t)
        t)
    (error (tuned--record-load-failure
            (or label (file-name-nondirectory file)) err))))

(defun tuned-protect (label function)
  "Call FUNCTION with no arguments, recording an error instead of signalling.
LABEL names the step in the report.  Return non-nil when FUNCTION returned
normally.  Use it for init steps that are calls rather than loads, such as
package installation or enabling a mode."
  (condition-case err
      (progn (funcall function) t)
    (error (tuned--record-load-failure label err))))

(defun tuned-load-failures-summary ()
  "Return a one-line summary of `tuned-load-failures', or nil when none."
  (when tuned-load-failures
    (format "%d load step(s) failed (%s); run M-x tuned-doctor"
            (length tuned-load-failures)
            (mapconcat (lambda (failure) (plist-get failure :label))
                       (reverse tuned-load-failures) ", "))))

(defun tuned-report-load-failures ()
  "Message a summary of the load steps that failed, if any."
  (when-let* ((summary (tuned-load-failures-summary)))
    (message "tuned-emacs: %s" summary)
    (tuned-report "tuned-emacs: %s" summary)))

(provide 'tuned-core)
;;; tuned-core.el ends here
