;;; tuned-doctor.el --- health checks behind `tuned doctor' -*- lexical-binding: t; -*-

;; Author: Xueliang Zhong
;; Version: 0.1.0
;; Package-Requires: ((emacs "30.1"))
;; Keywords: tools

;;; Commentary:
;;
;; The checks behind `tuned doctor' and `M-x tuned-doctor'.  A check returns
;; a plist with a status (`ok', `warn' or `fail'), a title, a detail and an
;; optional fix.  Only `fail' makes the command exit non-zero.

;;; Code:

(require 'tuned-help) ; the ? key
(require 'package)
(require 'seq)
(require 'subr-x)
(require 'tuned-core)

(defgroup tuned-doctor nil
  "Health checks for the tuned-emacs distribution."
  :group 'tools)

(defcustom tuned-doctor-programs '("git" "curl" "gpg")
  "Programs the installation needs."
  :type '(repeat string)
  :group 'tuned-doctor)

(defface tuned-doctor-ok
  '((t (:inherit success :weight bold)))
  "Face for the `ok' status of a doctor row."
  :group 'tuned-doctor)

(defface tuned-doctor-warn
  '((t (:inherit warning :weight bold)))
  "Face for the `warn' status of a doctor row."
  :group 'tuned-doctor)

(defface tuned-doctor-fail
  '((t (:inherit error :weight bold)))
  "Face for the `FAIL' status of a doctor row."
  :group 'tuned-doctor)

(defface tuned-doctor-title
  '((t (:inherit font-lock-variable-name-face :weight bold)))
  "Face for the title of a doctor row."
  :group 'tuned-doctor)

(defface tuned-doctor-fix
  '((t (:inherit font-lock-comment-face :slant italic)))
  "Face for the command a doctor row suggests."
  :group 'tuned-doctor)

(defface tuned-doctor-version
  '((t (:inherit font-lock-comment-face :weight bold :height 1.15)))
  "Face for the version heading of the doctor report."
  :group 'tuned-doctor)

(defconst tuned-doctor-font-lock-keywords
  '(("^tuned-emacs .*$" 0 'tuned-doctor-version)
    ("^\\(ok\\)\\_>" 1 'tuned-doctor-ok)
    ("^\\(warn\\)\\_>" 1 'tuned-doctor-warn)
    ("^\\(FAIL\\)\\_>" 1 'tuned-doctor-fail)
    ("^\\(?:ok\\|warn\\|FAIL\\)[ \t]+\\([^:\n]+\\)" 1 'tuned-doctor-title)
    ("[ \t][ \t]-> .*$" 0 'tuned-doctor-fix))
  "Font-lock keywords for `tuned-doctor-mode'.
The report is a list of rows, not a programming language, so only these
patterns are fontified.")

(defun tuned-doctor--result (status title &optional detail fix)
  "Build one doctor result with STATUS, TITLE, DETAIL and FIX."
  (list :status status :title title :detail detail :fix fix))

(defun tuned-doctor--failure-p (result)
  "Non-nil when RESULT is a failure."
  (eq (plist-get result :status) 'fail))

(defun tuned-doctor--distro-root ()
  "Return the tuned-emacs checkout, or nil when the profile is missing."
  (bound-and-true-p tuned-root))

(defun tuned-doctor--version-string ()
  "Return the distribution version, or `unknown'.
An empty VERSION file is no version: it would otherwise pass the check with
a blank line."
  (let ((version
         (or (and (boundp 'tuned-version) tuned-version)
             (let* ((root (tuned-doctor--distro-root))
                    (file (and root (expand-file-name "VERSION" root))))
               (when (and file (file-regular-p file))
                 (with-temp-buffer
                   (insert-file-contents file)
                   (string-trim (buffer-string))))))))
    (if (and (stringp version) (not (string-empty-p version)))
        version
      "unknown")))

(defun tuned-doctor--check-version ()
  "Check that VERSION is readable."
  (let ((version (tuned-doctor--version-string)))
    (if (equal version "unknown")
        (tuned-doctor--result 'fail "version" "VERSION is missing"
                              "restore tuned-emacs/VERSION")
      (tuned-doctor--result 'ok "version" version))))

(defun tuned-doctor--check-emacs ()
  "Check the Emacs version."
  (let ((old (< emacs-major-version 30)))
    (tuned-doctor--result
     (if old 'fail 'ok) "Emacs" emacs-version
     (when old "install Emacs 30 or newer"))))

(defun tuned-doctor--check-programs ()
  "Check the external programs package installation needs."
  (let ((missing (seq-remove #'executable-find tuned-doctor-programs)))
    (if missing
        (tuned-doctor--result
         'fail "programs" (format "missing %s" (string-join missing ", "))
         "install git, curl and gpg")
      (tuned-doctor--result
       'ok "programs" (string-join tuned-doctor-programs ", ")))))

(defun tuned-doctor--check-keyring ()
  "Check package.el's GPG home."
  (let ((dir (cond ((boundp 'package-gnupghome-dir) package-gnupghome-dir)
                   ((boundp 'package-user-dir)
                    (expand-file-name "gnupg" package-user-dir)))))
    (if (and dir (file-directory-p dir))
        (tuned-doctor--result 'ok "ELPA keyring" dir)
      (tuned-doctor--result
       'warn "ELPA keyring" "not found"
       "run tuned sync once to install packages"))))

(defun tuned-doctor--check-stubs ()
  "Check that the profile stubs load this checkout."
  (let ((root (and (boundp 'tuned-root) tuned-root))
        (crafted (and (boundp 'tuned-crafted-home) tuned-crafted-home))
        (init (expand-file-name "init.el" user-emacs-directory)))
    (cond
     ((not root)
      (tuned-doctor--result 'fail "profile stubs" "tuned-root is not set"
                            "run tuned install"))
     ((not (file-directory-p root))
      (tuned-doctor--result 'fail "profile stubs" root
                            "run tuned install"))
     ((not (file-regular-p (expand-file-name "init.el" root)))
      (tuned-doctor--result 'fail "profile stubs" "init.el is missing"
                            "run tuned install"))
     ((not (file-regular-p init))
      (tuned-doctor--result 'fail "profile stubs" init
                            "run tuned install"))
     ((not crafted)
      (tuned-doctor--result 'fail "profile stubs" "tuned-crafted-home is not set"
                            "run tuned install"))
     ((not (file-directory-p crafted))
      (tuned-doctor--result 'fail "profile stubs" crafted
                            "run tuned install"))
     (t (tuned-doctor--result
         'ok "profile stubs" (format "%s -> %s" user-emacs-directory root))))))
(defun tuned-doctor--check-user-folder ()
  "Report the resolved user folder and where it came from."
  (let ((folder (tuned-user-folder)))
    (if folder
        (tuned-doctor--result
         'ok "user folder" (format "%s (%s)" (cdr folder) (car folder)))
      (tuned-doctor--result
       'warn "user folder" "none found" "run tuned install"))))

(defun tuned-doctor--elc-detail (root files)
  "One line per bad .elc in FILES, relative to ROOT, with why it is bad.
A stale .elc is older than its .el, and the times say by how much; an
orphan has no .el at all."
  (let ((lines
         (mapcar
          (lambda (elc)
            (let* ((src (string-remove-suffix "c" elc))
                   (name (file-relative-name elc root)))
              (if (file-exists-p src)
                  (format "%s  stale: %s changed %s, the .elc was built %s"
                          name
                          (file-name-nondirectory src)
                          (format-time-string "%Y-%m-%d %H:%M"
                                              (file-attribute-modification-time
                                               (file-attributes src)))
                          (format-time-string "%Y-%m-%d %H:%M"
                                              (file-attribute-modification-time
                                               (file-attributes elc))))
                (format "%s  orphan: no %s" name
                        (file-name-nondirectory src)))))
          files)))
    (format "%d stale or orphan .elc:\n  %s"
            (length files) (string-join lines "\n  "))))

(defun tuned-doctor--check-elc ()
  "Check for stale or orphaned .elc files in lisp/."
  (let* ((root (tuned-doctor--distro-root))
         (lisp (and root (expand-file-name "lisp/" root))))
    (cond
     ((not (and lisp (file-directory-p lisp)))
      (tuned-doctor--result 'fail "byte code" "lisp/ is missing"
                            "run tuned install"))
     (t
      (let* ((files (directory-files lisp t "\\.elc\\'"))
             (bad (seq-filter
                   (lambda (elc)
                     (let ((src (string-remove-suffix "c" elc)))
                       (or (not (file-exists-p src))
                           (file-newer-than-file-p src elc))))
                   files)))
        (if bad
            (tuned-doctor--result
             'fail "byte code"
             (tuned-doctor--elc-detail root bad)
             "run tuned sync")
          (tuned-doctor--result 'ok "byte code" "no stale .elc")))))))

(defun tuned-doctor--autoloads-body (file)
  "Return the text of autoloads FILE after its Code marker, or nil.
`bin/tuned' replaces the preamble `loaddefs-generate' writes, so only
the part after the marker can be compared."
  (with-temp-buffer
    (insert-file-contents file)
    (goto-char (point-min))
    (and (search-forward "\n;;; Code:\n" nil t)
         (buffer-substring-no-properties (point) (point-max)))))

(defun tuned-doctor--generated-autoloads-body (lisp autoloads)
  "Generate the autoloads of LISP into a temporary file; return its body.
AUTOLOADS, the file in LISP, is left out of the scan, as `bin/tuned'
does.  The temporary file has the same name, so its `provide' matches."
  (let* ((dir (make-temp-file "tuned-autoloads-" t))
         (output (expand-file-name "tuned-autoloads.el" dir))
         ;; Library names are written relative to the output's folder:
         ;; "../../repo/lisp/tuned-dired" here, "tuned-dired" in LISP.
         (prefix (file-relative-name (file-name-as-directory lisp) dir))
         (inhibit-message t)
         (message-log-max nil))
    (require 'loaddefs-gen)
    (unwind-protect
        (progn
          (loaddefs-generate lisp output (list autoloads output) nil nil t)
          (let ((body (tuned-doctor--autoloads-body output)))
            (and body (string-replace prefix "" body))))
      (delete-directory dir t))))

(defun tuned-doctor--check-autoloads ()
  "Check that the generated autoloads are current.
A source newer than the autoload file is only a hint: most edits change
no autoload cookie and no definition prefix.  Then the autoloads are
generated again and compared, so the warning means `tuned sync' would
really change the file."
  (let* ((root (tuned-doctor--distro-root))
         (lisp (and root (expand-file-name "lisp/" root)))
         (autoloads (and lisp (expand-file-name "tuned-autoloads.el" lisp))))
    (cond
     ((not (and autoloads (file-exists-p autoloads)))
      (tuned-doctor--result 'fail "autoloads" "tuned-autoloads.el is missing"
                            "run tuned sync"))
     (t
      (let* ((sources (directory-files lisp t "\\.el\\'"))
             (newer (seq-filter (lambda (src) (file-newer-than-file-p src autoloads))
                                sources)))
        (if (or (null newer)
                (equal (tuned-doctor--autoloads-body autoloads)
                       (tuned-doctor--generated-autoloads-body lisp autoloads)))
            (tuned-doctor--result 'ok "autoloads" "current")
          ;; A stale autoload file still works for the commands it
          ;; already lists; only the missing file breaks an install.
          (tuned-doctor--result 'warn "autoloads" "out of date"
                                "run tuned sync")))))))

(defun tuned-doctor--check-load-failures ()
  "Report startup load steps that failed but were isolated by `init.el'."
  (let ((failures (bound-and-true-p tuned-load-failures)))
    (if (null failures)
        (tuned-doctor--result 'ok "load failures" "none")
      (tuned-doctor--result
       'fail "load failures"
       (format "%d: %s"
               (length failures)
               (string-join
                (mapcar (lambda (failure)
                          (format "%s (%s)"
                                  (plist-get failure :label)
                                  (plist-get failure :error)))
                        (reverse failures))
                ", "))
       "fix the first error, then restart Emacs"))))

(defun tuned-doctor--check-startup-log ()
  "Report the last slow start, if one was recorded."
  (let ((log (expand-file-name "startup-slow.log" user-emacs-directory)))
    (if (not (file-regular-p log))
        (tuned-doctor--result 'ok "slow start" "none logged")
      (with-temp-buffer
        (insert-file-contents log nil 0 200)
        (goto-char (point-min))
        (tuned-doctor--result
         'warn "slow start" (string-trim (buffer-substring
                                          (point-min) (line-end-position)))
         (format "inspect %s" log))))))

(defun tuned-doctor--guard (title check)
  "Run CHECK, returning its result list even when it signals.
TITLE names the check in the failure it reports.  A broken check must not
hide the checks after it: the doctor is what a user runs when things are
already wrong."
  (condition-case err
      (let ((result (funcall check)))
        (if (and (consp result) (keywordp (car result)))
            (list result)
          result))
    (error
     (list (tuned-doctor--result
            'fail title (error-message-string err)
            "report this as a tuned-emacs bug")))))

(defun tuned-doctor--run ()
  "Run every check and return the results.
Each check is guarded: one broken check becomes a FAIL row and the rest
still run."
  (append
   (tuned-doctor--guard "version" #'tuned-doctor--check-version)
   (tuned-doctor--guard "Emacs" #'tuned-doctor--check-emacs)
   (tuned-doctor--guard "load failures" #'tuned-doctor--check-load-failures)
   (tuned-doctor--guard "programs" #'tuned-doctor--check-programs)
   (tuned-doctor--guard "ELPA keyring" #'tuned-doctor--check-keyring)
   (tuned-doctor--guard "profile stubs" #'tuned-doctor--check-stubs)
   (tuned-doctor--guard "user folder" #'tuned-doctor--check-user-folder)
   (tuned-doctor--guard "byte code" #'tuned-doctor--check-elc)
   (tuned-doctor--guard "autoloads" #'tuned-doctor--check-autoloads)
   (tuned-doctor--guard "slow start" #'tuned-doctor--check-startup-log)))

(defun tuned-doctor--render (results)
  "Render RESULTS as one line per check."
  (mapconcat
   (lambda (result)
     (let* ((status (plist-get result :status))
            (title (plist-get result :title))
            (detail (plist-get result :detail))
            (fix (plist-get result :fix))
            (label (pcase status ('ok "ok") ('warn "warn") (_ "FAIL"))))
       (concat (format "%-5s %s" label title)
               (if detail
                   (format ": %s"
                           (replace-regexp-in-string "\n" "\n      " detail))
                 "")
               (if (and fix (not (eq status 'ok))) (format "  -> %s" fix) ""))))
   results "\n"))

(defun tuned-doctor-report ()
  "Return the full doctor report as a string."
  (concat (format "tuned-emacs %s\n\n" (tuned-doctor--version-string))
          (tuned-doctor--render (tuned-doctor--run))
          "\n"))

(defun tuned-doctor--revert (&rest _)
  "Run the checks again and redraw the current report buffer."
  (let ((inhibit-read-only t))
    (erase-buffer)
    (insert (tuned-doctor-report))
    (goto-char (point-min)))
  (font-lock-ensure))

(define-derived-mode tuned-doctor-mode special-mode "Doctor"
  "Major mode for the `*tuned-doctor*' health report.
\\<tuned-doctor-mode-map>Each row is highlighted by status: `ok', `warn' or
`FAIL', and the suggested command is shown in italic.
\\[revert-buffer] runs the checks again; \\[quit-window] buries the buffer."
  (setq-local font-lock-defaults '(tuned-doctor-font-lock-keywords t))
  (setq-local revert-buffer-function #'tuned-doctor--revert)
  (font-lock-mode 1))
(tuned-help-bind tuned-doctor-mode-map)

(tuned-help-define-menu tuned-doctor-mode
  ("Move"
   ("<" "Go to the beginning" beginning-of-buffer)
   (">" "Go to the end" end-of-buffer)))

;;;###autoload
(defun tuned-doctor ()
  "Show a health report for this tuned-emacs installation."
  (interactive)
  (let ((buffer (get-buffer-create "*tuned-doctor*")))
    (with-current-buffer buffer
      (let ((inhibit-read-only t))
        (erase-buffer)
        (insert (tuned-doctor-report)))
      (tuned-doctor-mode)
      (goto-char (point-min))
      (font-lock-ensure))
    (if (bound-and-true-p tuned-panel-mode)
        (tuned-panel-show (tuned-panel-pin buffer 'doctor "Doctor") t)
      (pop-to-buffer buffer))))

(defun tuned-doctor-batch ()
  "Print the doctor report; exit non-zero when a check fails."
  (let* ((results (tuned-doctor--run))
         (report (concat (format "tuned-emacs %s\n\n"
                                 (tuned-doctor--version-string))
                         (tuned-doctor--render results)
                         "\n")))
    (princ report)
    (kill-emacs (if (seq-some #'tuned-doctor--failure-p results) 1 0))))

(declare-function tuned-panel-pin "tuned-panel" (buffer role label))
(declare-function tuned-panel-show "tuned-panel" (buffer &optional select))
(defvar tuned-panel-mode)

(provide 'tuned-doctor)
;;; tuned-doctor.el ends here
