;;; tuned-native-compile.el --- queue and monitor native compilations -*- lexical-binding: t; -*-

;;; Commentary:

;; `tuned-async-native-compile' called without a callback comes here.  Requests
;; go into one queue, so only one child Emacs runs at a time, however fast the
;; requests come.  A file that is already queued or running is not queued again.
;; The monitor buffer `*tuned-native-compile*' shows each job in turn, and its
;; mode line has a spinner for the job that is running.

;;; Code:

(require 'cl-lib)
(require 'subr-x)
(require 'tuned-async)
(require 'tuned-async-evaluate)
(require 'tuned-spinner)
(require 'tuned-windows)

;; `tuned-jobs' loads on the first task, not at startup.
(autoload 'tuned-jobs-register "tuned-jobs" nil nil)
(autoload 'tuned-jobs-adopt "tuned-jobs")
(autoload 'tuned-jobs-finish "tuned-jobs")

(declare-function tuned-async-evaluate-result "tuned-async-evaluate" (proc &optional id))

(defvar tuned-native-compile-buffer-name "*tuned-native-compile*"
  "Name of the buffer that shows the progress of native compilations.")

(defvar tuned-native-compile--queue-key 'tuned-native-compile
  "The queue key of native compilations; one child runs at a time for it.")

(defvar tuned-native-compile--pending nil
  "Files queued or running, oldest first.  A file is removed when its child ends.")

(define-derived-mode tuned-native-compile-mode special-mode "Native-Compile"
  "Monitor of native compilations started by `tuned-async-native-compile'."
  (tuned-spinner-mode-line-install))

(defun tuned-native-compile--buffer ()
  "The monitor buffer, shown if it is not already visible."
  (let ((buffer (get-buffer-create tuned-native-compile-buffer-name)))
    (with-current-buffer buffer
      (unless (derived-mode-p 'tuned-native-compile-mode)
        (tuned-native-compile-mode)))
    ;; The monitor is not a respected role: it reuses a free window, but
    ;; never the Git status, Dired, tagbar or eshell window.
    (tuned-windows-display-buffer buffer)
    buffer))

(defun tuned-native-compile--append (buffer text)
  "Append the child's output TEXT to BUFFER.
The lines the child uses for its result protocol are not shown."
  (when (buffer-live-p buffer)
    (let ((shown (replace-regexp-in-string "^TUNED-ASYNC-RESULT[^\n]*\n?" "" text)))
      (with-current-buffer buffer
        (let ((inhibit-read-only t)
              (at-end (= (point) (point-max))))
          (save-excursion
            (goto-char (point-max))
            (insert shown))
          (when at-end (goto-char (point-max))))))))

(defun tuned-native-compile--child-tail (log)
  "The last few non-empty lines of LOG, the child's output, or nil.
A child that dies before it reports a result leaves its error here."
  (when log
    (let ((lines (seq-remove (lambda (line) (string-empty-p (string-trim line)))
                             (split-string log "\n"))))
      (when lines
        (string-join (last lines 6) "\n")))))

(defun tuned-native-compile--finish (buffer name process &optional start)
  "Stop the spinner in BUFFER and report the result of compiling NAME.
START is the position in BUFFER where this compilation's output begins."
  (let ((result (tuned-async-evaluate-result process))
        (log (and start (buffer-live-p buffer)
                  (with-current-buffer buffer
                    (buffer-substring-no-properties start (point-max))))))
    (when (buffer-live-p buffer)
      (with-current-buffer buffer
        (let ((inhibit-read-only t))
          (goto-char (point-max))
          (if (eq (car-safe result) :ok)
              (progn
                (tuned-spinner-mode-line-stop (format "compiled %s" name))
                (insert (format "\nCompiled %s\n-> %s\n" name (cadr result))))
            (tuned-spinner-mode-line-stop (format "native compile of %s failed" name))
            (insert (format "\nFailed: %s\n"
                            (or (cadr result)
                                (tuned-native-compile--child-tail log)
                                "no result from the child Emacs")))
            (message "Native compile of %s failed; see %s" name
                     tuned-native-compile-buffer-name)))))))

(defun tuned-native-compile--label (name)
  "The spinner label for NAME, with how many other files wait behind it."
  (let ((waiting (1- (length tuned-native-compile--pending))))
    (if (> waiting 0)
        (format "native-compiling %s (%d waiting)" name waiting)
      (format "native-compiling %s" name))))

(defvar tuned-native-compile--tasks nil
  "Dashboard tasks of the requests still waiting, as (FILE . TASK).
A task is removed when its compilation starts, or when it is cancelled.")

(defun tuned-native-compile--cancel-waiting (file)
  "Drop the waiting request for FILE, so its queued job does nothing."
  (let ((entry (assoc file tuned-native-compile--tasks)))
    (when entry
      (setq tuned-native-compile--tasks
            (assq-delete-all file tuned-native-compile--tasks))
      (setq tuned-native-compile--pending
            (delete file tuned-native-compile--pending))
      (tuned-jobs-finish (cdr entry) 'cancelled))))

(defun tuned-native-compile--run (file args)
  "Start the child that compiles FILE with ARGS; the queue runs one at a time.
Return the child process, which the queue waits for, or nil when the
request was cancelled while it waited."
  (let ((entry (assoc file tuned-native-compile--tasks)))
    (if (null entry)
        nil
      (setq tuned-native-compile--tasks
            (assq-delete-all file tuned-native-compile--tasks))
      (tuned-native-compile--start-task (cdr entry) file args))))

(defun tuned-native-compile--start-task (task file args)
  "Start the child that compiles FILE for TASK, which waited in the queue."
  (let* ((name (tuned-native-compile--short-name file))
         (buffer (tuned-native-compile--buffer))
         (start (with-current-buffer buffer (point-max)))
         (process (tuned-async-native-compile--start file args nil)))
    (with-current-buffer buffer
      (let ((inhibit-read-only t))
        (goto-char (point-max))
        (insert (format "\n--- Native-compiling %s\n%s\n" name file)))
      (tuned-spinner-mode-line-start (tuned-native-compile--label name)))
    (tuned-async-finally process
      (lambda (_p) (setq tuned-native-compile--pending
                         (delete file tuned-native-compile--pending))))
    (thread-first
      process
      (tuned-async-own buffer)
      (tuned-async-on-output
       (lambda (_process chunk)
         (tuned-native-compile--append buffer chunk)))
      (tuned-async-on-exit
       (lambda (proc)
         ;; The child's result line is delivered on a timer, which may run
         ;; after this exit handler; finish on the next turn so it is seen.
         (run-at-time 0 nil #'tuned-native-compile--finish
                      buffer name proc start))))
    (tuned-jobs-adopt task process buffer
                      (lambda () (tuned-async-interrupt process)))
    process))

(defun tuned-native-compile--short-name (file)
  "The feature name of FILE, without its directory and .el or .el.gz suffix."
  (file-name-nondirectory (file-name-sans-extension
                           (file-name-sans-extension file))))

(defun tuned-native-compile-request (file args)
  "Queue the native compilation of FILE with ARGS.
Return a status line: whether the request started at once, waits behind
the file being compiled, or was already queued or running.  It is
returned, not printed, so an evaluation shows it once.  The child
process runs when the queue reaches this request."
  (let* ((short (tuned-native-compile--short-name file))
         (ahead tuned-native-compile--pending)
         (status
          (cond
           ((member file ahead)
            (format "busy: %s is already queued or running" short))
           (ahead
            (format "busy compiling %s; %s waits behind %d other request(s)"
                    (tuned-native-compile--short-name (car ahead)) short
                    (length ahead)))
           (t (format "compiling %s" short)))))
    (unless (member file ahead)
      (setq tuned-native-compile--pending (append ahead (list file)))
      (push (cons file
                  (tuned-jobs-register
                   :kind 'task
                   :resource 'child-emacs
                   :status 'queued
                   :label (format "Native-compile %s" short)
                   :cancel (lambda () (tuned-native-compile--cancel-waiting file))))
            tuned-native-compile--tasks)
      (tuned-async-queue-push
       tuned-native-compile--queue-key
       (tuned-async-job (lambda () (tuned-native-compile--run file args)))))
    status))

;;; ============================================================
;;; The public entry point
;;; ============================================================
;; `tuned-async-native-compile' lives here, beside the queue it feeds, so that
;; the dependency points one way: tuned-native-compile needs
;; tuned-async-evaluate, and the evaluator does not need the queue.

(defun tuned-native-compile--source-of (library)
  "The source file behind LIBRARY, a path from `locate-library'.
Returns the .el next to it, or the .el.gz Emacs ships for its own libraries;
nil when neither exists."
  (let ((base (replace-regexp-in-string
               "\\.\\(elc\\|el\\(\\.gz\\)?\\)\\'" "" library)))
    (cl-some (lambda (ext)
               (let ((file (concat base ext)))
                 (and (file-exists-p file) file)))
             '(".el" ".el.gz"))))

(defun tuned-async-native-compile--start (file args callback)
  "Start the child that native-compiles FILE with ARGS; return its process.
CALLBACK, when non-nil, is called once with the process when it ends."
  ;; With :profile, the child starts from that profile, as a normal start
  ;; does, so the file's requires and package macros resolve.
  (let ((profile (plist-get args :profile)))
    ;; The child must write its .eln where this Emacs looks for it, so the
    ;; child takes this Emacs's `native-comp-eln-load-path' (set after its
    ;; init, which may change it).
    (apply #'tuned-async-evaluate
           (list 'progn
                 (list 'setq 'native-comp-eln-load-path
                       (list 'quote native-comp-eln-load-path))
                 (list 'native-compile file))
           callback
           (append (and profile (list :init-directory profile)) args))))

;;;###autoload
(defun tuned-async-native-compile (file &optional callback &rest args)
  "Compile FILE with `native-compile' in a fresh child Emacs.
FILE is a source file, or a feature symbol such as `consult', which is
resolved with `locate-library' to its source (.el or .el.gz).  A symbol is
compiled with this Emacs's profile, so that package macros resolve.
ARGS may give `:load-path', a list of directories the child needs to
read FILE's dependencies, and `:profile', a profile folder whose
early-init and init the child loads first.  The profile is needed for
files that require other parts of the configuration or use package
macros.  CALLBACK, when given, is called once with
the process, as `tuned-async-evaluate' does; `tuned-async-evaluate-result'
then holds (:ok ELN-PATH) or (:error MESSAGE).  Without CALLBACK, the
compilation is queued and shown in the monitor buffer `*tuned-native-compile*':
one child at a time, a file queued once, and a spinner for the running one.
Then the return value is a status line, such as
`busy compiling X; Y waits behind 1 other request(s)'.

Without native compilation this signals a `user-error' and starts
nothing, so CALLBACK is never called with anything but a process.
Check `native-comp-available-p' first when that is possible."
  (unless (and (fboundp 'native-comp-available-p)
               (native-comp-available-p))
    (user-error "tuned-async-native-compile: native compilation is not available"))
  (when (symbolp file)
    (let* ((library (or (locate-library (symbol-name file))
                        ;; Loaded by path, not through `load-path' (such as
                        ;; user config): find the file in `load-history'.
                        (cl-find-if
                         (lambda (f)
                           (string-match-p
                            (format "/%s\\.el\\(c\\|\\.gz\\)?\\'"
                                    (regexp-quote (symbol-name file)))
                            f))
                         (delq nil (mapcar #'car load-history)))))
           (source (and library (tuned-native-compile--source-of library))))
      (unless source
        (user-error "tuned-async-native-compile: no source file for `%s'" file))
      (setq file source)
      (unless (plist-get args :profile)
        (setq args (plist-put args :profile user-emacs-directory)))))
  (if callback
      (tuned-async-native-compile--start file args callback)
    ;; Without a callback, the compilation goes to the queue and its monitor.
    (tuned-native-compile-request file args)))

(provide 'tuned-native-compile)
;;; tuned-native-compile.el ends here
