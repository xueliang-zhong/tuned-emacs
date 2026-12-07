;;; tuned-native-compile.el --- queue and monitor native and byte compilations -*- lexical-binding: t; -*-

;;; Commentary:

;; `tuned-async-native-compile' and `tuned-async-byte-compile' called without a
;; callback come here.  Both kinds of request go into one queue, so only one
;; child Emacs runs at a time, however fast the requests come.  A file that is
;; already queued or running is not queued again.  The monitor buffer
;; `*tuned-async-compile*' shows each job in turn, and its mode line has a
;; spinner for the job that is running.  Each job is also a task in
;; `*Tuned Jobs*'.
;;
;; Byte compilation writes the .elc beside its source, so it needs that folder
;; to be writable.  A read-only source, such as one in Emacs's own install
;; folder, is refused before anything is queued.

;;; Code:

(require 'tuned-help) ; the ? key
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

(defvar tuned-native-compile-buffer-name "*tuned-async-compile*"
  "Name of the buffer that shows the progress of native and byte compilations.")

(defvar tuned-native-compile--queue-key 'tuned-native-compile
  "The queue key of compilations; one child runs at a time for it.")

(defvar tuned-native-compile--pending nil
  "Files queued or running, oldest first.  A file is removed when its child ends.")

(defconst tuned-native-compile--kinds
  '((native :title "Native-compiling" :verb "native-compiling"
            :noun "Native-compile" :word "Native compile")
    (byte :title "Byte-compiling" :verb "byte-compiling"
          :noun "Byte-compile" :word "Byte compile"))
  "The wording of each kind of compilation, as plists.
TITLE starts the monitor's entry, VERB is the spinner label, NOUN names the
dashboard task, and WORD starts the messages.")

(defun tuned-native-compile--kind-prop (kind prop)
  "Return PROP of compilation KIND, `native' or `byte'."
  (plist-get (alist-get kind tuned-native-compile--kinds) prop))

(define-derived-mode tuned-native-compile-mode special-mode "Native-Compile"
  "Monitor of compilations started by `tuned-async-native-compile' and
`tuned-async-byte-compile'."
  (tuned-spinner-mode-line-install))
(tuned-help-bind tuned-native-compile-mode-map)

(tuned-help-define-menu tuned-native-compile-mode
  ("Move"
   ("<" "Go to the beginning" beginning-of-buffer)
   (">" "Go to the end" end-of-buffer)))

(defun tuned-native-compile--buffer ()
  "The monitor buffer, created if needed.  It is not shown: a job that
starts only writes to it.  See `tuned-native-compile--show'."
  (let ((buffer (get-buffer-create tuned-native-compile-buffer-name)))
    (with-current-buffer buffer
      (unless (derived-mode-p 'tuned-native-compile-mode)
        (tuned-native-compile-mode)))
    buffer))

(declare-function tuned-panel-pin "tuned-panel" (buffer role label))
(declare-function tuned-panel-show "tuned-panel" (buffer &optional select))
(defvar tuned-panel-mode)

(defun tuned-native-compile--show ()
  "Show the monitor buffer in a free window, unless it is already visible.
With `tuned-panel-mode' on, the monitor is a tab of the panel instead.
Called when a batch of compilations starts, and when one fails.  Within a
batch the monitor is not opened again for each file, so a window the user
closed stays closed until the next batch."
  (let ((buffer (tuned-native-compile--buffer)))
    (unless (get-buffer-window buffer t)
      (if (bound-and-true-p tuned-panel-mode)
          (tuned-panel-show (tuned-panel-pin buffer 'async-compile "Compile"))
        ;; The monitor is not a respected role: it reuses a free window, but
        ;; never the Git status, Dired, tagbar or eshell window.
        (tuned-windows-display-buffer buffer)))))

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

(defun tuned-native-compile--loaded-p (source)
  "Non-nil when the .el file SOURCE was loaded in this Emacs."
  (let ((base (file-name-sans-extension source)))
    (cl-some (lambda (entry)
               (and (stringp (car entry))
                    (string= (file-name-sans-extension (car entry)) base)))
             load-history)))

(defun tuned-native-compile--reload (elc)
  "Load the new ELC here when its source was already loaded in this Emacs.
The running session then uses the compiled code at once, not after a restart.
A source this session never loaded is left alone: its .elc is used the next
time something requires it.  Return non-nil when ELC was loaded."
  (let ((source (string-remove-suffix "c" elc)))
    (when (tuned-native-compile--loaded-p source)
      (condition-case err
          ;; Loading runs the file's top-level forms, which may switch buffers:
          ;; keep the caller's, so its report is not written somewhere else.
          (save-current-buffer (load elc nil 'nomessage) t)
        (error
         (message "Could not load %s: %s" elc (error-message-string err))
         nil)))))

(defun tuned-native-compile--finish (buffer name process &optional start kind)
  "Stop the spinner in BUFFER and report the result of compiling NAME.
START is the position in BUFFER where this compilation's output begins.
KIND is `native' or `byte'."
  (let* ((result (tuned-async-evaluate-result process))
         (word (tuned-native-compile--kind-prop kind :word))
         (log (and start (buffer-live-p buffer)
                   (with-current-buffer buffer
                     (buffer-substring-no-properties start (point-max)))))
         ;; The load happens before the monitor is entered, so its effects on
         ;; the current buffer cannot reach the report.
         (reloaded (and (eq (car-safe result) :ok) (eq kind 'byte)
                        (tuned-native-compile--reload (cadr result)))))
    (when (buffer-live-p buffer)
      (with-current-buffer buffer
        (let ((inhibit-read-only t))
          (goto-char (point-max))
          (if (eq (car-safe result) :ok)
              (progn
                (tuned-spinner-mode-line-stop (format "compiled %s" name))
                (insert (format "\nCompiled %s\n-> %s\n" name (cadr result)))
                (when reloaded
                  (insert "Loaded it in this Emacs\n")))
            (tuned-spinner-mode-line-stop
             (format "%s of %s failed" (downcase word) name))
            (insert (format "\nFailed: %s\n"
                            (or (cadr result)
                                (tuned-native-compile--child-tail log)
                                "no result from the child Emacs")))
            (tuned-native-compile--show)
            (message "%s of %s failed; see %s" word name
                     tuned-native-compile-buffer-name)))))))

(defun tuned-native-compile--label (name kind)
  "The spinner label for compiling NAME as KIND, with how many others wait."
  (let ((waiting (1- (length tuned-native-compile--pending)))
        (verb (tuned-native-compile--kind-prop kind :verb)))
    (if (> waiting 0)
        (format "%s %s (%d waiting)" verb name waiting)
      (format "%s %s" verb name))))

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

(defun tuned-native-compile--run (file args kind)
  "Start the child that compiles FILE with ARGS as KIND.
The queue runs one child at a time.  Return the child process, which the
queue waits for, or nil when the
request was cancelled while it waited."
  (let ((entry (assoc file tuned-native-compile--tasks)))
    (if (null entry)
        nil
      (setq tuned-native-compile--tasks
            (assq-delete-all file tuned-native-compile--tasks))
      (tuned-native-compile--start-task (cdr entry) file args kind))))

(defun tuned-native-compile--start-task (task file args kind)
  "Start the child that compiles FILE as KIND for TASK, which waited in the queue."
  (let* ((name (tuned-native-compile--short-name file))
         (buffer (tuned-native-compile--buffer))
         (start (with-current-buffer buffer (point-max)))
         (process (tuned-native-compile--start-process file args kind nil)))
    (with-current-buffer buffer
      (let ((inhibit-read-only t))
        (goto-char (point-max))
        (insert (format "\n--- %s %s\n%s\n"
                        (tuned-native-compile--kind-prop kind :title) name file)))
      (tuned-spinner-mode-line-start (tuned-native-compile--label name kind)))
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
                      buffer name proc start kind))))
    (tuned-jobs-adopt task process buffer
                      (lambda () (tuned-async-interrupt process)))
    process))

(defun tuned-native-compile--short-name (file)
  "The feature name of FILE, without its directory and .el or .el.gz suffix."
  (file-name-nondirectory (file-name-sans-extension
                           (file-name-sans-extension file))))

(defun tuned-native-compile-request (file args &optional kind)
  "Queue the compilation of FILE with ARGS as KIND.
KIND is `native' (the default) or `byte'.
Return a status line: whether the request started at once, waits behind
the file being compiled, or was already queued or running.  It is
returned, not printed, so an evaluation shows it once.  The child
process runs when the queue reaches this request."
  (let* ((kind (or kind 'native))
         (short (tuned-native-compile--short-name file))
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
      ;; A batch starts when the queue was empty: show the monitor once for
      ;; the batch, not once per file, so a long run does not keep opening it.
      (unless ahead (tuned-native-compile--show))
      (setq tuned-native-compile--pending (append ahead (list file)))
      (push (cons file
                  (tuned-jobs-register
                   :kind 'task
                   :resource 'child-emacs
                   :status 'queued
                   :label (format "%s %s"
                                  (tuned-native-compile--kind-prop kind :noun)
                                  short)
                   :cancel (lambda () (tuned-native-compile--cancel-waiting file))))
            tuned-native-compile--tasks)
      (tuned-async-queue-push
       tuned-native-compile--queue-key
       (tuned-async-job (lambda () (tuned-native-compile--run file args kind)))))
    status))

;;; ============================================================
;;; The public entry points
;;; ============================================================
;; The entry points live here, beside the queue they feed, so that the
;; dependency points one way: tuned-native-compile needs tuned-async-evaluate,
;; and the evaluator does not need the queue.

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

(defun tuned-native-compile--resolve (file args)
  "Return (SOURCE . ARGS) for FILE, a path or a feature symbol, with ARGS.
A symbol is resolved to its source file.  Then ARGS gain this profile,
unless they already name one, so the compiled file's macros resolve."
  (if (not (symbolp file))
      (cons file args)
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
        (user-error "tuned-native-compile: no source file for `%s'" file))
      (cons source
            (if (plist-get args :profile)
                args
              (plist-put args :profile user-emacs-directory))))))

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

(defun tuned-async-byte-compile--start (file args callback)
  "Start the child that byte-compiles FILE with ARGS; return its process.
The child returns the .elc path, beside FILE, as its result.  CALLBACK,
when non-nil, is called once with the process when it ends."
  (let ((profile (plist-get args :profile))
        (elc (concat file "c")))
    (apply #'tuned-async-evaluate
           (list 'progn
                 '(require 'bytecomp)
                 (list 'or (list 'byte-compile-file file)
                       (list 'error "byte-compile-file failed for %s" file))
                 (list 'quote elc))
           callback
           (append (and profile (list :init-directory profile)) args))))

(defun tuned-native-compile--start-process (file args kind callback)
  "Start the child that compiles FILE with ARGS as KIND; return its process."
  (if (eq kind 'byte)
      (tuned-async-byte-compile--start file args callback)
    (tuned-async-native-compile--start file args callback)))

;;;###autoload
(defun tuned-async-native-compile (file &optional callback &rest args)
  "Compile FILE with `native-compile' in a fresh child Emacs.
FILE is a source file, or a feature symbol such as `ivy', which is
resolved with `locate-library' to its source (.el or .el.gz).  A symbol is
compiled with this Emacs's profile, so that package macros resolve.
ARGS may give `:load-path', a list of directories the child needs to
read FILE's dependencies, and `:profile', a profile folder whose
early-init and init the child loads first.  The profile is needed for
files that require other parts of the configuration or use package
macros.  CALLBACK, when given, is called once with
the process, as `tuned-async-evaluate' does; `tuned-async-evaluate-result'
then holds (:ok ELN-PATH) or (:error MESSAGE).  Without CALLBACK, the
compilation is queued and shown in the monitor buffer `*tuned-async-compile*':
one child at a time, a file queued once, and a spinner for the running one.
Then the return value is a status line, such as
`busy compiling X; Y waits behind 1 other request(s)'.

Without native compilation this signals a `user-error' and starts
nothing, so CALLBACK is never called with anything but a process.
Check `native-comp-available-p' first when that is possible."
  (unless (and (fboundp 'native-comp-available-p)
               (native-comp-available-p))
    (user-error "tuned-async-native-compile: native compilation is not available"))
  (let ((resolved (tuned-native-compile--resolve file args)))
    (setq file (car resolved)
          args (cdr resolved))
    (if callback
        (tuned-async-native-compile--start file args callback)
      ;; Without a callback, the compilation goes to the queue and its monitor.
      (tuned-native-compile-request file args 'native))))

;;;###autoload
(defun tuned-async-byte-compile (file &optional callback &rest args)
  "Byte-compile FILE with `byte-compile-file' in a fresh child Emacs.
FILE is an .el source file, or a feature symbol resolved as
`tuned-async-native-compile' resolves it.  ARGS and CALLBACK are as there:
CALLBACK is called once with the process, and `tuned-async-evaluate-result'
then holds (:ok ELC-PATH) or (:error MESSAGE).  Without CALLBACK the
compilation is queued with the native compilations, in the same monitor.

The .elc is written beside FILE, so its folder must be writable: a
read-only source signals a `user-error' before anything is queued.  This
works on every Emacs, with or without native compilation."
  (let ((resolved (tuned-native-compile--resolve file args)))
    (setq file (car resolved)
          args (cdr resolved))
    (unless (string-suffix-p ".el" file)
      (user-error "tuned-async-byte-compile: %s is not an .el source" file))
    (unless (file-writable-p (concat file "c"))
      (user-error "tuned-async-byte-compile: cannot write %s" (concat file "c")))
    (if callback
        (tuned-async-byte-compile--start file args callback)
      (tuned-native-compile-request file args 'byte))))

(provide 'tuned-native-compile)
;;; tuned-native-compile.el ends here
