;;; tuned-perf-probes.el --- package probes for tuned-perf-trace -*- lexical-binding: t; -*-

;; Author: Xueliang Zhong
;; Version: 0.1.0
;; Package-Requires: ((emacs "30.1") (tuned-perf-trace "0.1.0"))
;; Keywords: tools, profiling

;;; Commentary:
;; Probes for packages outside Emacs core: tuned-async, ivy,
;; tuned-completion, tuned-git-gutter and pyim.  The recorder loads this file when a recording starts, so the core works
;; without it, and a package that loads during a recording installs its probe
;; at that moment.  The ring, JSON output and built-in probes stay in
;; tuned-perf-trace.el.

;;; Code:

(require 'cl-lib)
(require 'tuned-perf-trace)

(declare-function tuned-async-finally "tuned-async" (proc fn))
(declare-function tuned-async-status "tuned-async" (proc))
(declare-function tuned-async-exit-code "tuned-async" (proc))
(declare-function tuned-async-output "tuned-async" (proc))

;;; ============================================================
;;; tuned-async jobs
;;; ============================================================

;; Advised on `tuned-async-start', the one place every job starts, so jobs made
;; directly (package installs, native compiles) are recorded too.  The end is
;; recorded by a finally handler on the process, which runs however the job ends.

(defun tuned-perf--async-name (command args)
  "Return a display name for a job started with COMMAND and ARGS."
  (let ((name (plist-get args :name)))
    (or (and name (format "%s" name))
        (and (consp command) (car command)
             (file-name-nondirectory (car command)))
        "tuned-async")))

(defun tuned-perf--async-around (original command &rest args)
  "Record the job that `tuned-async-start' starts for COMMAND and ARGS.
ORIGINAL is `tuned-async-start'.  Returns the process it returns."
  (if (or (not tuned-perf--recording) tuned-perf--inside)
      (apply original command args)
    (let* ((id (format "tuned-async-%d" (cl-incf tuned-perf--async-counter)))
           (name (tuned-perf--async-name command args))
           (process (apply original command args)))
      (when (processp process)
        (tuned-perf--record "b" name "tuned-async" (tuned-perf--elapsed)
                             nil 3 nil id)
        (push (cons id (list :name name)) tuned-perf--async-open)
        (tuned-async-finally process
                          (lambda (proc)
                            (tuned-perf--async-finish id proc))))
      process)))

(defun tuned-perf--async-finish (id process)
  "Close the asynchronous event ID for PROCESS, which has ended.
Records its status, exit code and output size."
  (let ((entry (assoc id tuned-perf--async-open)))
    (when entry
      (setq tuned-perf--async-open
            (assq-delete-all id tuned-perf--async-open))
      (when tuned-perf--recording
        (tuned-perf--record
         "e" (plist-get (cdr entry) :name) "tuned-async"
         (tuned-perf--elapsed) nil 3
         (list :status (format "%s" (tuned-async-status process))
               :exit (tuned-async-exit-code process)
               :bytes (string-bytes (or (tuned-async-output process) "")))
         id)))))

;; Minibuffer completion (ivy, and counsel and swiper lists shown through it) does
;; not go through `completion-at-point', so it is timed on `ivy--set-candidates'
;; (filtering and sorting on each change of input) and `ivy--exhibit' (drawing).
(tuned-perf-define-span-advice tuned-perf--ivy-set-candidates-around
  ivy--set-candidates (x) (funcall original x)
  "completion" 9 "ivy--set-candidates"
  (list :candidates (if (boundp 'ivy--length) ivy--length 0))
  nil "It filters and sorts the candidates on each change of input.")

(tuned-perf-define-span-advice tuned-perf--ivy-exhibit-around
  ivy--exhibit () (funcall original)
  "completion" 9 "ivy--exhibit" nil nil
  "It draws the candidate list and the prompt.")

(defun tuned-perf--install-ivy ()
  "Advise `ivy--set-candidates' and `ivy--exhibit' when ivy is loaded."
  (when (fboundp 'ivy--set-candidates)
    (advice-add 'ivy--set-candidates :around #'tuned-perf--ivy-set-candidates-around)
    (push (lambda ()
            (advice-remove 'ivy--set-candidates
                           #'tuned-perf--ivy-set-candidates-around))
          tuned-perf--installed))
  (when (fboundp 'ivy--exhibit)
    (advice-add 'ivy--exhibit :around #'tuned-perf--ivy-exhibit-around)
    (push (lambda ()
            (advice-remove 'ivy--exhibit #'tuned-perf--ivy-exhibit-around))
          tuned-perf--installed)))

;;; ============================================================
;;; Completion menu (tuned-completion)
;;; ============================================================

;; `tuned-completion' is this layer's own Vim-like menu.  Its candidate scan
;; is bounded, but completion still touches input latency: the idle timer
;; opens the preview, `post-self-insert-hook' maintains it, posframe draws it,
;; and C-n/TAB rewrite the word.  These spans make each part visible on the
;; same completion track as the ivy lists.  No text is recorded, only
;; counts and lengths.

(defvar tuned-completion--session)
(defvar tuned-completion--timer)
(defvar tuned-completion-renderer)

(declare-function tuned-completion--posframe-p "tuned-completion" ())

(defun tuned-perf--completion-session-args ()
  "Describe the open completion session for a trace event."
  (let ((session tuned-completion--session))
    (list :session (and session t)
          :preview (and session (plist-get session :preview) t)
          :index (and session (plist-get session :index))
          :candidates (and session
                           (length (plist-get session :candidates))))))

(defun tuned-perf--completion-scan-around (original prefix limit window)
  "Record the bounded candidate scan in `tuned-completion--scan'."
  (if (or (not tuned-perf--recording) tuned-perf--inside)
      (funcall original prefix limit window)
    (let ((start (tuned-perf--elapsed))
          result)
      (unwind-protect
          (setq result (funcall original prefix limit window))
        (tuned-perf--record
         "X" "completion scan" "completion" start
         (- (tuned-perf--elapsed) start) 9
         (list :prefix-length (length prefix)
               :limit limit
               :window (if window window "whole")
               :candidates (length result))))
      result)))

(defun tuned-perf--completion-show-around (original)
  "Record the menu draw in `tuned-completion--show'."
  (if (or (not tuned-perf--recording) tuned-perf--inside)
      (funcall original)
    (let ((start (tuned-perf--elapsed)))
      (unwind-protect
          (funcall original)
        (tuned-perf--record
         "X" "completion menu" "completion" start
         (- (tuned-perf--elapsed) start) 9
         (append (tuned-perf--completion-session-args)
                 (list :renderer
                       (cond
                        ((not (fboundp 'tuned-completion--posframe-p))
                         (if (boundp 'tuned-completion-renderer)
                             (format "%s" tuned-completion-renderer)
                           "unknown"))
                        ((tuned-completion--posframe-p) "posframe")
                        (t "overlay")))))))))

(defun tuned-perf--completion-input-around (original)
  "Record the per-keystroke `tuned-completion--post-self-insert' hook."
  (if (or (not tuned-perf--recording) tuned-perf--inside)
      (funcall original)
    (let ((start (tuned-perf--elapsed)))
      (unwind-protect
          (funcall original)
        (tuned-perf--record
         "X" "completion input" "completion" start
         (- (tuned-perf--elapsed) start) 9
         (append (tuned-perf--completion-session-args)
                 (list :timer (and (boundp 'tuned-completion--timer)
                                   tuned-completion--timer
                                   t))))))))

(defun tuned-perf--completion-refilter-around (original)
  "Record the in-memory filtering in `tuned-completion--refilter'."
  (if (or (not tuned-perf--recording) tuned-perf--inside)
      (funcall original)
    (let* ((session tuned-completion--session)
           (before (and session (length (plist-get session :candidates))))
           (start (tuned-perf--elapsed)))
      (unwind-protect
          (funcall original)
        (tuned-perf--record
         "X" "completion refilter" "completion" start
         (- (tuned-perf--elapsed) start) 9
         (append (tuned-perf--completion-session-args)
                 (list :before before)))))))

(defun tuned-perf--completion-insert-around (original)
  "Record candidate insertion in `tuned-completion--insert-current'."
  (if (or (not tuned-perf--recording) tuned-perf--inside)
      (funcall original)
    (let* ((session tuned-completion--session)
           (candidate (and session
                           (nth (plist-get session :index)
                                (plist-get session :candidates))))
           (start (tuned-perf--elapsed)))
      (unwind-protect
          (funcall original)
        (tuned-perf--record
         "X" "completion insert" "completion" start
         (- (tuned-perf--elapsed) start) 9
         (append (tuned-perf--completion-session-args)
                 (list :chars (and candidate (length candidate)))))))))

(defun tuned-perf--completion-auto-around (original)
  "Record the idle callback in `tuned-completion--auto-show'."
  (if (or (not tuned-perf--recording) tuned-perf--inside)
      (funcall original)
    (let ((start (tuned-perf--elapsed)))
      (unwind-protect
          (funcall original)
        (tuned-perf--record
         "X" "completion auto" "completion" start
         (- (tuned-perf--elapsed) start) 9
         (tuned-perf--completion-session-args))))))

(defun tuned-perf--completion-install ()
  "Advise `tuned-completion' when it is loaded."
  (let ((pairs '((tuned-completion--scan
                  . tuned-perf--completion-scan-around)
                 (tuned-completion--show
                  . tuned-perf--completion-show-around)
                 (tuned-completion--post-self-insert
                  . tuned-perf--completion-input-around)
                 (tuned-completion--refilter
                  . tuned-perf--completion-refilter-around)
                 (tuned-completion--insert-current
                  . tuned-perf--completion-insert-around)
                 (tuned-completion--auto-show
                  . tuned-perf--completion-auto-around))))
    (dolist (pair pairs)
      (when (fboundp (car pair))
        (advice-add (car pair) :around (cdr pair))))
    (push (lambda ()
            (dolist (pair pairs)
              (when (fboundp (car pair))
                (advice-remove (car pair) (cdr pair)))))
          tuned-perf--installed)))

(tuned-perf-define-probe tuned-completion 'completion
  #'tuned-perf--completion-install)

;;; ============================================================
;;; The change signs (tuned-git-gutter)
;;; ============================================================

;; The git-gutter track answers "is it slow?" twice over.  A span for each
;; stage says where Emacs was busy, with `:slow' set, and a mark named
;; "gutter SLOW ..." added, when the stage took longer than a frame.  And
;; "gutter wait" runs from the moment a buffer is noted to the moment its
;; signs are drawn: what the user waits for, the idle delay and git included,
;; though Emacs is free for most of it.  See lean/Tuned/GitGutter.lean.

(defvar tuned-git-gutter--pending)
(defvar tuned-git-gutter--asked)
(defvar tuned-git-gutter--base)
(defvar tuned-git-gutter--overlays)
(defvar tuned-perf-trace-record-names)
(defvar tuned-perf-trace-frame-budget)

(defconst tuned-perf--gutter-tid 14
  "The track of the change signs.")

(defvar tuned-perf--gutter-waits nil
  "Alist of (BUFFER . ID) for the buffers whose signs are still to be drawn.")

(defun tuned-perf--gutter-buffer-args (buffer)
  "Describe BUFFER for a gutter event."
  (append (list :chars (buffer-size buffer))
          (when tuned-perf-trace-record-names
            (list :buffer (buffer-name buffer)))))

(defun tuned-perf--gutter-span (name thunk args-function)
  "Call THUNK, record it as a span NAME and return its value.
ARGS-FUNCTION gets that value and returns the span's arguments.  A span
longer than `tuned-perf-trace-frame-budget' is marked slow."
  (if (or (not tuned-perf--recording) tuned-perf--inside)
      (funcall thunk)
    (let ((start (tuned-perf--elapsed))
          (slice (tuned-perf--main-push name (list :kind "span")))
          value)
      (setq tuned-perf--frame-echo nil)
      (unwind-protect
          (setq value (funcall thunk))
        (let* ((duration (- (tuned-perf--elapsed) start))
               (ms (/ duration 1000.0))
               (slow (> ms (* 1000 tuned-perf-trace-frame-budget)))
               (args (append (list :ms ms :slow (if slow t :false))
                             (funcall args-function value))))
          (tuned-perf--main-close slice name args)
          (tuned-perf--record "X" name "git-gutter" start duration
                              tuned-perf--gutter-tid args)
          (when slow
            (tuned-perf--record "i" (format "gutter SLOW: %s %.1f ms" name ms)
                                "git-gutter" start nil
                                tuned-perf--gutter-tid args))))
      value)))

(defun tuned-perf--gutter-open (buffer)
  "Note that BUFFER's signs are now to be drawn, unless that is noted."
  (when (and tuned-perf--recording (not (assq buffer tuned-perf--gutter-waits)))
    (let ((id (format "gutter-%d" (cl-incf tuned-perf--async-counter))))
      (push (cons buffer id) tuned-perf--gutter-waits)
      (tuned-perf--record
       "b" "gutter wait" "git-gutter" (tuned-perf--elapsed) nil
       tuned-perf--gutter-tid
       (append (list :after (if (and (buffer-live-p buffer)
                                     (buffer-local-value
                                      'tuned-git-gutter--base buffer))
                                "edit" "open"))
               (and (buffer-live-p buffer)
                    (tuned-perf--gutter-buffer-args buffer)))
       id))))

(defun tuned-perf--gutter-close (buffer)
  "End the wait for BUFFER's signs, if there is one."
  (when-let* ((wait (assq buffer tuned-perf--gutter-waits)))
    (setq tuned-perf--gutter-waits (delq wait tuned-perf--gutter-waits))
    (when tuned-perf--recording
      (tuned-perf--record
       "e" "gutter wait" "git-gutter" (tuned-perf--elapsed) nil
       tuned-perf--gutter-tid
       (and (buffer-live-p buffer)
            (list :signs (length (buffer-local-value
                                  'tuned-git-gutter--overlays buffer))))
       (cdr wait)))))

(defun tuned-perf--gutter-schedule-after (&optional buffer)
  "Start the wait for BUFFER, default the current one."
  (tuned-perf--gutter-open (or buffer (current-buffer))))

(defun tuned-perf--gutter-run-around (original)
  "End the waits that `tuned-git-gutter--run', ORIGINAL, settles.
A buffer it asked git about waits on, for the reply."
  (let ((buffers tuned-git-gutter--pending))
    (prog1 (funcall original)
      (dolist (buffer buffers)
        (unless (and (buffer-live-p buffer)
                     (buffer-local-value 'tuned-git-gutter--asked buffer))
          (tuned-perf--gutter-close buffer))))))

(defun tuned-perf--gutter-receive-around (original &rest args)
  "Record ORIGINAL, `tuned-git-gutter--receive', on ARGS; end the wait."
  (let ((buffer (current-buffer)))
    (prog1 (tuned-perf--gutter-span
            "gutter receive"
            (lambda () (apply original args))
            (lambda (_)
              (append (list :bytes (length (nth 1 args)) :exit (nth 2 args))
                      (tuned-perf--gutter-buffer-args buffer))))
      (tuned-perf--gutter-close buffer))))

(defun tuned-perf--gutter-check-around (original)
  "Record ORIGINAL, `tuned-git-gutter--check': the stat of the index."
  (tuned-perf--gutter-span
   "gutter check" original
   (lambda (_) (tuned-perf--gutter-buffer-args (current-buffer)))))

(defun tuned-perf--gutter-request-around (original &rest args)
  "Record ORIGINAL, `tuned-git-gutter--request', on ARGS: starting git."
  (tuned-perf--gutter-span
   "gutter spawn git" (lambda () (apply original args)) #'ignore))

(defun tuned-perf--gutter-update-around (original)
  "Record ORIGINAL, `tuned-git-gutter-update'."
  (tuned-perf--gutter-span
   "gutter update" original
   (lambda (_)
     (append (list :signs (length tuned-git-gutter--overlays))
             (tuned-perf--gutter-buffer-args (current-buffer))))))

(defun tuned-perf--gutter-diff-around (original &rest args)
  "Record ORIGINAL, `tuned-git-gutter--diff', on ARGS."
  (tuned-perf--gutter-span
   "gutter diff" (lambda () (apply original args))
   (lambda (hunks) (list :hunks (length hunks)))))

(defun tuned-perf--gutter-draw-around (original signs)
  "Record ORIGINAL, `tuned-git-gutter--draw', on SIGNS."
  (tuned-perf--gutter-span
   "gutter draw" (lambda () (funcall original signs))
   (lambda (_) (list :signs (length signs)))))

(defconst tuned-perf--gutter-advice
  '((tuned-git-gutter--schedule :after tuned-perf--gutter-schedule-after)
    (tuned-git-gutter--run :around tuned-perf--gutter-run-around)
    (tuned-git-gutter--receive :around tuned-perf--gutter-receive-around)
    (tuned-git-gutter--check :around tuned-perf--gutter-check-around)
    (tuned-git-gutter--request :around tuned-perf--gutter-request-around)
    (tuned-git-gutter-update :around tuned-perf--gutter-update-around)
    (tuned-git-gutter--diff :around tuned-perf--gutter-diff-around)
    (tuned-git-gutter--draw :around tuned-perf--gutter-draw-around))
  "What the gutter probe advises.")

(defun tuned-perf--install-gutter ()
  "Advise `tuned-git-gutter'."
  (setq tuned-perf--gutter-waits nil)
  (pcase-dolist (`(,function ,how ,advice) tuned-perf--gutter-advice)
    (advice-add function how advice))
  (push (lambda ()
          (setq tuned-perf--gutter-waits nil)
          (pcase-dolist (`(,function ,_ ,advice) tuned-perf--gutter-advice)
            (advice-remove function advice)))
        tuned-perf--installed))

(tuned-perf-define-probe tuned-git-gutter 'git-gutter
                         #'tuned-perf--install-gutter)

;;; ============================================================
;;; Chinese input (pyim)
;;; ============================================================

;; pyim runs in Lisp.  A composition enters `pyim-input-method', which reads
;; further keys until the text is committed; each key rebuilds the candidate
;; list (`pyim-process-run') and redraws the popup (`pyim-page--refresh'), and
;; the commit inserts the text (`pyim-select-word').  These spans fill the gap
;; the command track cannot see: the keys are read inside the input method, so
;; no command runs until the text is inserted.
;; Only durations and candidate counts are recorded, never the pinyin or text.

(tuned-perf-define-span-advice tuned-perf--pyim-input-around
  pyim-input-method (&rest args) (apply original args)
  "input" 11 "pyim-input-method"
  (append (list :mode (symbol-name major-mode))
          (when tuned-perf-trace-record-names
            (list :buffer (buffer-name))))
  nil "It covers a whole composition, from the first key to the commit.")

(tuned-perf-define-span-advice tuned-perf--pyim-run-around
  pyim-process-run (&rest args) (apply original args)
  "input" 11 "pyim-process-run"
  (list :candidates (if (boundp 'pyim-process--candidates)
                        (length pyim-process--candidates)
                      0))
  nil "The candidate count is the size of the list pyim just built.")

(tuned-perf-define-span-advice tuned-perf--pyim-refresh-around
  pyim-page--refresh (&rest args) (apply original args)
  "input" 11 "pyim-page--refresh"
  nil nil "It measures the popup redraw.")

(tuned-perf-define-span-advice tuned-perf--pyim-select-around
  pyim-select-word (&rest args) (apply original args)
  "input" 11 "pyim-select-word"
  nil nil "Its duration covers inserting the text and the after-change hooks.")

(defun tuned-perf--install-input ()
  "Advise pyim's entry points.  Loads pyim when it is installed."
  (when (require 'pyim nil t)
    (dolist (pair '((pyim-input-method . tuned-perf--pyim-input-around)
                    (pyim-process-run . tuned-perf--pyim-run-around)
                    (pyim-page--refresh . tuned-perf--pyim-refresh-around)
                    (pyim-select-word . tuned-perf--pyim-select-around)))
      (let ((function (car pair))
            (advice (cdr pair)))
        (when (fboundp function)
          (advice-add function :around advice)
          (push (lambda () (advice-remove function advice))
                tuned-perf--installed))))))

(defun tuned-perf--install-async ()
  "Advise `tuned-async-start' when tuned-async is loaded."
  (when (fboundp 'tuned-async-start)
    (advice-add 'tuned-async-start :around #'tuned-perf--async-around)
    (push (lambda ()
            (advice-remove 'tuned-async-start #'tuned-perf--async-around))
          tuned-perf--installed)))


(tuned-perf-define-probe tuned-async 'tuned-async #'tuned-perf--install-async)
(tuned-perf-define-probe ivy 'completion #'tuned-perf--install-ivy)
;; The installer loads pyim itself, as before, so a recording made before pyim
;; was first used still covers typing Chinese.
(tuned-perf-define-probe emacs 'input #'tuned-perf--install-input)

(provide 'tuned-perf-probes)
;;; tuned-perf-probes.el ends here
