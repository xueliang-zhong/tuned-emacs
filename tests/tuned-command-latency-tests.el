;;; tuned-command-latency-tests.el --- every tuned-* command answers within 20 ms -*- lexical-binding: t; -*-

;; Run with the profile loaded, so every tuned-* command is defined (the
;; autoloads alone name only some of them):
;;   emacs --batch --init-directory ~/.emacs-profiles/tuned-emacs \
;;     -l ~/.emacs-profiles/tuned-emacs/early-init.el \
;;     -l ~/.emacs-profiles/tuned-emacs/init.el \
;;     -l tests/tuned-command-latency-tests.el \
;;     -f ert-run-tests-batch-and-exit
;;
;; Each child process gives one sample; the budget applies to the median of
;; the children (tests/tuned-latency-kit.el).  This suite runs on Linux and
;; macOS only.  Windows is not held to the
;; budget: its numbers are not checked, and the test is skipped there.
;;
;; The reachable set is every interactive `tuned-*' command that M-x offers
;; in this Emacs, found at run time.  Each one is called once, in a sandbox:
;; a fresh Git repository is the `default-directory' and its file is the
;; current buffer, and every prompt returns an empty answer or "no".  The
;; budget is the time from the call to the return of `redisplay', so a
;; command that starts a child process is measured by what it does on the
;; main thread, not by the child's run time.
;;
;; Before each command, the idle work of the key listing is done, as Emacs
;; does between a user's commands (`tuned-key-bindings--prebuild').  The clock
;; then counts what the user waits for after that: a feature a command loads
;; on demand still counts, as it is not prepared while idle.  Commands that
;; would restart Emacs, delete a file, open a web page or reach the network
;; are listed in `tuned-command-latency-skipped' with the reason.

;;; Code:

(require 'ert)
(require 'cl-lib)
(require 'seq)
(require 'tuned-git-test-kit)

(defconst tuned-command-latency-exempt
  '((tuned-eshell . "the first call loads eshell and its modules, about 100 ms; the idle
preload that hid this was removed on purpose, as it stuttered while idle.  The
unused modules are already left out (`tuned-eshell-unused-modules').  Its time is
still measured and logged.")
    (tuned-dired . "the first call loads dired, about 30 ms; the idle preload that hid
this was removed on purpose, as it stuttered while idle.  Its time is still
measured and logged.")
    (tuned-sk-insert-snippet . "the first call loads yasnippet and the snippets of the current
mode, about 100 ms on the Linux CI runner; the library alone is over the
budget, and nothing prepares it while idle.  Its time is still measured and
logged.")
    (tuned-gpu-metal-mode . "the first call loads Emacs's own cc-mode, about 110 ms, as the
first C++ file does; the mode itself takes about 5 ms.  Its time is still
measured and logged."))
  "Commands measured and logged but not held to the budget, each with the reason.
The reason is a decision, not a bug to fix silently: change it on purpose.")

(defconst tuned-command-latency-skipped
  '((tuned-sk-restart-emacs . "restarts Emacs")
    (tuned-sk-delete-this-file . "deletes the visited file")
    (tuned-perf-trace-browse . "opens a web page in the browser")
    (tuned-perf-trace-show-folder . "creates and opens a folder of the user's traces")
    (tuned-perf-trace-start . "starts a recorder that writes trace files")
    (tuned-package-install . "installs a package from the network")
    (tuned-languages-install-grammars . "installs grammars from the network")
    (tuned-git-status-push . "pushes to a remote")
    (tuned-git-status-push-elsewhere . "pushes to a remote")
    (tuned-git-status-push-to-pushremote . "pushes to a remote")
    (tuned-git-status-push-to-upstream . "pushes to a remote")
    (tuned-git-status-pull . "pulls from a remote")
    (tuned-git-status-pull-from-pushremote . "pulls from a remote")
    (tuned-git-status-pull-from-upstream . "pulls from a remote")
    (tuned-git-status-pull-elsewhere . "pulls from a remote")
    (tuned-git-status-fetch . "fetches from a remote"))
  "Commands not called by this test, each with the reason, as an alist.
Every entry must still name a defined command, so a rename shows up here.")

(defun tuned-command-latency--commands ()
  "Return every interactive `tuned-*' command, sorted by name."
  (let (commands)
    (mapatoms (lambda (symbol)
                (when (and (string-prefix-p "tuned-" (symbol-name symbol))
                           (fboundp symbol)
                           (commandp symbol))
                  (push symbol commands))))
    (sort commands (lambda (a b) (string< (symbol-name a) (symbol-name b))))))

(defmacro tuned-command-latency--without-input (&rest body)
  "Run BODY with every prompt answered at once, so no command waits.
Text prompts answer \"\", yes-or-no prompts answer no, and key reads quit."
  (declare (indent 0) (debug t))
  `(cl-letf (((symbol-function 'read-from-minibuffer) (lambda (&rest _) ""))
             ((symbol-function 'read-string) (lambda (&rest _) ""))
             ((symbol-function 'completing-read) (lambda (&rest _) ""))
             ((symbol-function 'read-file-name)
              (lambda (&rest _) default-directory))
             ((symbol-function 'read-directory-name)
              (lambda (&rest _) default-directory))
             ((symbol-function 'read-number) (lambda (&rest _) 0))
             ((symbol-function 'read-multiple-choice)
              (lambda (_prompt choices &rest _) (car choices)))
             ((symbol-function 'y-or-n-p) (lambda (&rest _) nil))
             ((symbol-function 'yes-or-no-p) (lambda (&rest _) nil))
             ((symbol-function 'read-char-choice) (lambda (&rest _) (signal 'quit nil)))
             ((symbol-function 'read-key) (lambda (&rest _) (signal 'quit nil)))
             ((symbol-function 'read-char) (lambda (&rest _) (signal 'quit nil)))
             ((symbol-function 'read-event) (lambda (&rest _) (signal 'quit nil))))
     ,@body))

(defun tuned-command-latency--idle ()
  "Do the idle work that runs between commands, outside any timing.
The heavy features are loaded and the key listing builds its candidates
here, so a user's call after the idle moment is timed, not the loading."
  (when (require 'tuned-idle-preload nil t)
    (tuned-idle-preload-now))
  (when (require 'tuned-key-bindings nil t)
    ;; The idle timer builds these over several ticks; here, all at once.
    (tuned-key-bindings--candidate-alist)))

(defun tuned-command-latency--time-ms (command root)
  "Call COMMAND interactively in a sandbox of ROOT; return milliseconds.
The clock runs from the call to the return of `redisplay'.  An error or a
quit inside the command still counts: the command answered, and what it
answered with is not this test's business."
  (let* ((default-directory (file-name-as-directory root))
         ;; A command may write a trace (tuned-perf-trace-stop): keep it in the
         ;; sandbox, not in the checkout's traces/ folder.
         (tuned-perf-trace-directory (expand-file-name "traces/" root))
         (file (expand-file-name "file-0.txt" root))
         (buffers-before (buffer-list))
         (ms nil))
    (unwind-protect
        (save-window-excursion
          (find-file file)
          (tuned-command-latency--without-input
            (let ((start (float-time)))
              (condition-case nil
                  (call-interactively command)
                ((error quit) nil))
              (redisplay t)
              (setq ms (* 1000.0 (- (float-time) start))))))
      ;; Kill what the command opened, so the next one starts alike.
      (dolist (buffer (buffer-list))
        (unless (memq buffer buffers-before)
          (ignore-errors (kill-buffer buffer)))))
    ms))

(ert-deftest tuned-command-latency-skipped-names-are-commands ()
  "Every skipped command is still a defined command; a rename must update the list."
  (dolist (entry tuned-command-latency-skipped)
    (should (and (fboundp (car entry)) (commandp (car entry))))))

(ert-deftest tuned-command-latency-every-reachable-command-within-budget ()
  "Each interactive tuned-* command answers within the budget, by median.
Each of the child processes gives one first-call sample of every command;
see tests/tuned-latency-kit.el.  The test is skipped unless the profile is
loaded, since the children start from it."
  :tags '(:latency)
  (skip-unless (not (eq system-type 'windows-nt)))
  (skip-unless (file-exists-p (expand-file-name "init.el" user-emacs-directory)))
  (require 'tuned-latency-kit)
  (let* ((medians (tuned-latency-kit-medians
                   (tuned-latency-kit-run-samples
                    "tuned-command-latency-sample.el")))
         (over (seq-remove (lambda (pair)
                             (assq (intern (car pair)) tuned-command-latency-exempt))
                           (tuned-latency-kit-over-budget medians))))
    (tuned-latency-kit-record "commands" medians)
    (should (> (length medians) 0))
    (when over
      (ert-fail
       (format "%d command(s) over the %d ms budget (median of %d runs):\n%s"
               (length over) (tuned-latency-kit-budget)
               (tuned-latency-kit-runs)
               (tuned-latency-kit-report over))))))

(provide 'tuned-command-latency-tests)
;;; tuned-command-latency-tests.el ends here
