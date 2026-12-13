;;; tuned-async-eshell-worker.el --- the child that runs eshell -*- lexical-binding: t; -*-

;; Author: Xueliang Zhong
;; Version: 0.1.0
;; Package-Requires: ((emacs "30.1"))

;;; Commentary:
;; `tuned-async-eshell' starts this file in a batch Emacs.  It reads one
;; request per line from stdin and runs it in an eshell buffer.  A request
;; and a reply are both a Lisp list, UTF-8 and base64, so that a line is
;; always a whole message; a reply line starts with `tuned-async-eshell-worker-mark'
;; to set it apart from anything a command prints by itself.
;;
;; Requests: (run EPOCH ID DIRECTORY LINE COMMANDS), COMMANDS being the names
;; the parent runs itself
;; Replies:  (hello NAMES), (output EPOCH ID TEXT), (visit EPOCH ID KIND PATH),
;;           (call EPOCH ID NAME ARGS DIRECTORY),
;;           (env ENVIRONMENT), (done EPOCH ID DIRECTORY STATUS)
;;
;; Nothing here may prompt: a prompt would read the next request from stdin.

;;; Code:

(require 'eshell)
(require 'esh-mode)

(defvar eshell-history-file-name)
(defvar eshell-last-dir-ring-file-name)

(defconst tuned-async-eshell-worker-mark "\002"
  "What starts a reply line.")

(defvar tuned-async-eshell-worker--job nil
  "The (EPOCH ID) being run.")

(defun tuned-async-eshell-worker--send (message)
  "Write MESSAGE, a list, as one reply line."
  (princ (concat tuned-async-eshell-worker-mark
                 (base64-encode-string
                  (encode-coding-string (prin1-to-string message) 'utf-8) t)
                 "\n")))

(defun tuned-async-eshell-worker--visit (kind paths)
  "Ask the parent to open PATHS as KIND."
  (dolist (path paths)
    (tuned-async-eshell-worker--send
     `(visit ,@tuned-async-eshell-worker--job ,kind
             ,(expand-file-name (format "%s" path))))))

(defun tuned-async-eshell-worker--forward (names)
  "Make each of NAMES an eshell command that the parent runs."
  (dolist (name names)
    (defalias (intern (concat "eshell/" name))
      (lambda (&rest args)
        (tuned-async-eshell-worker--send
         `(call ,@tuned-async-eshell-worker--job ,name
                ;; Eshell reads numbers as numbers; the command gets words.
                ,(mapcar (lambda (arg) (format "%s" arg))
                         (flatten-tree args))
                ,default-directory))
        nil))))

(defvar tuned-async-eshell-worker--buffers nil
  "The buffers the running command made or showed, newest first.")

(defun tuned-async-eshell-worker--note-buffer (name &rest _)
  "Remember that the buffer NAME was shown.  A `display-buffer' condition."
  (when-let* ((buffer (get-buffer name)))
    (unless (memq buffer tuned-async-eshell-worker--buffers)
      (push buffer tuned-async-eshell-worker--buffers)))
  nil)

(defun tuned-async-eshell-worker--take-names (text)
  "Remove from TEXT the printed names of buffers, and remember the buffers."
  (replace-regexp-in-string
   "#<buffer \\([^>\n]+\\)>\n?"
   (lambda (match)
     (save-match-data
       (string-match "#<buffer \\([^>\n]+\\)>" match)
       (let ((name (match-string 1 match)))
         (if (not (get-buffer name))
             match
           (tuned-async-eshell-worker--note-buffer name)
           ""))))
   text t t))

(defun tuned-async-eshell-worker--say (text)
  "Send TEXT as output of the running command, when there is any."
  (unless (string-empty-p text)
    (tuned-async-eshell-worker--send
     `(output ,@tuned-async-eshell-worker--job ,text))))

(defun tuned-async-eshell-worker--send-buffers (shell)
  "Send the text of the buffers the command made, other than SHELL.
Whatever a command answers with is seen, as lean/Tuned/AsyncEshellRoute.lean
has it: nobody can look at a window of this Emacs."
  (dolist (buffer (nreverse tuned-async-eshell-worker--buffers))
    (when (and (buffer-live-p buffer)
               (not (eq buffer shell))
               (not (string-prefix-p " " (buffer-name buffer))))
      ;; A search or a compilation is still writing.
      (while (process-live-p (get-buffer-process buffer))
        (accept-process-output (get-buffer-process buffer) 0.05))
      (let ((text (with-current-buffer buffer
                    (save-restriction
                      (widen)
                      (buffer-substring-no-properties (point-min)
                                                      (point-max))))))
        (tuned-async-eshell-worker--say
         (cond ((string-empty-p text) "it opened an empty buffer\n")
               ((string-suffix-p "\n" text) text)
               (t (concat text "\n")))))
      (unless (buffer-file-name buffer)
        (let (kill-buffer-query-functions)
          (kill-buffer buffer)))))
  (setq tuned-async-eshell-worker--buffers nil))

(defun tuned-async-eshell-worker--names ()
  "Return the names eshell runs itself: its built-ins and your aliases."
  (let (names)
    (mapatoms (lambda (symbol)
                (let ((name (symbol-name symbol)))
                  (when (and (fboundp symbol) (string-prefix-p "eshell/" name))
                    (push (substring name 7) names)))))
    (dolist (alias (bound-and-true-p eshell-command-aliases-list))
      (push (car alias) names))
    names))

(defun tuned-async-eshell-worker--no-input (&rest _)
  "Refuse to prompt."
  (error "This command asks a question; run it where it can be answered"))

(defun tuned-async-eshell-worker--note-stage (process)
  "Remember whether another program feeds PROCESS, which eshell just started."
  (when (processp process)
    (process-put process 'tuned-fed
                 (and (memq (bound-and-true-p eshell-in-pipeline-p) '(t last))
                      t))))

(defun tuned-async-eshell-worker--ends-input-p (process)
  "Non-nil when no program feeds PROCESS, so that its input has to be closed.
`endsInput' of lean/Tuned/AsyncEshellScript.lean."
  (not (process-get process 'tuned-fed)))

(defun tuned-async-eshell-worker--run (buffer directory line)
  "Run LINE in eshell BUFFER from DIRECTORY and return its exit status."
  (with-current-buffer buffer
    (setq default-directory (file-name-as-directory directory))
    (goto-char (point-max))
    (delete-region eshell-last-output-end (point-max))
    (insert line)
    (let (sent ended)
      (cl-flet ((end-inputs ()
                  ;; Nobody can type to a program here.  What another
                  ;; program feeds is closed by eshell when that one ends;
                  ;; the rest is closed here.  A line may start programs one
                  ;; after another, so look again each time.
                  (dolist (process (mapcar #'car (bound-and-true-p
                                                  eshell-process-list)))
                    (when (and (process-live-p process)
                               (not (memq process ended))
                               (tuned-async-eshell-worker--ends-input-p process))
                      (push process ended)
                      (ignore-errors (process-send-eof process)))))
                (flush ()
                  (let ((from (max (or sent eshell-last-input-end)
                                   eshell-last-input-end))
                        (to eshell-last-output-start))
                    (when (and to (> to from))
                      (tuned-async-eshell-worker--say
                       (tuned-async-eshell-worker--take-names
                        (buffer-substring-no-properties from to)))
                      (setq sent (marker-position to))))))
        (condition-case err
            (progn
              (eshell-send-input)
              (end-inputs)
              (while eshell-foreground-command
                (accept-process-output nil 0.02)
                (end-inputs)
                (flush))
              (flush))
          (error (tuned-async-eshell-worker--send
                  `(output ,@tuned-async-eshell-worker--job
                           ,(concat (error-message-string err) "\n")))
                 (setq eshell-last-command-status 1)))))
    (tuned-async-eshell-worker--send-buffers buffer)
    eshell-last-command-status))

(defun tuned-async-eshell-worker-main ()
  "Serve requests until stdin closes."
  (set-language-environment "UTF-8")
  (dolist (function '(y-or-n-p yes-or-no-p read-string read-passwd))
    (advice-add function :override #'tuned-async-eshell-worker--no-input))
  ;; The hook runs while eshell still knows the stage of the pipeline.
  (add-hook 'eshell-exec-hook #'tuned-async-eshell-worker--note-stage)
  ;; Every buffer shown goes through `display-buffer', to be noticed.
  (setq switch-to-buffer-obey-display-actions t)
  (push '(tuned-async-eshell-worker--note-buffer) display-buffer-alist)
  ;; No pager waits for a key nobody can press: as for the parent's programs.
  (setenv "TERM" "dumb")
  (setenv "PAGER" "cat")
  (setenv "GIT_PAGER" "cat")
  ;; The history and the directory list belong to the parent.
  (setq eshell-history-file-name nil
        eshell-last-dir-ring-file-name nil)
  (let ((inhibit-message t)
        (buffer (save-window-excursion (eshell t) (current-buffer)))
        request)
    (defalias 'eshell/find-file
      (lambda (&rest files) (tuned-async-eshell-worker--visit 'file files)))
    (defalias 'eshell/dired
      (lambda (&rest files)
        (tuned-async-eshell-worker--visit 'directory (or files '(".")))))
    (tuned-async-eshell-worker--send `(hello ,(tuned-async-eshell-worker--names)))
    (while (setq request (ignore-errors (read-from-minibuffer "")))
      (pcase (car (read-from-string
                   (decode-coding-string (base64-decode-string request) 'utf-8)))
        (`(run ,epoch ,id ,directory ,line ,commands)
         (setq tuned-async-eshell-worker--job (list epoch id))
         (tuned-async-eshell-worker--forward commands)
         (let ((status (condition-case err
                           (tuned-async-eshell-worker--run buffer directory line)
                         (error (tuned-async-eshell-worker--send
                                 `(output ,epoch ,id
                                          ,(concat (error-message-string err) "\n")))
                                1))))
           ;; An `alias' just made or removed decides where the next
           ;; line goes, so the names come before the end.
           (tuned-async-eshell-worker--send
            `(hello ,(tuned-async-eshell-worker--names)))
           ;; What `export' set, for the parent's own programs.
           (tuned-async-eshell-worker--send
            `(env ,(seq-remove
                    (lambda (entry) (string-prefix-p "TUNED_WORKER=" entry))
                    (buffer-local-value 'process-environment buffer))))
           (tuned-async-eshell-worker--send
            `(done ,epoch ,id
                   ,(buffer-local-value 'default-directory buffer)
                   ,status))))
        ;; A parent of another version: stop, so that it says so.
        (_ (kill-emacs 1))))))

(provide 'tuned-async-eshell-worker)
;;; tuned-async-eshell-worker.el ends here
