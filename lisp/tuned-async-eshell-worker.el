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
;;           (done EPOCH ID DIRECTORY STATUS)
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

(defun tuned-async-eshell-worker--no-input (&rest _)
  "Refuse to prompt."
  (error "This command asks a question; run it where it can be answered"))

(defun tuned-async-eshell-worker--run (buffer directory line)
  "Run LINE in eshell BUFFER from DIRECTORY and return its exit status."
  (with-current-buffer buffer
    (setq default-directory (file-name-as-directory directory))
    (goto-char (point-max))
    (delete-region eshell-last-output-end (point-max))
    (insert line)
    (let (sent)
      (cl-flet ((flush ()
                  (let ((from (max (or sent eshell-last-input-end)
                                   eshell-last-input-end))
                        (to eshell-last-output-start))
                    (when (and to (> to from))
                      (tuned-async-eshell-worker--send
                       `(output ,@tuned-async-eshell-worker--job
                                ,(buffer-substring-no-properties from to)))
                      (setq sent (marker-position to))))))
        (condition-case err
            (progn
              (eshell-send-input)
              ;; Nobody can type to a program here, so end its input at
              ;; once.  A pipeline's stages are fed by eshell itself.
              (unless (string-search "|" line)
                (dolist (entry (bound-and-true-p eshell-process-list))
                  (let ((process (car entry)))
                    (when (process-live-p process)
                      (ignore-errors (process-send-eof process))))))
              (while eshell-foreground-command
                (accept-process-output nil 0.02)
                (flush))
              (flush))
          (error (tuned-async-eshell-worker--send
                  `(output ,@tuned-async-eshell-worker--job
                           ,(concat (error-message-string err) "\n")))
                 (setq eshell-last-command-status 1)))))
    eshell-last-command-status))

(defun tuned-async-eshell-worker-main ()
  "Serve requests until stdin closes."
  (set-language-environment "UTF-8")
  (dolist (function '(y-or-n-p yes-or-no-p read-string read-passwd))
    (advice-add function :override #'tuned-async-eshell-worker--no-input))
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
    (let (names)
      (mapatoms (lambda (symbol)
                  (let ((name (symbol-name symbol)))
                    (when (and (fboundp symbol) (string-prefix-p "eshell/" name))
                      (push (substring name 7) names)))))
      (dolist (alias (bound-and-true-p eshell-command-aliases-list))
        (push (car alias) names))
      (tuned-async-eshell-worker--send `(hello ,names)))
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
           (tuned-async-eshell-worker--send
            `(done ,epoch ,id
                   ,(buffer-local-value 'default-directory buffer)
                   ,status))))
        ;; A parent of another version: stop, so that it says so.
        (_ (kill-emacs 1))))))

(provide 'tuned-async-eshell-worker)
;;; tuned-async-eshell-worker.el ends here
