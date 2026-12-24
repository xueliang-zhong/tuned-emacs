;;; run.el --- Call the functions that compile.el printed  -*- lexical-binding: t -*-
(require 'cl-lib) (require 'subr-x) (require 'seq) (require 'map) (require 'json) (require 'url-util nil t)
(let ((file (car command-line-args-left)) (case-fold-search t) (line nil))
  (setq command-line-args-left nil)
  (with-temp-buffer
    (let ((coding-system-for-read (quote utf-8-emacs-unix))) (insert-file-contents file))
    (while (setq line (condition-case nil (read (current-buffer)) (end-of-file nil)))
      (let ((f (condition-case e (read (current-buffer)) (error (goto-char (line-end-position)) e))) (print-escape-newlines nil))
        (princ (format "%d: %s\n" line (condition-case e (with-temp-buffer (prin1-to-string (funcall f))) (error (format "ERROR %S" e)))))))))
