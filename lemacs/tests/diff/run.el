;;; run.el --- Print the value of every form of a file  -*- lexical-binding: t -*-
(require 'cl-lib) (require 'subr-x) (require 'seq) (require 'map) (require 'json) (require 'url-util nil t)
(let ((file (car command-line-args-left)) (case-fold-search t))
  (setq command-line-args-left nil)
  (with-temp-buffer
    (insert-file-contents file)
    (goto-char (point-min))
    (let (form)
      (while (setq form (condition-case nil (list (read (current-buffer))) (end-of-file nil)))
        (let ((line (line-number-at-pos)) (print-escape-newlines nil))
          (princ (format "%d: %s\n" line
                         (condition-case e (with-temp-buffer (prin1-to-string (eval (car form) t)))
                           (error (format "ERROR %S" e))))))))))
