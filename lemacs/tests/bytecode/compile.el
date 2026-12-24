;;; compile.el --- Compile the forms of a file one by one  -*- lexical-binding: t -*-
;; emacs -Q --batch -l compile.el FILE prints one #[...] for every form, a function without arguments.
(require 'cl-lib) (require 'subr-x) (require 'seq) (require 'map) (require 'json) (require 'bytecomp) (require 'url-util nil t)
(setq coding-system-for-write (quote utf-8-emacs-unix) byte-compile-warnings nil native-comp-jit-compilation nil)
(let ((file (car command-line-args-left)) (case-fold-search t) (form nil) (byte-compile-verbose nil))
  (setq command-line-args-left nil)
  (with-temp-buffer
    (insert-file-contents file)
    (while (setq form (condition-case nil (list (read (current-buffer))) (end-of-file nil)))
      (let* ((line (line-number-at-pos)) (print-escape-nonascii t) (print-circle t)
             (f (let ((inhibit-message t)) (condition-case e (byte-compile `(lambda () ,(car form))) (error e)))))
        ;; Definitions have to be there for the forms after them.
        (condition-case nil (if (memq (car-safe (car form)) '(defmacro defun cl-defun cl-defmacro cl-defstruct cl-defgeneric cl-defmethod defclass defvar progn define-minor-mode)) (with-temp-buffer (eval (car form) t))) (error nil))
        (if (byte-code-function-p f) (princ (format "%d %S\n" line f)))))))
