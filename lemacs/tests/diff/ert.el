;;; ert.el --- Run the tests loaded so far and print one line for each  -*- lexical-binding: t -*-
(require 'ert)
(let* ((ours (boundp '%ert-tests))
       (tests (if ours (mapcar #'car (symbol-value '%ert-tests)) (mapcar #'ert-test-name (ert-select-tests t t)))))
  (dolist (name (sort tests #'string<))
    (let ((r (condition-case e
                 (progn (with-temp-buffer (funcall (if ours (nth 1 (assq name (symbol-value '%ert-tests))) (ert-test-body (ert-get-test name))))) '(pass))
               (ert-test-skipped '(skip)) (quit '(quit)) (error (list 'fail e)))))
      (princ (format "%s %s %s\n" (car r) name (if (cdr r) (let ((print-length 8)) (substring (format "%S" (cadr r)) 0 (min 160 (length (format "%S" (cadr r)))))) ""))))))
