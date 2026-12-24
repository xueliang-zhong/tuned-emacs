;;; forms.el --- Read every form of the files given and print it back  -*- lexical-binding: t -*-
;; Prints one checksum per form, or the form itself with FULL=1, and what a few functions make of it.
(let ((full (getenv "FULL")) (files command-line-args-left) (print-circle nil))
  (setq command-line-args-left nil)
  (dolist (file files)
    (with-temp-buffer
      (insert-file-contents file)
      (goto-char (point-min))
      (let ((n 0) form)
        (while (setq form (condition-case nil (list (read (current-buffer))) (end-of-file nil)))
          (setq n (1+ n))
          (let* ((s (prin1-to-string (car form))) (sum 0))
            (dotimes (i (length s)) (setq sum (logand (+ (* sum 31) (aref s i)) 1152921504606846975)))
            (princ (format "%s:%d:%d %d %x%s %S %S\n" (file-name-nondirectory file) n (line-number-at-pos) (length s) sum
                           (if full (concat " " s) "")
                           (equal (car form) (car (read-from-string s)))
                           (length (flatten-tree (car form)))))))))))
