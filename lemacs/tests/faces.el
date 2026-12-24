;;; faces.el --- Print the faces of a file  -*- lexical-binding: t -*-
;; Arguments: a file and its mode.  Macros are colored, so both programs need to know the same ones.
(dolist (f '(ert subr-x cl-lib seq map pcase let-alist)) (require f nil t))
(let ((file (pop command-line-args-left)) (mode (intern (pop command-line-args-left))))
  (setq command-line-args-left nil)
  (with-temp-buffer
    (insert-file-contents file)
    (funcall mode)
    (font-lock-ensure)
    (let ((p (point-min)) (n nil))
      (while (< p (point-max))
        (setq n (next-single-property-change p 'face nil (point-max)))
        (let ((v (get-text-property p 'face)))
          (if v (princ (format "%d-%d %S %S\n" p n v (buffer-substring-no-properties p (min n (+ p 30)))))))
        (setq p n)))))
