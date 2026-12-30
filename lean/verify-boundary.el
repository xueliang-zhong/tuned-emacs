;;; verify-boundary.el --- check the model/ERT boundary list -*- lexical-binding: t; -*-

;; Run:  emacs -Q --batch -l lean/verify-boundary.el \
;;         --eval '(tuned-boundary-check "lean/model-boundary.el")'

;;; Code:

(require 'cl-lib)
(require 'subr-x)

(defun tuned-boundary--fail (fmt &rest args)
  "Print FMT and ARGS and exit non-zero."
  (princ (apply #'format fmt args))
  (princ "\n")
  (kill-emacs 1))

(defun tuned-boundary-check (boundary-file)
  "Check BOUNDARY-FILE entries against the source and the model manifest."
  (let* ((root (expand-file-name ".." (file-name-directory (expand-file-name boundary-file))))
         (manifest-file (expand-file-name "lean/model-manifest.el" root))
         (boundary
          (progn
            (load-file (expand-file-name boundary-file))
            (symbol-value 'tuned-model-boundary)))
         (manifest
          (with-temp-buffer
            (insert-file-contents manifest-file)
            (read (current-buffer))))
         (sources (make-hash-table :test #'equal)))
    (dolist (entry boundary)
      (let* ((fn (car entry)) (props (cdr entry))
             (file (plist-get props :file))
             (kind (plist-get props :kind)) (note (plist-get props :note)))
        (unless (and (symbolp fn) (stringp file) (stringp note))
          (tuned-boundary--fail "bad boundary entry: %S" entry))
        (unless (memq kind '(model tel ui integration))
          (tuned-boundary--fail "%s: bad :kind %S" fn kind))
        (let ((path (expand-file-name file root)))
          (unless (file-exists-p path)
            (tuned-boundary--fail "%s: no source file %s" fn file))
          (let ((text (or (gethash path sources)
                          (puthash path (with-temp-buffer
                                          (insert-file-contents path)
                                          (buffer-string))
                                   sources))))
            (unless (string-match-p
                     (concat "^(defun[ \t\n]+" (regexp-quote (symbol-name fn))
                             "[ \t\n]")
                     text)
              (tuned-boundary--fail "%s is not defined in %s" fn file))))
        (let ((entry (cl-find fn manifest :test #'equal
                              :key (lambda (e) (plist-get e :lisp)))))
          (cond
           ((eq kind 'model)
            (unless (and entry (not (equal (plist-get entry :level) "tel")))
              (tuned-boundary--fail "%s: model kind needs a diff/spec manifest entry" fn)))
           ((eq kind 'tel)
            (unless (and entry (equal (plist-get entry :level) "tel"))
              (tuned-boundary--fail "%s: tel kind needs a tel manifest entry" fn)))
           ((and entry (not (member (plist-get entry :level) '("tel"))))
            (tuned-boundary--fail "%s is marked %s but has a model entry" fn kind))))))
    (princ (format "boundary ok (%d functions)\n" (length boundary)))))

(provide 'verify-boundary)
;;; verify-boundary.el ends here
