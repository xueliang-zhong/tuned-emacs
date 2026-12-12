;;; fingerprint.el --- fingerprint Lisp definitions for the Lean manifest -*- lexical-binding: t; -*-

;; A fingerprint answers "did anyone look at this definition after it last
;; changed?", not "does the model match?".  It is computed from the `read`
;; form with the docstring removed, plus the `:deps` named in the manifest.
;; Comments are ignored by `read`; docstrings are stripped here.  The hash is
;; SHA-256 over the sorted "name\nprinted-form\n" pairs, so a change in a
;; dependency changes the root's fingerprint too.
;;
;; Check:  emacs -Q --batch -l lean/fingerprint.el \
;;           --eval '(tuned-fingerprint-check "lean/model-manifest.el")'
;; Update: replace `check' with `update' (a maintainer action; CI only checks).

;;; Code:

(require 'seq)
(require 'subr-x)

(defun tuned-fingerprint--read-forms (file)
  "Return the definition forms in FILE as (NAME . FORM) pairs."
  (with-temp-buffer
    (insert-file-contents file)
    (goto-char (point-min))
    (let (forms)
      (condition-case nil
          (while t
            (let ((form (read (current-buffer))))
              (when (and (consp form)
                         (memq (car form)
                               '(defun defmacro defconst defvar defcustom)))
                (push (cons (nth 1 form) form) forms))))
        (end-of-file nil))
      (nreverse forms))))

(defun tuned-fingerprint--table (directory)
  "Return a hash table of definitions found in DIRECTORY."
  (let ((table (make-hash-table :test #'eq)))
    (dolist (file (directory-files directory t "\\`tuned-.*\\.el\\'"))
      (dolist (pair (tuned-fingerprint--read-forms file))
        (puthash (car pair) (cdr pair) table)))
    table))

(defun tuned-fingerprint--strip-doc (form)
  "Return FORM without its docstring, if it has one."
  (if (and (memq (car form) '(defun defmacro defconst defvar defcustom))
           (stringp (nth 3 form)))
      (append (seq-take form 3) (seq-drop form 4))
    form))

(defun tuned-fingerprint--canonical (table name)
  "Return the printed definition of NAME from TABLE."
  (let ((form (gethash name table)))
    (unless form
      (error "No definition found for %s" name))
    (prin1-to-string (tuned-fingerprint--strip-doc form))))

(defun tuned-fingerprint--hash (table names)
  "Return the SHA-256 fingerprint of NAMES in TABLE."
  (let* ((names (sort (delete-dups (copy-sequence names)) #'string<))
         (text (mapconcat (lambda (name)
                            (format "%s\n%s\n"
                                    name (tuned-fingerprint--canonical table name)))
                          names "")))
    (secure-hash 'sha256 text)))

(defun tuned-fingerprint--manifest (file)
  "Return the manifest entries in FILE."
  (with-temp-buffer
    (insert-file-contents file)
    (read (current-buffer))))

(defun tuned-fingerprint--names (entry)
  "Return the root and dependency names of ENTRY as symbols."
  (cons (intern (plist-get entry :lisp))
        (mapcar #'intern (plist-get entry :deps))))

(defun tuned-fingerprint--directory (manifest-file)
  "Return the Lisp directory for MANIFEST-FILE."
  (expand-file-name "../lisp"
                    (file-name-directory (expand-file-name manifest-file))))

(defun tuned-fingerprint-check (manifest-file)
  "Check every fingerprint in MANIFEST-FILE.  Exit non-zero on a mismatch."
  (let* ((table (tuned-fingerprint--table (tuned-fingerprint--directory manifest-file)))
         (entries (tuned-fingerprint--manifest manifest-file))
         (failures nil))
    (dolist (entry entries)
      (let* ((name (plist-get entry :lisp))
             (want (plist-get entry :fingerprint))
             (got (tuned-fingerprint--hash table (tuned-fingerprint--names entry))))
        (unless (equal want got)
          (push (list name want got) failures))))
    (if failures
        (progn
          (dolist (failure failures)
            (princ (format "fingerprint mismatch: %s\n  manifest: %s\n  current:  %s\n"
                           (nth 0 failure) (nth 1 failure) (nth 2 failure))))
          (kill-emacs 1))
      (princ (format "fingerprints ok (%d entries)\n" (length entries))))))

(defun tuned-fingerprint-update (manifest-file)
  "Rewrite the fingerprints in MANIFEST-FILE from the current Lisp."
  (let* ((directory (tuned-fingerprint--directory manifest-file))
         (table (tuned-fingerprint--table directory))
         (entries (tuned-fingerprint--manifest manifest-file)))
    (dolist (entry entries)
      (plist-put entry :fingerprint
                 (tuned-fingerprint--hash table (tuned-fingerprint--names entry))))
    (with-temp-file manifest-file
      (insert ";;; model-manifest.el --- Lisp-to-Lean model manifest -*- lexical-binding: t; -*-\n")
      (insert ";; Generated/checked by lean/fingerprint.el.  :level is diff, spec or trusted.\n")
      (insert ";; The fingerprint covers the root and :deps, without docstrings.\n\n")
      (pp entries (current-buffer)))
    (princ (format "updated %d fingerprints in %s\n"
                   (length entries) manifest-file))))

(provide 'fingerprint)
;;; fingerprint.el ends here
