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

(defconst tuned-fingerprint--definition-heads
  '(defun defmacro defsubst cl-defun cl-defmacro cl-defsubst
    defconst defvar defcustom)
  "Definition forms the fingerprint covers.
A `defsubst' or `cl-defun' is inlined or called like any other definition,
so it is a dependency the model has to pin.")

(defun tuned-fingerprint--read-forms (file)
  "Return the definition forms in FILE as (NAME . FORM) pairs."
  (with-temp-buffer
    (insert-file-contents file)
    (goto-char (point-min))
    (let (forms)
      (condition-case nil
          (while t
            (let ((form (read (current-buffer))))
              ;; A bare `(defvar NAME)' only declares the variable for the
              ;; compiler; the real definition (often a `defcustom' or
              ;; `define-minor-mode') comes later.
              (when (and (consp form)
                         (memq (car form) tuned-fingerprint--definition-heads)
                         (not (and (eq (car form) 'defvar)
                                   (= (length form) 2))))
                (push (cons (nth 1 form) form) forms))))
        (end-of-file nil))
      (nreverse forms))))

(defun tuned-fingerprint--kind (form)
  "Return `function' or `variable' for the definition FORM."
  (if (memq (car form)
            '(defun defmacro defsubst cl-defun cl-defmacro cl-defsubst))
      'function
    'variable))

(defconst tuned-fingerprint--config-files
  '("../configs/xueliang-commands.el" "../configs/config.el"
    "../configs/xueliang-config.el" "../configs/xueliang-editing.el"
    "../configs/xueliang-input.el")
  "The files outside lisp/ whose definitions a model pins, relative to it.")

(defun tuned-fingerprint--table (directory)
  "Return a hash table of definitions found in DIRECTORY.
Each value is an alist of (KIND . FORM).  Signal an error on a duplicate
definition of the same kind: silently keeping the last one would make the
fingerprint depend on file order.  A function and a variable may share a
name, as `tuned-version' does."
  (let ((table (make-hash-table :test #'eq)))
    (dolist (file (append
                   (directory-files directory t "\\`tuned-.*\\.el\\'")
                   (mapcar (lambda (name) (expand-file-name name directory))
                           tuned-fingerprint--config-files)))
      (dolist (pair (tuned-fingerprint--read-forms file))
        (let* ((name (car pair))
               (form (cdr pair))
               (kind (tuned-fingerprint--kind form))
               (forms (gethash name table)))
          (when (assq kind forms)
            (error "Duplicate %s definition of %s (again in %s)"
                   kind name file))
          (puthash name (cons (cons kind form) forms) table))))
    table))

(defun tuned-fingerprint--strip-doc (form)
  "Return FORM without its docstring, if it has one."
  (if (and (memq (car form) tuned-fingerprint--definition-heads)
           (stringp (nth 3 form)))
      (append (seq-take form 3) (seq-drop form 4))
    form))

(defun tuned-fingerprint--form (table name)
  "Return the single definition of NAME in TABLE."
  (let ((forms (gethash name table)))
    (unless forms
      (error "No definition found for %s" name))
    (when (cdr forms)
      (error "Ambiguous definition of %s: both a function and a variable" name))
    (cdar forms)))

(defun tuned-fingerprint--canonical (table name)
  "Return the printed definition of NAME from TABLE."
  (prin1-to-string (tuned-fingerprint--strip-doc
                    (tuned-fingerprint--form table name))))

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
         (entries (seq-remove (lambda (entry)
                                (equal (plist-get entry :level) "tel"))
                              (tuned-fingerprint--manifest manifest-file)))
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
      (unless (equal (plist-get entry :level) "tel")
        (plist-put entry :fingerprint
                   (tuned-fingerprint--hash table (tuned-fingerprint--names entry)))))
    (with-temp-file manifest-file
      (insert ";;; model-manifest.el --- Lisp-to-Lean model manifest -*- lexical-binding: t; -*-\n")
      (insert ";; Generated/checked by lean/fingerprint.el.  :level is diff, spec, trusted or tel.\n")
      (insert ";; The fingerprint covers the root and :deps, without docstrings.\n")
      (insert ";; :spec names the audited statements in Tuned/Spec.lean and axioms.txt.\n\n")
      (pp entries (current-buffer)))
    (princ (format "updated %d fingerprints in %s\n"
                   (length entries) manifest-file))))

(provide 'fingerprint)
;;; fingerprint.el ends here
