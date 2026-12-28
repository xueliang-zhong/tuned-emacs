;;; verify-manifest.el --- check the Lisp-to-Lean manifest -*- lexical-binding: t; -*-

;; The manifest is the link between a Lisp definition, its Lean model and the
;; audited statements.  This check keeps the three lists honest:
;;
;;   * every entry has the required keys and a valid level;
;;   * the `:spec' names, Tuned/Spec.lean and axioms.txt are the same set;
;;   * every Lean name named by the manifest exists (a generated #check file).
;;
;; Run:  emacs -Q --batch -l lean/verify-manifest.el \
;;         --eval '(tuned-manifest-check "lean/model-manifest.el")'

;;; Code:

(require 'cl-lib)
(require 'seq)
(require 'subr-x)

(defconst tuned-manifest--levels '("diff" "spec" "trusted" "tel")
  "The levels an entry may declare.")

(defun tuned-manifest--fail (format-string &rest args)
  "Print a failure and exit non-zero."
  (princ (apply #'format format-string args))
  (princ "\n")
  (kill-emacs 1))

(defun tuned-manifest--entries (file)
  "Return the manifest entries in FILE."
  (with-temp-buffer
    (insert-file-contents file)
    (let ((entries (read (current-buffer))))
      (unless (and (listp entries) (cl-every #'listp entries))
        (tuned-manifest--fail "%s: not a list of entries" file))
      entries)))

(defun tuned-manifest--duplicates (items)
  "Return the items in ITEMS that occur more than once, in first-seen order."
  (let ((seen nil)
        (dups nil))
    (dolist (item items)
      (if (member item seen)
          (unless (member item dups) (push item dups))
        (push item seen)))
    (nreverse dups)))

(defun tuned-manifest--require (entry key file)
  "Signal a failure when ENTRY lacks KEY; return its value."
  (unless (plist-member entry key)
    (tuned-manifest--fail "%s: %s has no %s"
                          file (plist-get entry :lisp) key))
  (plist-get entry key))

(defun tuned-manifest--validate-entry (entry file)
  "Check the shape of ENTRY and return its `:spec' list."
  (let ((lisp (tuned-manifest--require entry :lisp file))
        (level (tuned-manifest--require entry :level file)))
    (unless (and (stringp lisp) (not (string-empty-p lisp)))
      (tuned-manifest--fail "%s: bad :lisp %S" file lisp))
    (unless (member level tuned-manifest--levels)
      (tuned-manifest--fail "%s: %s has level %S (want %s)"
                            file lisp level
                            (string-join tuned-manifest--levels ", ")))
    (if (equal level "tel")
        ;; A proof in the .el file needs no model, spec, fingerprint or
        ;; differential test: the theorem is about the code that runs.
        nil
      (let ((deps (tuned-manifest--require entry :deps file))
            (spec (tuned-manifest--require entry :spec file)))
        (dolist (key '(:lean :theorem :fingerprint))
          (tuned-manifest--require entry key file))
        (unless (and (listp deps) (cl-every #'stringp deps))
          (tuned-manifest--fail "%s: %s has bad :deps %S" file lisp deps))
        (unless (member lisp deps)
          (tuned-manifest--fail "%s: %s does not list itself in :deps"
                                file lisp))
        (unless (and (listp spec) spec (cl-every #'stringp spec))
          (tuned-manifest--fail "%s: %s has bad :spec %S" file lisp spec))
        spec))))

(defun tuned-manifest--lines (file)
  "Return the non-comment, non-empty lines of FILE, trimmed."
  (with-temp-buffer
    (insert-file-contents file)
    (seq-filter (lambda (line)
                  (let ((line (string-trim line)))
                    (and (not (string-empty-p line))
                         (not (string-prefix-p "#" line)))))
                (split-string (buffer-string) "\n" t))))

(defun tuned-manifest--spec-theorems (file)
  "Return the theorem names declared in FILE under Tuned.Spec."
  (with-temp-buffer
    (insert-file-contents file)
    (goto-char (point-min))
    (let (names)
      (while (re-search-forward
              "^[ \t]*\\(?:private[ \t]+\\)?theorem[ \t]+\\([^ \t(]+\\)"
              nil t)
        (push (concat "Tuned.Spec." (match-string 1)) names))
      (nreverse names))))

(defun tuned-manifest--compare (file expected actual)
  "Fail unless EXPECTED and ACTUAL are the same set; name the bad members."
  (let ((missing (seq-difference expected actual))
        (extra (seq-difference actual expected)))
    (when missing
      (tuned-manifest--fail "%s: missing from the manifest: %s"
                            file (string-join missing ", ")))
    (when extra
      (tuned-manifest--fail "%s: not in the manifest: %s"
                            file (string-join extra ", ")))))

(defun tuned-manifest--check-names (directory names)
  "Run `#check' on NAMES in the Lean project at DIRECTORY."
  (let ((source (make-temp-file "tuned-manifest" nil ".lean")))
    (unwind-protect
        (progn
          (with-temp-file source
            (insert "import Tuned\n\n")
            (dolist (name (sort (delete-dups (copy-sequence names)) #'string<))
              (insert (format "#check %s\n" name))))
          (let ((default-directory directory))
            (with-temp-buffer
              (let ((status (call-process "lake" nil t nil
                                          "env" "lean" source)))
                (unless (eq status 0)
                  (tuned-manifest--fail
                   "manifest names do not type-check:%s"
                   (concat "\n" (buffer-string))))))))
      (delete-file source))))

(defun tuned-manifest-check (manifest-file)
  "Check MANIFEST-FILE, Tuned/Spec.lean and axioms.txt against each other."
  (let* ((directory (file-name-directory (expand-file-name manifest-file)))
         (entries (tuned-manifest--entries manifest-file))
         (specs nil)
         (names nil))
    (dolist (entry entries)
      (let ((spec (tuned-manifest--validate-entry entry manifest-file)))
        (setq specs (append spec specs))
        (unless (equal (plist-get entry :level) "tel")
          (setq names (append (list (plist-get entry :lean)
                                    (plist-get entry :theorem))
                              names)))))
    (dolist (dups (list (cons "lisp roots" (tuned-manifest--duplicates
                                            (mapcar (lambda (entry)
                                                      (plist-get entry :lisp))
                                                    entries)))
                        (cons "model theorems" (tuned-manifest--duplicates
                                                (delq nil
                                                      (mapcar (lambda (entry)
                                                                (plist-get entry :theorem))
                                                              entries))))
                        (cons "spec theorems"
                              (tuned-manifest--duplicates specs))))
      (when (cdr dups)
        (tuned-manifest--fail "%s: duplicate %s: %s"
                              manifest-file (car dups)
                              (string-join (cdr dups) ", "))))
    (let ((axioms (expand-file-name "axioms.txt" directory))
          (spec-file (expand-file-name "Tuned/Spec.lean" directory)))
      (dolist (dups (list (cons axioms (tuned-manifest--duplicates
                                        (tuned-manifest--lines axioms)))
                          (cons spec-file
                                (tuned-manifest--duplicates
                                 (tuned-manifest--spec-theorems spec-file)))))
        (when (cdr dups)
          (tuned-manifest--fail "%s: duplicate theorem: %s"
                                (car dups) (string-join (cdr dups) ", "))))
      (tuned-manifest--compare axioms specs
                                (tuned-manifest--lines axioms))
      (tuned-manifest--compare spec-file specs
                                (tuned-manifest--spec-theorems spec-file))
      (tuned-manifest--check-names directory (append specs names))
      (princ (format "manifest ok (%d entries, %d spec theorems)\n"
                     (length entries) (length specs))))))

(provide 'verify-manifest)
;;; verify-manifest.el ends here
