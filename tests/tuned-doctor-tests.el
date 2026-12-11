;;; tuned-doctor-tests.el --- Tests for tuned-doctor -*- lexical-binding: t; -*-
;; Run: emacs --batch -Q -L lisp -L tests -l tests/tuned-doctor-tests.el \
;;        -f ert-run-tests-batch-and-exit

(require 'ert)
(require 'tuned-doctor)

(defvar tuned-root)
(defvar tuned-version)

(defmacro tuned-doctor-test--with-version-file (content &rest body)
  "Run BODY with `tuned-root' a folder whose VERSION file holds CONTENT.
CONTENT nil means no VERSION file at all."
  (declare (indent 1))
  `(let* ((dir (file-name-as-directory (make-temp-file "tuned-doctor-test-" t)))
          (tuned-root dir))
     (unwind-protect
         (progn
           (when ,content
             (with-temp-file (expand-file-name "VERSION" dir) (insert ,content)))
           ,@body)
       (delete-directory dir t))))

(ert-deftest tuned-doctor-version-reads-the-file ()
  (let ((tuned-version nil))
    (tuned-doctor-test--with-version-file "1.2.3\n"
      (should (equal (tuned-doctor--version-string) "1.2.3"))
      (should (eq (plist-get (tuned-doctor--check-version) :status) 'ok)))))

(ert-deftest tuned-doctor-empty-or-missing-version-is-unknown ()
  "An empty or blank VERSION file fails the check, as a missing one does."
  (let ((tuned-version nil))
    (dolist (content '(nil "" "\n" "  \n\t"))
      (tuned-doctor-test--with-version-file content
        (should (equal (tuned-doctor--version-string) "unknown"))
        (should (tuned-doctor--failure-p (tuned-doctor--check-version)))))))

(provide 'tuned-doctor-tests)
;;; tuned-doctor-tests.el ends here
