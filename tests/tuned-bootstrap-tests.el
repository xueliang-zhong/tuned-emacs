;;; tuned-bootstrap-tests.el --- ERT tests for tuned-bootstrap -*- lexical-binding: t; -*-

;; Run: emacs -Q --batch -L lisp -L tests -l tests/tuned-bootstrap-tests.el -f ert-run-tests-batch-and-exit
;;
;; Nothing is downloaded or installed: the install path is stubbed.

;;; Code:

(require 'ert)
(require 'cl-lib)
(require 'tuned-bootstrap)

;; Dynamic, so the bindings below reach tuned-bootstrap.
(defvar package-alist)
(defvar package-selected-packages)

(ert-deftest tuned-bootstrap-leaves-package-el-unloaded-when-all-is-present ()
  "A normal start must not pay for package.el."
  (let ((loaded (featurep 'package))
        (package-selected-packages '(cl-lib seq))
        (package-alist '((cl-lib) (seq)))
        ran)
    (cl-letf (((symbol-function 'tuned-install-missing-packages--run)
               (lambda () (setq ran t))))
      (tuned-install-missing-packages))
    (should-not ran)
    (should (eq loaded (featurep 'package)))))

(ert-deftest tuned-bootstrap-installs-when-a-package-is-missing ()
  "A missing package still takes the install path."
  (let ((package-selected-packages '(tuned-no-such-package))
        (package-alist '((cl-lib)))
        ran)
    (cl-letf (((symbol-function 'tuned-install-missing-packages--run)
               (lambda () (setq ran t))))
      (tuned-install-missing-packages))
    (should ran)))

;;; tuned-bootstrap-tests.el ends here
