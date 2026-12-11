;;; tuned-eshell-tests.el --- tests for tuned-eshell -*- lexical-binding: t; -*-

;; Run: emacs --batch -Q -L tuned-emacs/lisp -L tuned-emacs/tests \
;;        -l tuned-emacs/tests/tuned-eshell-tests.el \
;;        -f ert-run-tests-batch-and-exit

(require 'ert)
(require 'eshell)
(require 'em-hist)
(require 'tuned-eshell)

(ert-deftest tuned-eshell-defaults-are-set ()
  (should (>= eshell-history-size 10000))
  (should eshell-hist-ignoredups)
  (should (>= eshell-buffer-maximum-lines 10000))
  (should (eq eshell-scroll-to-bottom-on-input 'this))
  (should (memq #'eshell-truncate-buffer eshell-output-filter-functions)))

(ert-deftest tuned-eshell-default-keeps-a-value-the-user-set ()
  (defvar tuned-eshell-tests--var)
  (let ((tuned-eshell-tests--var 7))
    (tuned-eshell--default 'tuned-eshell-tests--var 99 0)
    (should (= tuned-eshell-tests--var 7)))
  (let ((tuned-eshell-tests--var 0))
    (tuned-eshell--default 'tuned-eshell-tests--var 99 0)
    (should (= tuned-eshell-tests--var 99))))

(ert-deftest tuned-eshell-trims-the-standard-module-list ()
  (let ((eshell-modules-list (eval (car (get 'eshell-modules-list 'standard-value)) t)))
    (should (memq 'eshell-banner eshell-modules-list))
    (tuned-eshell--trim-modules)
    (dolist (module tuned-eshell-unused-modules)
      (should-not (memq module eshell-modules-list)))
    (should (memq 'eshell-term eshell-modules-list))
    (should (memq 'eshell-cmpl eshell-modules-list))))

(ert-deftest tuned-eshell-leaves-a-customized-module-list-alone ()
  (let ((eshell-modules-list '(eshell-banner eshell-basic)))
    (tuned-eshell--trim-modules)
    (should (equal eshell-modules-list '(eshell-banner eshell-basic)))))

(ert-deftest tuned-eshell-buffer-runs-a-command-and-keeps-its-history ()
  (let* ((dir (file-name-as-directory (make-temp-file "tuned-eshell-test-" t)))
         (eshell-directory-name dir)
         (eshell-history-file-name (expand-file-name "history" dir))
         (buffer (generate-new-buffer "*tuned-eshell-test*")))
    (unwind-protect
        (with-current-buffer buffer
          (let ((default-directory dir))
            (eshell-mode))
          (goto-char (point-max))
          (insert "echo tuned")
          (eshell-send-input)
          (with-timeout (5 (error "Command did not finish"))
            (while eshell-foreground-command
              (accept-process-output nil 0.05)))
          (should (string-match-p "^tuned$" (buffer-string)))
          (should (equal (ring-ref eshell-history-ring 0) "echo tuned")))
      (let ((kill-buffer-query-functions nil))
        (kill-buffer buffer))
      (delete-directory dir t))))

(provide 'tuned-eshell-tests)
;;; tuned-eshell-tests.el ends here
