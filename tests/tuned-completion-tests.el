;;; tuned-completion-tests.el --- tests for buffer completion through ivy -*- lexical-binding: t; -*-

;; Run: emacs -Q --batch -L tuned-emacs/lisp -L tuned-emacs/tests \
;;        -l tuned-emacs/tests/tuned-completion-tests.el -f ert-run-tests-batch-and-exit

(require 'ert)
(require 'cl-lib)
(require 'tuned-completion)

;; Evil's variables, bound dynamically in the mode test below.
(defvar evil-complete-next-func)
(defvar evil-complete-previous-func)

(defmacro tuned-completion-tests-buffer (text &rest body)
  "Run BODY in a temporary buffer holding TEXT, with point at its end."
  (declare (indent 1))
  `(with-temp-buffer
     (insert ,text)
     (goto-char (point-max))
     ,@body))

(ert-deftest tuned-completion-tab-falls-back-when-there-is-no-word ()
  "After a space there is no word to complete: TAB runs the fallback."
  (let ((ran nil))
    (let ((tuned-completion-tab-fallback (lambda () (interactive) (setq ran t)))
          (tuned-completion-tab-before nil))
      (tuned-completion-tests-buffer "alpha "
        (tuned-completion-tab)))
    (should ran)))

(ert-deftest tuned-completion-tab-lets-the-before-hook-handle-it ()
  "When `tuned-completion-tab-before' handles TAB, nothing else runs."
  (let ((ran nil) (completed nil))
    (let ((tuned-completion-tab-fallback (lambda () (interactive) (setq ran t)))
          (tuned-completion-tab-before (lambda () t)))
      (cl-letf (((symbol-function 'tuned-completion-complete)
                 (lambda () (setq completed t))))
        (tuned-completion-tests-buffer "alp"
          (tuned-completion-tab))))
    (should-not ran)
    (should-not completed)))

(ert-deftest tuned-completion-tab-completes-a-word ()
  "A word before point is completed, not handed to the fallback."
  (let ((completed nil) (ran nil))
    (let ((tuned-completion-tab-fallback (lambda () (interactive) (setq ran t)))
          (tuned-completion-tab-before nil))
      (cl-letf (((symbol-function 'tuned-completion-complete)
                 (lambda () (setq completed t))))
        (tuned-completion-tests-buffer "alp"
          (tuned-completion-tab))))
    (should completed)
    (should-not ran)))

(ert-deftest tuned-completion-skips-cjk-and-read-only-buffers ()
  "CJK words and read-only buffers are not completed."
  (tuned-completion-tests-buffer "alp"
    (should (tuned-completion--completable-p)))
  (tuned-completion-tests-buffer "中文"
    (should-not (tuned-completion--completable-p)))
  (tuned-completion-tests-buffer "alp"
    (setq buffer-read-only t)
    (should-not (tuned-completion--completable-p))))

(ert-deftest tuned-completion-lists-the-candidates-in-ivy ()
  "Completion runs `completion-at-point' with ivy as the list."
  (let (seen)
    (cl-letf (((symbol-function 'completion-at-point)
               (lambda () (setq seen completion-in-region-function))))
      (tuned-completion-tests-buffer "alp"
        (tuned-completion-complete)))
    (should (eq seen #'ivy-completion-in-region))))

(ert-deftest tuned-completion-mode-takes-evil-c-n-and-c-p ()
  "While the mode is on, Evil's C-n and C-p complete; they are restored when it is off."
  (let ((evil-complete-next-func 'before-next)
        (evil-complete-previous-func 'before-previous))
    (unwind-protect
        (progn
          (tuned-completion-mode 1)
          (should (eq evil-complete-next-func #'tuned-completion-next))
          (should (eq evil-complete-previous-func #'tuned-completion-previous))
          (tuned-completion-mode -1)
          (should (eq evil-complete-next-func 'before-next))
          (should (eq evil-complete-previous-func 'before-previous)))
      (when tuned-completion-mode (tuned-completion-mode -1)))))

(provide 'tuned-completion-tests)
;;; tuned-completion-tests.el ends here
