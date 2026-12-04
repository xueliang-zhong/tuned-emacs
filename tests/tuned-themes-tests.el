;;; tuned-themes-tests.el --- Tests for tuned-themes -*- lexical-binding: t; -*-
;; Run: emacs --batch -Q -L tuned-emacs/lisp -l tuned-emacs/tests/tuned-themes-tests.el \
;;        -f ert-run-tests-batch-and-exit

(require 'ert)
(require 'cl-lib)
(require 'tuned-themes)

(ert-deftest tuned-themes-box-style-none-is-dropped-at-any-depth ()
  "Every `:style none' goes, other box keys and other faces stay."
  (let ((faces '((custom-button :foreground blue :box '(:line-width 1 :style none))
                 (mode-line :box (:line-width 2 :style released-button))
                 (other :style none))))
    (should (equal (tuned-themes--drop-box-style-none faces)
                   '((custom-button :foreground blue :box '(:line-width 1))
                     (mode-line :box (:line-width 2 :style released-button))
                     (other))))))

(ert-deftest tuned-themes-box-fix-takes-a-long-face-list ()
  "A face list thousands of entries long is walked without deep recursion."
  (let* ((faces (make-list 5000 '(face :box (:line-width 1 :style none))))
         (fixed (tuned-themes--drop-box-style-none faces)))
    (should (= 5000 (length fixed)))
    (should (equal (car fixed) '(face :box (:line-width 1))))))

(ert-deftest tuned-themes-fixed-box-is-valid ()
  "The box left after the fix is one Emacs accepts on a face."
  (let ((face (make-face 'tuned-themes-test-box)))
    (set-face-attribute face nil
                        :box (tuned-themes--drop-box-style-none
                              '(:line-width 1 :style none)))
    (should (equal (face-attribute face :box) '(:line-width 1)))))

(ert-deftest tuned-themes-spacemacs-loses-only-its-outline-faces ()
  "A spacemacs theme drops outline-1..8; other themes keep every face."
  (let ((specs '((outline-1 ((t :inherit org-level-1)))
                 (outline-8 ((t :inherit org-level-8)))
                 (org-level-1 ((t :foreground "red")))
                 (outline-minor-1 ((t :inherit bold))))))
    (should (equal (tuned-themes--drop-outline-cycle (cons 'spacemacs-dark specs))
                   '(spacemacs-dark
                     (org-level-1 ((t :foreground "red")))
                     (outline-minor-1 ((t :inherit bold))))))
    (should (equal (tuned-themes--drop-outline-cycle (cons 'doom-one specs))
                   (cons 'doom-one specs)))))

(ert-deftest tuned-themes-load-theme-replaces-the-theme ()
  "Loading a theme disables the ones on, unless it is only loaded."
  (let ((custom-enabled-themes '(a b))
        disabled)
    (cl-letf (((symbol-function 'disable-theme)
               (lambda (theme) (push theme disabled))))
      (tuned-themes--replace 'c nil t)
      (should-not disabled)
      (tuned-themes--replace 'c)
      (should (equal (sort disabled #'string<) '(a b))))))

(provide 'tuned-themes-tests)
;;; tuned-themes-tests.el ends here
