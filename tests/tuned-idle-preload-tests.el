;;; tuned-idle-preload-tests.el --- tests for the idle feature preloader -*- lexical-binding: t; -*-

;; Run: emacs -Q --batch -L lisp -L tests -l tests/tuned-idle-preload-tests.el -f ert-run-tests-batch-and-exit
;;
;; The preloader asks `require' for one feature per idle tick.  Both `require'
;; and the idle timers are stubbed, so the tests load nothing and wait for
;; nothing.

;;; Code:

(require 'ert)
(require 'cl-lib)
(require 'tuned-idle-preload)

(ert-deftest tuned-idle-preload-loads-one-feature-per-idle-tick ()
  "Each idle tick loads the next feature and schedules the one after it."
  (let ((loaded nil) (timers nil)
        (tuned-idle-preload-features '(alpha beta gamma))
        (tuned-idle-preload--pending nil))
    (cl-letf (((symbol-function 'require)
               (lambda (feature &rest _) (push feature loaded) feature))
              ((symbol-function 'run-with-idle-timer)
               (lambda (secs _repeat fn &rest _)
                 (push (cons secs fn) timers) 'timer)))
      (tuned-idle-preload-start)
      (should (= 1 (length timers)))
      (tuned-idle-preload--next)
      (should (equal '(alpha) loaded))
      (should (= 2 (length timers)))
      (tuned-idle-preload--next)
      (tuned-idle-preload--next)
      (should (equal '(gamma beta alpha) loaded))
      (should (= 3 (length timers)))
      (tuned-idle-preload--next)
      (should (= 3 (length timers))))))

(ert-deftest tuned-idle-preload-skips-a-feature-that-fails-and-goes-on ()
  "A feature whose load signals is reported, and the rest still load."
  (let ((loaded nil)
        (tuned-idle-preload-features '(alpha broken gamma))
        (tuned-idle-preload--pending nil))
    (cl-letf (((symbol-function 'require)
               (lambda (feature &rest _)
                 (when (eq feature 'broken) (error "boom"))
                 (push feature loaded) feature))
              ((symbol-function 'run-with-idle-timer)
               (lambda (&rest _) 'timer))
              ((symbol-function 'message) (lambda (&rest _) nil)))
      (tuned-idle-preload-start)
      (tuned-idle-preload--next)
      (tuned-idle-preload--next)
      (tuned-idle-preload--next)
      (should (equal '(gamma alpha) loaded)))))

(ert-deftest tuned-idle-preload-now-loads-everything-at-once ()
  "The synchronous form loads every listed feature and leaves nothing pending."
  (let ((loaded nil)
        (tuned-idle-preload-features '(alpha beta))
        (tuned-idle-preload--pending '(stale)))
    (cl-letf (((symbol-function 'require)
               (lambda (feature &rest _) (push feature loaded) feature)))
      (tuned-idle-preload-now)
      (should (equal '(beta alpha) loaded))
      (should-not tuned-idle-preload--pending))))

(provide 'tuned-idle-preload-tests)
;;; tuned-idle-preload-tests.el ends here
