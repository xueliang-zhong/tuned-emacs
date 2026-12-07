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
        (tuned-idle-preload-functions nil)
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
        (tuned-idle-preload-functions nil)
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
        (tuned-idle-preload-functions nil)
        (tuned-idle-preload--pending '(stale)))
    (cl-letf (((symbol-function 'require)
               (lambda (feature &rest _) (push feature loaded) feature)))
      (tuned-idle-preload-now)
      (should (equal '(beta alpha) loaded))
      (should-not tuned-idle-preload--pending))))

(ert-deftest tuned-idle-preload-runs-the-functions-after-the-features ()
  "The functions run after every feature, one per tick, and an undefined one is skipped."
  (let ((order nil) (timers 0)
        (tuned-idle-preload-features '(alpha))
        (tuned-idle-preload-functions '(tuned-idle-preload-test-first no-such-function-xyz
                                        tuned-idle-preload-test-second))
        (tuned-idle-preload--pending nil)
        (tuned-idle-preload--pending-functions nil))
    (fset 'tuned-idle-preload-test-first (lambda () (push 'first order)))
    (fset 'tuned-idle-preload-test-second (lambda () (push 'second order)))
    (unwind-protect
        (cl-letf (((symbol-function 'require)
                   (lambda (feature &rest _) (push feature order) feature))
                  ((symbol-function 'run-with-idle-timer)
                   (lambda (&rest _) (cl-incf timers) 'timer)))
          (tuned-idle-preload-start)
          (dotimes (_ 4) (tuned-idle-preload--next))
          (should (equal '(second first alpha) order))
          (should-not tuned-idle-preload--pending-functions))
      (fmakunbound 'tuned-idle-preload-test-first)
      (fmakunbound 'tuned-idle-preload-test-second))))

(provide 'tuned-idle-preload-tests)
;;; tuned-idle-preload-tests.el ends here
