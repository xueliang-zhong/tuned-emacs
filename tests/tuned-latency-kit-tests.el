;;; tuned-latency-kit-tests.el --- tests for the latency budget and medians -*- lexical-binding: t; -*-

;; Run: emacs -Q --batch -L tests -l tests/tuned-latency-kit-tests.el -f ert-run-tests-batch-and-exit
;;
;; The budget is 20 ms locally and 30 ms on CI; TUNED_LATENCY_BUDGET_MS
;; overrides both.  The medians and the over-budget list are plain functions,
;; tested on sample data.  No child process starts here.

;;; Code:

(require 'ert)
(require 'cl-lib)
(require 'tuned-latency-kit)

(defmacro tuned-latency-kit-tests--env (alist &rest body)
  "Run BODY with the environment variables of ALIST set, a nil value unset."
  (declare (indent 1))
  `(cl-letf (((symbol-function 'getenv)
              (lambda (name &rest _)
                (let ((pair (assoc name ,alist)))
                  (and pair (cdr pair))))))
     ,@body))

(ert-deftest tuned-latency-kit-budget-is-20-ms-locally ()
  "Without CI or an override, the budget is the local 20 ms."
  (tuned-latency-kit-tests--env nil
    (should (= 20 (tuned-latency-kit-budget-ms)))))

(ert-deftest tuned-latency-kit-budget-is-30-ms-on-ci ()
  "With CI set to true or 1, the budget is the CI 30 ms."
  (tuned-latency-kit-tests--env '(("CI" . "true"))
    (should (= 30 (tuned-latency-kit-budget-ms))))
  (tuned-latency-kit-tests--env '(("CI" . "1"))
    (should (= 30 (tuned-latency-kit-budget-ms)))))

(ert-deftest tuned-latency-kit-budget-ignores-other-ci-values ()
  "CI set to anything but true or 1 does not change the budget."
  (tuned-latency-kit-tests--env '(("CI" . "false"))
    (should (= 20 (tuned-latency-kit-budget-ms)))))

(ert-deftest tuned-latency-kit-budget-override-wins ()
  "TUNED_LATENCY_BUDGET_MS wins over CI, and a non-number is ignored."
  (tuned-latency-kit-tests--env '(("CI" . "true") ("TUNED_LATENCY_BUDGET_MS" . "25"))
    (should (= 25 (tuned-latency-kit-budget-ms))))
  (tuned-latency-kit-tests--env '(("TUNED_LATENCY_BUDGET_MS" . "soon"))
    (should (= 20 (tuned-latency-kit-budget-ms)))))

(ert-deftest tuned-latency-kit-medians-are-per-item-over-the-runs ()
  "The median of each item over the runs that measured it, odd and even counts."
  (let ((medians (tuned-latency-kit-medians
                  (list (list (cons "a" 1.0) (cons "b" 30.0))
                        (list (cons "a" 3.0))
                        (list (cons "a" 2.0) (cons "b" 10.0))))))
    (should (= 2.0 (cdr (assoc "a" medians))))
    (should (= 20.0 (cdr (assoc "b" medians))))))

(ert-deftest tuned-latency-kit-over-budget-uses-the-budget-in-force ()
  "Only medians above the budget in force are reported, slowest first."
  (let ((medians '(("fast" . 5.0) ("slow" . 40.0) ("middle" . 25.0))))
    (tuned-latency-kit-tests--env nil
      (should (equal '(("slow" . 40.0) ("middle" . 25.0))
                     (tuned-latency-kit-over-budget medians))))
    (tuned-latency-kit-tests--env '(("CI" . "true"))
      (should (equal '(("slow" . 40.0))
                     (tuned-latency-kit-over-budget medians))))))

(provide 'tuned-latency-kit-tests)
;;; tuned-latency-kit-tests.el ends here
