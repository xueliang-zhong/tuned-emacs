;;; tuned-startup-bench-tests.el --- tests for the startup bench -*- lexical-binding: t; -*-

;; Package-Requires: ((emacs "30.1"))

;; Run: emacs -Q --batch -L lisp -L tests -l tests/tuned-startup-bench-tests.el -f ert-run-tests-batch-and-exit
;;
;; These tests cover the pure parts of tests/tuned-startup-bench.el:
;; statistics, budget verdicts, load-stretch attribution and report
;; aggregation over fixture run files.  They never start a child
;; Emacs and never measure a real startup.

;;; Code:

(require 'ert)
(require 'cl-lib)
(require 'tuned-startup-bench)

(ert-deftest tuned-startup-bench-median-odd-and-even ()
  (should (= (tuned-startup-bench--median '(3 1 2)) 2))
  (should (= (tuned-startup-bench--median '(4 1 3 2)) 2.5))
  (should (= (tuned-startup-bench--median '(7)) 7)))

(ert-deftest tuned-startup-bench-p95-nearest-rank ()
  (should (= (tuned-startup-bench--p95 (number-sequence 1 20)) 19))
  (should (= (tuned-startup-bench--p95 '(5)) 5))
  (should (= (tuned-startup-bench--p95 '(10 20 30)) 30)))

(ert-deftest tuned-startup-bench-verdict-needs-both-over-budget ()
  ;; No budget yet: measure-only phase never warns.
  (should (eq (tuned-startup-bench--verdict 999 999 nil) 'pass))
  ;; Both median and p95 over budget: warn.
  (should (eq (tuned-startup-bench--verdict 120 130 100) 'warn))
  ;; Only one over budget: pass, so noise cannot trip it.
  (should (eq (tuned-startup-bench--verdict 90 130 100) 'pass))
  (should (eq (tuned-startup-bench--verdict 120 90 100) 'pass)))

(ert-deftest tuned-startup-bench-gaps-attribute-stretches ()
  (let ((gaps (tuned-startup-bench--gaps
               '((10.100 . "/x/a.el") (10.350 . "/x/b.el")
                 (10.400 . "/x/c.el"))
               10.0)))
    ;; Longest stretch first: b.el waited 250 ms, a.el 100 ms.
    (should (equal (mapcar (lambda (g) (file-name-nondirectory (nth 2 g)))
                           gaps)
                   '("b.el" "a.el" "c.el")))
    (should (< (abs (- (nth 0 (nth 0 gaps)) 250.0)) 0.001))
    (should (< (abs (- (nth 1 (nth 0 gaps)) 350.0)) 0.001))))

(ert-deftest tuned-startup-bench-budgets-ignore-non-numbers ()
  (let ((file (make-temp-file "tuned-bench-budgets" nil ".json"
                              "{\"init_ms\": 500, \"first_edit_ms\": null}")))
    (unwind-protect
        (let ((budgets (tuned-startup-bench--budgets file)))
          (should (= (alist-get 'init_ms budgets) 500))
          (should-not (alist-get 'first_edit_ms budgets)))
      (delete-file file)))
  (should-not (tuned-startup-bench--budgets "/nonexistent/budgets.json")))

(ert-deftest tuned-startup-bench-report-aggregates-runs ()
  (let ((runs (make-temp-file "tuned-bench-runs" t))
        (out (make-temp-file "tuned-bench-out" t)))
    (unwind-protect
        (progn
          (dolist (spec '((1 100.0 10.0) (2 120.0 14.0) (3 110.0 12.0)))
            (with-temp-file (expand-file-name
                             (format "run-%d.json" (nth 0 spec)) runs)
              (insert (json-serialize
                       `((harness . "1") (emacs . "31.1")
                         (native_comp . t) (eln_count . 3)
                         (cache . "post-setup") (commit . "abc123")
                         (crafted_lock . "def456") (system . "gnu/linux")
                         (init_ms . ,(nth 1 spec))
                         (first_edit_ms . ,(nth 2 spec))
                         (gcs_done . 2) (gc_elapsed_ms . 1.5)
                         (loads . 2)
                         (stretches . [((gap_ms . 40.0) (at_ms . 90.0)
                                        (file . "b.el"))]))))))
          (tuned-startup-bench-report runs out)
          (let ((report (with-temp-buffer
                          (insert-file-contents
                           (expand-file-name "startup-report.md" out))
                          (buffer-string))))
            (should (string-match-p "abc123" report))
            (should (string-match-p "110\\.0 ms" report))
            (should (string-match-p "b\\.el" report))
            (should (string-match-p "pass" report))))
      (delete-directory runs t)
      (delete-directory out t))))

;; The report is UTF-8 whatever the locale: a non-ASCII dash reads back as itself.
(ert-deftest tuned-startup-bench-report-is-utf-8 ()
  (let ((runs (make-temp-file "tuned-bench-runs" t))
        (out (make-temp-file "tuned-bench-out" t))
        (coding-system-for-write 'iso-latin-1-dos))
    (unwind-protect
        (progn
          (with-temp-file (expand-file-name "run-1.json" runs)
            (insert (json-serialize
                     '((harness . "1") (emacs . "31.1") (native_comp . t)
                       (eln_count . 0) (cache . "post-setup") (commit . "abc")
                       (crafted_lock . "x") (system . "gnu/linux")
                       (init_ms . 100.0) (first_edit_ms . 10.0)
                       (gcs_done . 0) (gc_elapsed_ms . 0.0) (loads . 0)
                       (stretches . [])))))
          (tuned-startup-bench-report runs out)
          (with-temp-buffer
            (let ((coding-system-for-read 'utf-8))
              (insert-file-contents (expand-file-name "startup-report.md" out)))
            (should (string-match-p "Startup report — " (buffer-string)))))
      (delete-directory runs t)
      (delete-directory out t))))

(provide 'tuned-startup-bench-tests)
;;; tuned-startup-bench-tests.el ends here
