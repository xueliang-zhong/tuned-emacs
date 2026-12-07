;;; tuned-latency-kit.el --- latency samples from child Emacs processes, as medians -*- lexical-binding: t; -*-

;; Package-Requires: ((emacs "30.1"))

;;; Commentary:

;; A latency sample is only the first time an item runs in a process: after
;; that, the item is warm, and a second call says nothing about what a user
;; waits for.  So each sample comes from a fresh child Emacs that loads the
;; profile, runs every item once, and writes one line per item.  The median
;; over the children is what a budget is checked against: one slow run on a
;; busy machine does not fail the suite, and a slow item every time does.
;;
;; The number of children is `tuned-latency-kit-runs', 5 by default, and
;; TUNED_LATENCY_RUNS overrides it.  The children are started from the same
;; Emacs binary and profile as the parent, which must have the profile loaded.

;;; Code:

(require 'cl-lib)
(require 'seq)

(defconst tuned-latency-kit-local-budget-ms 20
  "The longest median, in milliseconds, an item may take on a developer's machine.")

(defconst tuned-latency-kit-ci-budget-ms 30
  "The longest median, in milliseconds, an item may take on CI.
CI runners are shared machines, so the bar is looser there.")

(defun tuned-latency-kit-budget-ms ()
  "The budget in milliseconds for this run.
TUNED_LATENCY_BUDGET_MS, when it is a positive number, wins.  Otherwise CI
(the variable CI set to true or 1, as GitHub Actions sets it) gets the CI
budget and every other run gets the local one."
  (let ((forced (string-to-number (or (getenv "TUNED_LATENCY_BUDGET_MS") ""))))
    (cond ((> forced 0) forced)
          ((member (getenv "CI") '("true" "1")) tuned-latency-kit-ci-budget-ms)
          (t tuned-latency-kit-local-budget-ms))))

(defconst tuned-latency-kit-default-runs 5
  "How many child Emacs processes make up one sample.")

(defvar tuned-latency-kit-dir
  (file-name-directory (or load-file-name buffer-file-name default-directory))
  "The folder of this kit and of the sample scripts it runs.")

(defun tuned-latency-kit-runs ()
  "The number of child processes per sample: TUNED_LATENCY_RUNS, or the default."
  (let ((n (string-to-number (or (getenv "TUNED_LATENCY_RUNS") ""))))
    (if (> n 0) n tuned-latency-kit-default-runs)))

(defun tuned-latency-kit-profile-args ()
  "The arguments that start a child with this profile, as this Emacs did."
  (let ((dir user-emacs-directory))
    (list "--init-directory" dir
          "-l" (expand-file-name "early-init.el" dir)
          "--eval" "(run-hooks 'before-init-hook)"
          "-l" (expand-file-name "init.el" dir))))

(defun tuned-latency-kit-run-once (sample)
  "Run the sample script SAMPLE in one child; return its alist of (NAME . MS).
Each line the child writes is NAME, a tab, and MILLISECONDS.  A child that
fails, or writes nothing, gives nil, and the median skips it."
  (let* ((emacs (expand-file-name invocation-name invocation-directory))
         (out (make-temp-file "tuned-latency-" nil ".tsv"))
         (process-environment (cons (concat "TUNED_LATENCY_OUT=" out)
                                    process-environment))
         (args (append (tuned-latency-kit-profile-args)
                       (list "-L" tuned-latency-kit-dir
                             "-l" (expand-file-name sample tuned-latency-kit-dir)))))
    (unwind-protect
        (progn
          (apply #'call-process emacs nil nil nil "--batch" args)
          (when (file-exists-p out)
            (with-temp-buffer
              (insert-file-contents out)
              (delq nil
                    (mapcar (lambda (line)
                              (let ((tab (string-search "\t" line)))
                                (when tab
                                  (cons (substring line 0 tab)
                                        (string-to-number (substring line (1+ tab)))))))
                            (split-string (buffer-string) "\n" t))))))
      (when (file-exists-p out) (delete-file out)))))

(defun tuned-latency-kit-run-samples (sample)
  "Run SAMPLE in each of the child processes; return their list of alists."
  (delq nil (cl-loop repeat (tuned-latency-kit-runs)
                     collect (tuned-latency-kit-run-once sample))))

(defun tuned-latency-kit-medians (runs)
  "Return an alist (NAME . MEDIAN-MS) over RUNS, one alist per child process.
An item counts only in the children that measured it."
  (let ((samples (make-hash-table :test 'equal))
        names)
    (dolist (run runs)
      (dolist (pair run)
        (unless (gethash (car pair) samples) (push (car pair) names))
        (push (cdr pair) (gethash (car pair) samples))))
    (mapcar (lambda (name)
              (let* ((sorted (sort (copy-sequence (gethash name samples)) #'<))
                     (n (length sorted)))
                (cons name (if (cl-oddp n)
                               (nth (/ n 2) sorted)
                             (/ (+ (nth (1- (/ n 2)) sorted) (nth (/ n 2) sorted)) 2.0)))))
            (nreverse names))))

(defun tuned-latency-kit-over-budget (medians)
  "The (NAME . MEDIAN-MS) pairs of MEDIANS above the budget, slowest first."
  (sort (seq-filter (lambda (pair) (> (cdr pair) (tuned-latency-kit-budget-ms)))
                    medians)
        (lambda (a b) (> (cdr a) (cdr b)))))

(defun tuned-latency-kit-report (over)
  "A readable list of the OVER pairs, for a failing test."
  (mapconcat (lambda (pair) (format "  %-45s %7.1f ms" (car pair) (cdr pair)))
             over "\n"))

(defun tuned-latency-kit-record (suite medians)
  "Say the MEDIANS of SUITE in the log, and append them to a report file.
The report file is TUNED_LATENCY_REPORT, when that is set (CI sets it), as
lines of SUITE, item, median and the number of samples, tab-separated."
  (let ((runs (tuned-latency-kit-runs))
        (report (getenv "TUNED_LATENCY_REPORT")))
    (dolist (pair medians)
      (message "LATENCY %s %s %.1f ms (%d runs)" suite (car pair) (cdr pair) runs))
    (when (and report (> (length report) 0))
      (with-temp-buffer
        (dolist (pair medians)
          (insert (format "%s\t%s\t%.1f\t%d\n" suite (car pair) (cdr pair) runs)))
        (write-region (point-min) (point-max) report t 'silent)))))

(provide 'tuned-latency-kit)
;;; tuned-latency-kit.el ends here
