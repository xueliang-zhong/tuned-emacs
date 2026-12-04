;;; tuned-startup-bench.el --- startup benchmark harness -*- lexical-binding: t; -*-

;; Package-Requires: ((emacs "30.1"))

;;; Commentary:

;; Opt-in startup measurement for `bin/tuned bench startup' and CI.
;; Nothing here runs during normal use: the bench loads this file in a
;; batch Emacs after init has loaded, reads the load record the
;; slow-start recorder in `tuned-early' already keeps
;; (`tuned--start-loads', one cons per finished load), and writes one
;; JSON file per run.  Aggregation is a separate step so the
;; statistics stay pure and testable; see
;; tests/tuned-startup-bench-tests.el.
;;
;; Metrics, per run:
;; - init_ms: `before-init-time' to this harness running, i.e. the
;;   batch equivalent of the home screen's startup interval.  In
;;   `emacs_batch' the profile's init.el is loaded by explicit -l
;;   arguments after Emacs's own startup phase, so `after-init-time'
;;   does not cover it; the harness entry time does.
;; - first_edit_ms: open a fixture, insert, save a temp copy.
;; - load stretches: the longest gaps before a load finished, the
;;   same attribution `tuned--slow-start-report' prints.
;;
;; Run one measurement (after init has loaded, e.g. via emacs_batch):
;;   emacs --batch -l tests/tuned-startup-bench.el \
;;     --eval '(tuned-startup-bench-run "/tmp/run-1.json")'
;; Aggregate:
;;   emacs --batch -l tests/tuned-startup-bench.el \
;;     --eval '(tuned-startup-bench-report "/tmp/runs" "reports/startup")'

;;; Code:

(require 'cl-lib)
(require 'json)
(require 'seq)

(defconst tuned-startup-bench-version "1"
  "Harness version, recorded in every report for comparability.")

(defvar tuned--start-loads)
(defvar native-comp-eln-load-path)

;;;; Pure statistics

(defun tuned-startup-bench--median (numbers)
  "Return the median of NUMBERS (a non-empty list of numbers)."
  (let* ((sorted (sort (copy-sequence numbers) #'<))
         (n (length sorted))
         (mid (/ n 2)))
    (if (cl-oddp n)
        (nth mid sorted)
      (/ (+ (nth (1- mid) sorted) (nth mid sorted)) 2.0))))

(defun tuned-startup-bench--p95 (numbers)
  "Return the 95th percentile of NUMBERS (nearest-rank)."
  (let* ((sorted (sort (copy-sequence numbers) #'<))
         (n (length sorted))
         (rank (max 1 (ceiling (* 0.95 n)))))
    (nth (1- rank) sorted)))

(defun tuned-startup-bench--verdict (median p95 budget)
  "Warn-only budget verdict for MEDIAN and P95 against BUDGET in ms.
BUDGET nil means no budget yet: always `pass'.  A regression counts
only when both the median and the p95 exceed the budget, so one
noisy run cannot trip it."
  (if (and budget (> median budget) (> p95 budget))
      'warn
    'pass))

(defun tuned-startup-bench--gaps (events before)
  "Load stretches from EVENTS, oldest first, relative to BEFORE.
EVENTS is a list of (TIME . FILE) as kept in `tuned--start-loads'
(reversed).  BEFORE is a float time.  Return a list of
(GAP-MS AT-MS FILE) sorted by gap, longest first.  A gap is the
stretch before that load finished, the attribution the slow-start
log uses."
  (let ((prev before)
        gaps)
    (dolist (event events)
      (push (list (* 1000.0 (- (car event) prev))
                  (* 1000.0 (- (car event) before))
                  (cdr event))
            gaps)
      (setq prev (car event)))
    (sort gaps (lambda (a b) (> (car a) (car b))))))

;;;; Per-run measurement

(defun tuned-startup-bench--first-edit-ms ()
  "Scripted first edit: open a fixture, insert, save a temp copy.
Return elapsed milliseconds.  Only temp files are touched."
  (let ((start (current-time))
        (fixture (make-temp-file "tuned-bench-fixture" nil ".txt"
                                 "line one\nline two\n"))
        (copy (make-temp-file "tuned-bench-copy" nil ".txt")))
    (unwind-protect
        (with-current-buffer (find-file-noselect fixture)
          (goto-char (point-max))
          (insert "bench edit\n")
          (write-region (point-min) (point-max) copy nil 'quiet)
          (kill-buffer))
      (delete-file fixture)
      (delete-file copy))
    (* 1000.0 (float-time (time-subtract (current-time) start)))))

(defun tuned-startup-bench--eln-count ()
  "Count .eln files under `native-comp-eln-load-path', or 0."
  (if (boundp 'native-comp-eln-load-path)
      (apply #'+ (mapcar (lambda (dir)
                           (if (file-directory-p dir)
                               (length (directory-files-recursively
                                        dir "\\.eln\\'"))
                             0))
                         native-comp-eln-load-path))
    0))

(defun tuned-startup-bench-run (out-file)
  "Measure this startup and write one JSON run file to OUT-FILE.
Run after init has loaded (e.g. via emacs_batch).  The shell passes
pinned state through TUNED_BENCH_COMMIT, TUNED_BENCH_CRAFTED_LOCK
and TUNED_BENCH_CACHE."
  (let* ((before (float-time before-init-time))
         (init-ms (* 1000.0 (- (float-time) before)))
         (events (reverse (and (boundp 'tuned--start-loads)
                               tuned--start-loads)))
         (gaps (tuned-startup-bench--gaps events before))
         (data
          `((harness . ,tuned-startup-bench-version)
            (emacs . ,emacs-version)
            (native_comp . ,(if (and (fboundp 'native-comp-available-p)
                                     (native-comp-available-p))
                                t :false))
            (eln_count . ,(tuned-startup-bench--eln-count))
            (cache . ,(or (getenv "TUNED_BENCH_CACHE") "post-setup"))
            (commit . ,(or (getenv "TUNED_BENCH_COMMIT") "unknown"))
            (crafted_lock . ,(or (getenv "TUNED_BENCH_CRAFTED_LOCK")
                                 "unknown"))
            (system . ,(format "%s" system-type))
            (init_ms . ,init-ms)
            (first_edit_ms . ,(tuned-startup-bench--first-edit-ms))
            (gcs_done . ,gcs-done)
            (gc_elapsed_ms . ,(* 1000.0 gc-elapsed))
            (loads . ,(length events))
            (stretches . ,(vconcat
                           (mapcar (lambda (g)
                                     `((gap_ms . ,(nth 0 g))
                                       (at_ms . ,(nth 1 g))
                                       (file . ,(file-name-nondirectory
                                                 (nth 2 g)))))
                                   (seq-take gaps 15)))))))
    (with-temp-file out-file
      (insert (json-serialize data)))
    (message "tuned-startup-bench: init %.1f ms, %d loads -> %s"
             init-ms (length events) out-file)))

;;;; Aggregation and report

(defun tuned-startup-bench--read-runs (dir)
  "Read every run-*.json in DIR; return a list of parsed alists."
  (mapcar (lambda (f)
            (with-temp-buffer
              (insert-file-contents f)
              (goto-char (point-min))
              (json-parse-buffer :object-type 'alist)))
          (directory-files dir t "\\`run-.*\\.json\\'")))

(defun tuned-startup-bench--metric (runs key)
  "Return (MEDIAN . P95) for KEY across RUNS."
  (let ((vals (mapcar (lambda (r) (alist-get key r)) runs)))
    (cons (tuned-startup-bench--median vals)
          (tuned-startup-bench--p95 vals))))

(defun tuned-startup-bench--budgets (file)
  "Read budgets from FILE as an alist, or nil when absent.
Budget values must be numbers (ms); anything else is ignored, so a
placeholder file cannot trip the verdict logic."
  (when (and file (file-exists-p file))
    (let ((parsed (with-temp-buffer
                    (insert-file-contents file)
                    (goto-char (point-min))
                    (json-parse-buffer :object-type 'alist))))
      (cl-remove-if-not (lambda (kv) (numberp (cdr kv))) parsed))))

(defun tuned-startup-bench-report (runs-dir out-dir &optional budgets-file)
  "Aggregate runs in RUNS-DIR into OUT-DIR/startup-report.md.
BUDGETS-FILE, when given, maps metric names to warn budgets in ms."
  (let* ((runs (tuned-startup-bench--read-runs runs-dir))
         (budgets (tuned-startup-bench--budgets budgets-file))
         (first (car runs))
         (init (tuned-startup-bench--metric runs 'init_ms))
         (edit (tuned-startup-bench--metric runs 'first_edit_ms)))
    (make-directory out-dir t)
    ;; The report has a dash that is not ASCII.  Write it as UTF-8: the
    ;; default coding can't encode it on Windows, and then Emacs would ask
    ;; which coding to use, which in batch reads stdin and fails.
    (let ((coding-system-for-write 'utf-8-unix))
    (with-temp-file (expand-file-name "startup-report.md" out-dir)
      (insert (format "# Startup report — %s — %s\n\n"
                      (format-time-string "%Y-%m-%d")
                      (alist-get 'commit first)))
      (insert (format "Pinned state: Emacs %s (native-comp: %s, eln files: %s, cache: %s) | System: %s | Crafted: %s | Runs: %d | Harness: %s\n\n"
                      (alist-get 'emacs first)
                      (alist-get 'native_comp first)
                      (alist-get 'eln_count first)
                      (alist-get 'cache first)
                      (alist-get 'system first)
                      (alist-get 'crafted_lock first)
                      (length runs)
                      tuned-startup-bench-version))
      (insert "| Metric | Median | p95 | Budget | Verdict |\n")
      (insert "|---|---|---|---|---|\n")
      (dolist (row `(("Init (before-init to harness)" ,init
                      ,(alist-get 'init_ms budgets))
                     ("Time-to-first-edit" ,edit
                      ,(alist-get 'first_edit_ms budgets))))
        (insert (format "| %s | %.1f ms | %.1f ms | %s | %s |\n"
                        (nth 0 row) (car (nth 1 row)) (cdr (nth 1 row))
                        (if (nth 2 row) (format "%.0f ms" (nth 2 row)) "—")
                        (tuned-startup-bench--verdict
                         (car (nth 1 row)) (cdr (nth 1 row)) (nth 2 row)))))
      (insert "\nLongest load stretches (first run):\n\n")
      (insert "| Stretch | At | File |\n|---|---|---|\n")
      (dolist (s (append (alist-get 'stretches first) nil))
        (insert (format "| %.1f ms | %.1f ms | %s |\n"
                        (alist-get 'gap_ms s)
                        (alist-get 'at_ms s)
                        (alist-get 'file s))))
      (insert "\nRe-run: `bash bin/tuned bench startup --runs 5`\n")))
    (message "tuned-startup-bench: report -> %s"
             (expand-file-name "startup-report.md" out-dir))))

(provide 'tuned-startup-bench)
;;; tuned-startup-bench.el ends here
