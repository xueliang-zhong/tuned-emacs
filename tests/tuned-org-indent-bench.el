;;; tuned-org-indent-bench.el --- Benchmark: org-indent vs tuned-org-indent -*- lexical-binding: t; -*-
;; Run: emacs --batch -Q -L lisp -L tests -l tests/tuned-org-indent-bench.el
;; Optional: TUNED_ORG_INDENT_BYTES (default 2000000), TUNED_ORG_INDENT_RUNS (default 3).

(require 'tuned-org-indent-kit)

(defun tuned-org-indent-bench--time (thunk)
  (garbage-collect)
  (let ((t0 (float-time))) (funcall thunk) (- (float-time) t0)))

(let* ((bytes (string-to-number (or (getenv "TUNED_ORG_INDENT_BYTES") "2000000")))
       (runs (string-to-number (or (getenv "TUNED_ORG_INDENT_RUNS") "3")))
       (file (expand-file-name "tuned-org-indent-sample.org" temporary-file-directory))
       lines)
  (with-temp-file file (tuned-org-indent-kit-generate bytes))
  (with-current-buffer (find-file-noselect file)
    (setq lines (count-lines (point-min) (point-max)))
    (let ((inhibit-message t)) (org-mode) (org-indent-mode 1))
    (org-indent-remove-properties (point-min) (point-max))
    (message "sample: %d bytes, %d lines" (buffer-size) lines)
    (let ((orig-t most-positive-fixnum) (tuned-t most-positive-fixnum)
          orig-snap tuned-snap)
      (dotimes (_ runs)
        (tuned-org-indent-mode -1)
        (setq orig-t (min orig-t (tuned-org-indent-bench--time
                                  (lambda () (org-indent-remove-properties (point-min) (point-max))
                                    (org-indent-add-properties (point-min) (point-max))))))
        (setq orig-snap (tuned-org-indent-kit-snapshot))
        (tuned-org-indent-mode 1)
        (setq tuned-t (min tuned-t (tuned-org-indent-bench--time
                                    (lambda () (org-indent-remove-properties (point-min) (point-max))
                                      (org-indent-add-properties (point-min) (point-max))))))
        (setq tuned-snap (tuned-org-indent-kit-snapshot)))
      (let ((bad (tuned-org-indent-kit-diff orig-snap tuned-snap)))
        (message "org-indent       : %.3f s" orig-t)
        (message "tuned-org-indent : %.3f s" tuned-t)
        (message "speedup          : %.1fx" (/ orig-t tuned-t))
        (message "lines differing  : %d of %d %s" (length bad) lines
                 (if bad (format "(first: %S)" (seq-take bad 10)) "(identical)"))))))
