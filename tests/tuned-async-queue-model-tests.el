;;; tuned-async-queue-model-tests.el --- differential queue check -*- lexical-binding: t; -*-

;; Run: emacs -Q --batch -L lisp -L tests \
;;        -l tests/tuned-async-queue-model-tests.el -f ert-run-tests-batch-and-exit
;;
;; The Lean model in ../lean and the Lisp queue run the same random
;; operation traces, and the observed states must be equal.  The Lean
;; executable is built by `lake build'; when `lake' is not on PATH the test
;; is skipped (the CI Lean job runs it with Lean installed).

;;; Code:

(require 'ert)
(require 'cl-lib)
(require 'seq)
(require 'subr-x)
(require 'tuned-async)

(defconst tuned-async-queue-model--lean-dir
  (expand-file-name "../lean"
                    (file-name-directory (or load-file-name buffer-file-name)))
  "The directory of the Lean project.")

(defun tuned-async-queue-model--require-lake ()
  "Fail when Lean is required but `lake' is missing; skip otherwise."
  (unless (executable-find "lake")
    (if (getenv "TUNED_REQUIRE_LEAN")
        (ert-fail "lake is required (TUNED_REQUIRE_LEAN) but is not on PATH")
      (ert-skip "lake is not on PATH; the Lean CI job runs this test"))))

(defun tuned-async-queue-model--assert-source (feature)
  "In CI, refuse to test FEATURE when it was loaded from byte code."
  (when (getenv "TUNED_REQUIRE_LEAN")
    (let ((file (symbol-file feature 'defun)))
      (when (and file (string-suffix-p ".elc" file))
        (ert-fail (format "%s was loaded from %s, not source" feature file))))))

(defconst tuned-async-queue-model--traces 60
  "How many random traces the check runs.")

(defconst tuned-async-queue-model--length 8
  "How many operations each trace has.")

(defconst tuned-async-queue-model--seed 20261212
  "The LCG seed; keep it fixed so a failure can be replayed.")

(defconst tuned-async-queue-model--handwritten
  '("p1 p2 k p3 s"
    "p1 p2 k p3 s f"
    "p1 k q2 s"
    "q1 q2 q3"
    "p1 q2 f"
    "q1 p2"
    "p1 q2 k q3 s"
    "p1 p2 c q3")
  "Traces for the paths a random sequence rarely reaches: a job queued
during a polite stop, a synchronous DONE, and a clear followed by a sync
job.")

(defun tuned-async-queue-model--next (state)
  "Return (VALUE . NEXT-STATE) from the LCG STATE."
  (let ((next (logand (+ (* state 1103515245) 12345) #x7fffffff)))
    (cons next next)))

(defun tuned-async-queue-model--trace (state)
  "Return (TRACE . NEXT-STATE) for one random trace."
  (let ((ops nil)
        (next-id 1)
        (state state))
    (dotimes (_ tuned-async-queue-model--length)
      (let* ((step (tuned-async-queue-model--next state))
             (value (car step))
             (bucket (mod value 100)))
        (setq state (cdr step))
        (cond
         ((< bucket 35)
          (push (format "p%d" next-id) ops)
          (cl-incf next-id))
         ((< bucket 45)
          (push (format "q%d" next-id) ops)
          (cl-incf next-id))
         ((< bucket 65) (push "f" ops))
         ((< bucket 75) (push "c" ops))
         ((< bucket 90) (push "k" ops))
         (t (push "s" ops)))))
    (cons (mapconcat #'identity (nreverse ops) " ") state)))

(defun tuned-async-queue-model--traces-list ()
  "Return the fixed list of random traces."
  (let ((state tuned-async-queue-model--seed)
        (traces nil))
    (dotimes (_ tuned-async-queue-model--traces)
      (let ((trace (tuned-async-queue-model--trace state)))
        (push (car trace) traces)
        (setq state (cdr trace))))
    (nreverse traces)))

(defun tuned-async-queue-model--render-list (items)
  "Render ITEMS as the Lean executable does."
  (if items (mapconcat #'number-to-string items ",") "-"))

(defun tuned-async-queue-model--render-option (item)
  "Render ITEM as the Lean executable does."
  (if item (number-to-string item) "-"))

(defun tuned-async-queue-model--observe (key started drains job-id proc-id)
  "Render the real queue's state for KEY."
  (let* ((entry (assoc key tuned-async--queue-table))
         (waiting (mapcar (lambda (cell) (gethash (car cell) job-id))
                          (nth 1 entry)))
         (running (gethash (tuned-async-queue-running key) proc-id))
         (stopping (gethash (cdr (assoc key tuned-async--queue-stopping))
                            proc-id)))
    (string-join
     (list (format "started=%s" (tuned-async-queue-model--render-list started))
           (format "waiting=%s" (tuned-async-queue-model--render-list waiting))
           (format "running=%s" (tuned-async-queue-model--render-option running))
           (format "stopping=%s" (tuned-async-queue-model--render-option stopping))
           (format "busy=%d" (if (tuned-async-queue-busy-p key) 1 0))
           (format "drains=%d" drains))
     ";")))

(defun tuned-async-queue-model--settle (proc)
  "Let PROC die and the queue handlers run."
  (let ((deadline (+ (float-time) 5)))
    (while (and proc (process-live-p proc) (< (float-time) deadline))
      (accept-process-output nil 0.01)))
  ;; The sentinel, finally handlers and the queue loop may need more turns.
  (dotimes (_ 3) (accept-process-output nil 0.01)))

(defun tuned-async-queue-model--run-trace (trace index)
  "Run TRACE in the real queue and return its observation."
  (let* ((key (cons index 'model))
         (job-id (make-hash-table :test #'eq))
         (proc-id (make-hash-table :test #'eq))
         (started nil)
         (drains 0)
         (procs nil))
    (unwind-protect
        (cl-letf (((symbol-function 'tuned-async-interrupt)
                   ;; Keep the polite-stop window open and deterministic.
                   (lambda (proc)
                     (process-put proc 'tuned-async-status 'cancelled)
                     proc)))
          (dolist (tok (split-string trace " " t))
            (cond
             ((string-prefix-p "p" tok)
              (let* ((id (string-to-number (substring tok 1)))
                     (job (lambda (done)
                            (let ((proc (tuned-async-start
                                         '("sh" "-c" "read x")
                                         :keep-input t)))
                              (push proc procs)
                              (puthash proc id proc-id)
                              (setq started (append started (list id)))
                              (tuned-async-finally
                               proc (lambda (_p) (funcall done)))
                              proc))))
                (puthash job id job-id)
                (tuned-async-queue-push
                 key job (lambda () (cl-incf drains)))))
             ((string-prefix-p "q" tok)
              ;; A job that calls DONE on the spot and returns no process:
              ;; the queue loop must continue with the next job.
              (let* ((id (string-to-number (substring tok 1)))
                     (job (lambda (done)
                            (setq started (append started (list id)))
                            (funcall done)
                            nil)))
                (puthash job id job-id)
                (tuned-async-queue-push
                 key job (lambda () (cl-incf drains)))))
             ((equal tok "f")
              (let ((proc (tuned-async-queue-running key)))
                (when (processp proc)
                  (tuned-async-send proc "\n")
                  (tuned-async-queue-model--settle proc))))
             ((equal tok "c")
              (let ((proc (tuned-async-queue-running key)))
                (tuned-async-queue-clear key)
                (tuned-async-queue-model--settle proc)))
             ((equal tok "k")
              (tuned-async-queue-clear key t))
             ((equal tok "s")
              (let ((proc (cdr (assoc key tuned-async--queue-stopping))))
                (when (processp proc)
                  (tuned-async-send proc "\n")
                  (tuned-async-queue-model--settle proc))))))
          (tuned-async-queue-model--observe
           key started drains job-id proc-id))
      (dolist (proc procs)
        (when (process-live-p proc) (delete-process proc)))
      (accept-process-output nil 0.02)
      (setq tuned-async--queue-table
            (assoc-delete-all key tuned-async--queue-table))
      (setq tuned-async--queue-stopping
            (seq-remove (lambda (cell) (equal (car cell) key))
                        tuned-async--queue-stopping))
      (when (hash-table-p tuned-async--queue-active)
        (remhash key tuned-async--queue-active))
      (when (hash-table-p tuned-async--queue-resume)
        (remhash key tuned-async--queue-resume)))))

(defun tuned-async-queue-model--lean-output (traces)
  "Return the Lean executable's observations for TRACES."
  (let ((file (make-temp-file "tuned-queue-traces" nil ".txt")))
    (unwind-protect
        (progn
          (with-temp-file file
            (insert (mapconcat #'identity traces "\n") "\n"))
          (let ((default-directory tuned-async-queue-model--lean-dir)
                (errors (generate-new-buffer " *async-queue-check-stderr*")))
            (unwind-protect
                (with-temp-buffer
                  (let ((proc (make-process
                               :name "async-queue-check"
                               :buffer (current-buffer)
                               :stderr errors
                               :sentinel #'ignore
                               :command (list "lake" "exe" "async-queue-check"
                                              file))))
                    (while (process-live-p proc)
                      (accept-process-output proc 0.1))
                    (unless (eq (process-exit-status proc) 0)
                      (ert-fail
                       (format "lake exe failed (%s): %s"
                               (process-exit-status proc)
                               (with-current-buffer errors (buffer-string)))))
                    (split-string (buffer-string) "\n" t)))
              (let ((kill-buffer-query-functions nil))
                (kill-buffer errors)))))
      (delete-file file))))

(ert-deftest tuned-async-queue-model-agrees-with-the-lisp ()
  "The Lean queue model and the Lisp queue observe the same states."
  (tuned-async-queue-model--require-lake)
  (tuned-async-queue-model--assert-source 'tuned-async)
  (let ((traces (append tuned-async-queue-model--handwritten
                        (tuned-async-queue-model--traces-list))))
    (let ((expected (tuned-async-queue-model--lean-output traces))
          (actual nil))
      (cl-loop for trace in traces
               for index from 0
               do (push (cons trace
                              (tuned-async-queue-model--run-trace trace index))
                        actual))
      (setq actual (nreverse actual))
      (cl-loop for (trace . observed) in actual
               for want in expected
               for index from 0
               unless (equal observed want)
               do (ert-fail
                   (format "trace %d %S\n  Lean: %s\n  Lisp: %s"
                           index trace want observed))))))

(provide 'tuned-async-queue-model-tests)
;;; tuned-async-queue-model-tests.el ends here
