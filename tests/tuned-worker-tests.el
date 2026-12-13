;;; tuned-worker-tests.el --- tests for the worker's JSON cache -*- lexical-binding: t; -*-

;; Run: emacs -Q --batch -L lisp -L tests -l tests/tuned-worker-tests.el -f ert-run-tests-batch-and-exit
;;
;; The writer, reader and validation are tested on a temporary file and a
;; probe command.  No child Emacs starts: `tuned-async-run' is stubbed.

;;; Code:

(require 'ert)
(require 'cl-lib)
(require 'tuned-worker)

(defmacro tuned-worker-tests--in-folder (folder &rest body)
  "Run BODY with FOLDER bound to a new temporary folder, removed afterwards."
  (declare (indent 1))
  `(let ((,folder (make-temp-file "tuned-worker-test-" t)))
     (unwind-protect (progn ,@body)
       (delete-directory ,folder t))))

(defun tuned-worker-tests--probe (folder &optional text)
  "Write and load a probe source in FOLDER, with an extra TEXT line; return its path."
  (let ((file (expand-file-name "probe.el" folder)))
    (with-temp-file file
      (insert ";;; probe.el --- probe -*- lexical-binding: t; -*-\n"
              "(defun tuned-worker-test-probe () \"Probe doc.\\n\\nMore.\" 1)\n"
              (or text "")
              "(provide 'probe)\n"))
    (load file nil 'nomessage)
    file))

(ert-deftest tuned-worker-round-trip-seeds-a-fresh-cache ()
  "A written file is read back and seeds a cache with the same doc line."
  (tuned-worker-tests--in-folder folder
    (tuned-worker-tests--probe folder)
    (let ((json (expand-file-name "cache.json" folder))
          (cache (make-hash-table :test 'eq)))
      (should (= 1 (tuned-worker-write json '((tuned-worker-test-probe . "Probe doc.")))))
      (let ((data (tuned-worker--read json)))
        (should (tuned-worker--fresh-p data))
        (should (= 1 (tuned-worker-seed data cache))))
      (should (equal "Probe doc." (cdr (gethash 'tuned-worker-test-probe cache))))
      (should (eq (symbol-function 'tuned-worker-test-probe)
                  (car (gethash 'tuned-worker-test-probe cache)))))))

(ert-deftest tuned-worker-stale-file-stamp-is-not-used ()
  "When the defining file changes after the write, its rows are ignored."
  (tuned-worker-tests--in-folder folder
    (let* ((file (tuned-worker-tests--probe folder))
           (json (expand-file-name "cache.json" folder))
           (cache (make-hash-table :test 'eq)))
      (tuned-worker-write json '((tuned-worker-test-probe . "Probe doc.")))
      (with-temp-buffer
        (insert ";; a later edit\n")
        (let ((coding-system-for-write 'utf-8-unix))
          (append-to-file (point-min) (point-max) file)))
      (should (= 0 (tuned-worker-seed (tuned-worker--read json) cache)))
      (should-not (gethash 'tuned-worker-test-probe cache)))))

(ert-deftest tuned-worker-keeps-an-entry-already-in-the-cache ()
  "A doc line the process already has is not replaced by the file's."
  (tuned-worker-tests--in-folder folder
    (tuned-worker-tests--probe folder)
    (let* ((json (expand-file-name "cache.json" folder))
           (cache (make-hash-table :test 'eq))
           (live (cons (symbol-function 'tuned-worker-test-probe) "Live doc.")))
      (tuned-worker-write json '((tuned-worker-test-probe . "Probe doc.")))
      (puthash 'tuned-worker-test-probe live cache)
      (should (= 0 (tuned-worker-seed (tuned-worker--read json) cache)))
      (should (eq live (gethash 'tuned-worker-test-probe cache))))))

(ert-deftest tuned-worker-unparsable-or-wrong-format-is-ignored ()
  "Bad JSON, another format number and a huge file are all ignored."
  (tuned-worker-tests--in-folder folder
    (let ((bad (expand-file-name "bad.json" folder))
          (other (expand-file-name "other.json" folder))
          (big (expand-file-name "big.json" folder)))
      (with-temp-file bad (insert "{ not json"))
      (should-not (tuned-worker--read bad))
      (with-temp-file other (insert "{\"format\": 99, \"fingerprint\": \"x\", \"docs\": []}"))
      (should-not (tuned-worker--read other))
      (with-temp-file big (insert "{\"format\": 1, \"fingerprint\": \"x\", \"docs\": []}"))
      (let ((tuned-worker--max-bytes 10))
        (should-not (tuned-worker--read big)))
      (should-not (tuned-worker--read (expand-file-name "missing.json" folder))))))

(ert-deftest tuned-worker-skips-rows-of-the-wrong-shape ()
  "Rows with a wrong length, type or a relative path, or an unknown command, are skipped."
  (let ((cache (make-hash-table :test 'eq)))
    (should-not (tuned-worker--valid-row-p '("car" "doc" "/x.el" 1)))
    (should-not (tuned-worker--valid-row-p '("car" 3 "/x.el" 1 2)))
    (should-not (tuned-worker--valid-row-p '("car" "doc" "relative.el" 1 2)))
    (should (tuned-worker--valid-row-p '("car" "doc" "/x.el" 1 2)))
    (should (= 0 (tuned-worker-seed
                  (list :docs (list (list "no-such-command-xyz" "d" "/x.el" 1 2)
                                    '("car" "doc" "/x.el" 1))
                        :format tuned-worker-format)
                  cache)))
    (should (= 0 (hash-table-count cache)))))

(ert-deftest tuned-worker-fingerprint-follows-the-file-content ()
  "The fingerprint changes when a profile file changes, and not otherwise."
  (tuned-worker-tests--in-folder folder
    (let ((file (expand-file-name "a.el" folder)))
      (with-temp-file file (insert "one\n"))
      (let ((before (tuned-worker-fingerprint (list file))))
        (should (equal before (tuned-worker-fingerprint (list file))))
        (with-temp-file file (insert "one, changed\n"))
        (should-not (equal before (tuned-worker-fingerprint (list file))))))))

(ert-deftest tuned-worker-a-stale-fingerprint-is-not-fresh ()
  "A cache written for another profile is not treated as fresh."
  (should-not (tuned-worker--fresh-p (list :format tuned-worker-format
                                           :fingerprint "not-this-profile"
                                           :docs nil))))

(ert-deftest tuned-worker-starts-one-child-per-session ()
  "A second start in the same session does not start another child."
  (let ((starts 0)
        (tuned-worker--attempted nil)
        (tuned-worker--process nil))
    (cl-letf (((symbol-function 'tuned-async-run)
               (lambda (&rest _) (cl-incf starts) 'child)))
      (tuned-worker-start)
      (tuned-worker-start)
      (should (= 1 starts)))))

(ert-deftest tuned-worker-a-failed-child-is-not-retried-this-session ()
  "A child that exits non-zero is reported, and not started again this session."
  (let ((starts 0) (messages nil)
        (tuned-worker--attempted nil)
        (tuned-worker--process nil))
    (cl-letf (((symbol-function 'tuned-async-run)
               (lambda (&rest _) (cl-incf starts) 'child))
              ((symbol-function 'message)
               (lambda (fmt &rest args) (push (apply #'format fmt args) messages))))
      (tuned-worker-start)
      (tuned-worker--finished 1)
      (tuned-worker-start)
      (should (= 1 starts))
      (should (string-match-p "not written" (car messages))))))

(ert-deftest tuned-worker-child-never-starts-a-child ()
  "In the child itself, the idle step does nothing."
  (let ((starts 0))
    (cl-letf (((symbol-function 'tuned-worker-child-p) (lambda () t))
              ((symbol-function 'tuned-worker-start)
               (lambda () (cl-incf starts))))
      (let ((noninteractive nil))
        (tuned-worker--idle)))
    (should (= 0 starts))))

(ert-deftest tuned-worker-stamp-works-without-a-table ()
  "The table of stamps is optional."
  (let ((file (make-temp-file "tuned-worker-stamp-")))
    (unwind-protect
        (progn
          (should (tuned-worker--stamp file))
          (should (equal (tuned-worker--stamp file)
                         (tuned-worker--stamp
                          file (make-hash-table :test 'equal)))))
      (delete-file file))))

(provide 'tuned-worker-tests)
;;; tuned-worker-tests.el ends here
