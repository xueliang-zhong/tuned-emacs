;;; tuned-find-file-tests.el --- tests for opening files without waiting for git -*- lexical-binding: t; -*-

;; Run: emacs -Q --batch -L tuned-emacs/lisp -L tuned-emacs/tests \
;;        -l tuned-emacs/tests/tuned-find-file-tests.el -f ert-run-tests-batch-and-exit

(require 'ert)
(require 'cl-lib)
(require 'tuned-find-file)

(defmacro tuned-find-file-tests-with-file (var &rest body)
  "Run BODY with VAR a temporary file, killed afterwards."
  (declare (indent 1))
  `(let ((,var (make-temp-file "tuned-find-file-test" nil ".el")))
     (unwind-protect
         (progn
           (with-temp-file ,var (insert ";;; probe -*- lexical-binding: t; -*-\n"))
           ,@body)
       (dolist (buffer (buffer-list))
         (when (equal (buffer-local-value 'buffer-file-name buffer) ,var)
           (kill-buffer buffer)))
       (delete-file ,var))))

(ert-deftest tuned-find-file-does-not-refresh-vc-while-opening ()
  "The open itself never calls `vc-refresh-state', the slow part of find-file."
  (tuned-find-file-tests-with-file file
    (let ((calls 0))
      (cl-letf (((symbol-function 'vc-refresh-state) (lambda () (cl-incf calls))))
        (tuned-find-file file))
      (should (= 0 calls))
      ;; On Windows the temp folder has a short and a long name: compare files, not strings.
      (should (file-equal-p file (buffer-file-name (current-buffer)))))))

(ert-deftest tuned-find-file-refreshes-vc-once-when-idle ()
  "The VC state is refreshed once, in the opened buffer, after the idle delay."
  (tuned-find-file-tests-with-file file
    (let ((scheduled nil) (calls 0))
      (cl-letf (((symbol-function 'vc-refresh-state) (lambda () (cl-incf calls)))
                ((symbol-function 'run-with-idle-timer)
                 (lambda (secs repeat fn &rest args)
                   (setq scheduled (list secs repeat fn args)))))
        (let ((buffer (tuned-find-file file)))
          (should (= tuned-find-file-vc-delay (nth 0 scheduled)))
          (should-not (nth 1 scheduled))
          (apply (nth 2 scheduled) (nth 3 scheduled))
          (should (= 1 calls))
          (should (eq buffer (car (nth 3 scheduled)))))))))

(ert-deftest tuned-find-file-keeps-the-global-hook ()
  "Only this one open skips the VC refresh: the global hook is unchanged afterwards."
  (tuned-find-file-tests-with-file file
    (let ((before (copy-sequence find-file-hook)))
      (cl-letf (((symbol-function 'run-with-idle-timer) #'ignore))
        (tuned-find-file file))
      (should (equal before find-file-hook))
      (should (memq 'vc-refresh-state find-file-hook)))))

(ert-deftest tuned-find-file-skips-a-buffer-that-no-longer-visits-a-file ()
  "An idle refresh for a buffer that was killed or lost its file does nothing."
  (let ((calls 0))
    (cl-letf (((symbol-function 'vc-refresh-state) (lambda () (cl-incf calls))))
      (tuned-find-file--refresh-vc (generate-new-buffer " not-a-file"))
      (tuned-find-file--refresh-vc (get-buffer-create "dead"))
      (kill-buffer "dead"))
    (should (= 0 calls))))

(ert-deftest tuned-find-file-noselect-does-not-refresh-vc-while-reading ()
  "Reading a file for later (a preview, a restore) skips the VC refresh too."
  (tuned-find-file-tests-with-file file
    (let ((calls 0) buffer)
      (cl-letf (((symbol-function 'vc-refresh-state) (lambda () (cl-incf calls)))
                ((symbol-function 'run-with-idle-timer) #'ignore))
        (setq buffer (tuned-find-file-noselect file)))
      (should (= 0 calls))
      (should (file-equal-p file (buffer-local-value 'buffer-file-name buffer)))
      (should (memq 'vc-refresh-state find-file-hook))
      (kill-buffer buffer))))

(provide 'tuned-find-file-tests)
;;; tuned-find-file-tests.el ends here
