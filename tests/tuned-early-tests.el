;;; tuned-early-tests.el --- tests for the early startup recorder -*- lexical-binding: t; -*-

;; WP5e of doc/quality-test-plan.md.  The module is loaded by early-init.el,
;; so these tests require it directly and drive the recorder with bound
;; times; they never start a child Emacs.

;;; Code:

(require 'ert)
(require 'cl-lib)
(require 'seq)
(require 'tuned-early)

;; The real profile stub gives this a value, which makes it special;
;; `tuned-early' only declares it, so a let binding here needs the value form.
(defvar tuned-root "")

(defconst tuned-early-test--root
  (file-name-as-directory
   (expand-file-name ".." (file-name-directory
                              (or load-file-name buffer-file-name))))
  "The tuned-emacs checkout, captured while this file is loaded.")

(defun tuned-early-test--times (seconds)
  "Return (BEFORE . AFTER) around a start that took SECONDS."
  (let ((before (float-time)))
    (cons before (time-add before (seconds-to-time seconds)))))

(ert-deftest tuned-early-slow-start-writes-the-longest-stretches ()
  "A slow start writes the log, the gaps and our source files."
  (let* ((directory (make-temp-file "tuned-early-test-" t))
         (log (expand-file-name "startup-slow.log" directory))
         (times (tuned-early-test--times 5.0))
         (before-init-time (car times))
         (after-init-time (cdr times))
         (user-emacs-directory directory)
         (tuned-root tuned-early-test--root)
         ;; Keep the report to the log path: the native-comp caches of this
         ;; batch Emacs need not have files behind their hash entries.
         (comp-loaded-comp-units-h (make-hash-table :test #'equal))
         (native-comp-eln-load-path nil)
         (comp-native-version-dir nil)
         (tuned-slow-start-seconds 3)
         (tuned--start-loads
          (list (cons (+ (car times) 1.0)
                      (expand-file-name "lisp/tuned-core.el" tuned-root))
                (cons (+ (car times) 2.0)
                      (expand-file-name "lisp/tuned-early.el" tuned-root)))))
    (unwind-protect
        (progn
          (should (equal (tuned--slow-start-report log) log))
          (should (file-exists-p log))
          (should-not (memq #'tuned--note-load after-load-functions))
          (with-temp-buffer
            (insert-file-contents log)
            (let ((text (buffer-string)))
              (should (string-match-p "init 5.00 s" text))
              (should (string-match-p "Longest stretches" text))
              (should (string-match-p "Our files loaded from source" text))
              (should (string-match-p "tuned-core.el" text)))))
      (delete-directory directory t))))

(ert-deftest tuned-early-fast-start-drops-the-record ()
  "A start under the threshold writes nothing and still removes the hook."
  (let* ((directory (make-temp-file "tuned-early-test-" t))
         (log (expand-file-name "startup-slow.log" directory))
         (times (tuned-early-test--times 0.2))
         (before-init-time (car times))
         (after-init-time (cdr times))
         (user-emacs-directory directory)
         (tuned-slow-start-seconds 3)
         (tuned--start-loads nil))
    (unwind-protect
        (progn
          (should-not (tuned--slow-start-report log))
          (should-not (file-exists-p log))
          (should-not (memq #'tuned--note-load after-load-functions)))
      (delete-directory directory t))))

;; `load' is told to skip only unchanging directories that lack the file.
;; Where `regexp-opt' is not preloaded, listing the directories loads it, and
;; that load must not ask the filter again.
(ert-deftest tuned-early-load-path-filter-loads-its-own-library ()
  (skip-unless (fboundp 'load-path-filter-cache-directory-files))
  (let ((lisp (file-name-directory (locate-library "tuned-early")))
        (form '(progn
                 (setq load-prefer-newer t)
                 (setq features (delq 'regexp-opt features))
                 (fmakunbound 'regexp-opt)
                 (autoload 'regexp-opt "regexp-opt")
                 (require 'tuned-early)
                 (require 'thingatpt)
                 (require 'ring)
                 (require 'bytecomp))))
    (should (zerop (call-process
                    (expand-file-name invocation-name invocation-directory)
                    nil nil nil "-Q" "--batch" "-L" lisp
                    "--eval" (prin1-to-string form))))))

(ert-deftest tuned-early-load-path-filter-keeps-what-load-needs ()
  (skip-unless (fboundp 'load-path-filter-cache-directory-files))
  (let* ((root (file-name-as-directory (make-temp-file "tuned-early-path-" t)))
         (builtin (expand-file-name "emacs/" root))
         (with (expand-file-name "has" builtin))
         (without (expand-file-name "lacks" builtin))
         (own (expand-file-name "own" root))
         (lisp-directory builtin)
         (load-path-filter--cache nil))
    (defvar load-path-filter--cache)
    (unwind-protect
        (progn
          (mapc (lambda (dir) (make-directory dir t)) (list with without own))
          (write-region "" nil (expand-file-name "tuned-x.el" with) nil 'silent)
          (let ((path (list own without with))
                (suffixes '(".elc" ".el")))
            (should (equal (list own with)
                           (tuned-early--filter-load-path path "tuned-x" suffixes)))
            ;; A file written later into a directory of one's own is found:
            ;; that directory is never skipped.
            (should (equal (list own)
                           (tuned-early--filter-load-path path "tuned-y" suffixes)))
            (write-region "" nil (expand-file-name "tuned-y.el" own) nil 'silent)
            (let ((load-path path)
                  (load-path-filter-function #'tuned-early--filter-load-path))
              (should (load "tuned-y" t t)))))
      (delete-directory root t))))

;; The model is lean/Tuned/StartupLoads.lean: a call loads nothing, and
;; `comp-run', whoever loads it, does not bring the compiler back.
(ert-deftest tuned-early-native-compile-queue-loads-no-compiler ()
  (let ((lisp (file-name-directory (locate-library "tuned-early")))
        (form '(progn
                 (setq load-prefer-newer t)
                 (require 'tuned-early)
                 (native--compile-async nil)
                 (prin1 (featurep 'comp-run))
                 (require 'comp-run)
                 (prin1 (and (advice-member-p #'ignore 'native--compile-async) t))
                 (prin1 (native--compile-async "no-such-file.el")))))
    (with-temp-buffer
      (should (zerop (call-process
                      (expand-file-name invocation-name invocation-directory)
                      nil (list t nil) nil "-Q" "--batch" "-L" lisp
                      "--eval" (prin1-to-string form))))
      (should (equal (buffer-string) "niltnil")))))

(provide 'tuned-early-tests)
;;; tuned-early-tests.el ends here
