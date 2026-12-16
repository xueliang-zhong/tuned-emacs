;;; tuned-git-gutter-tests.el --- the change signs -*- lexical-binding: t; -*-

;; The diff is checked against a plain dynamic programme, the whole mode
;; against real repositories.  The comparison with the Lean model is
;; `tuned-pure-model-gutter-agrees'.

;;; Code:

(require 'ert)
(require 'cl-lib)
(require 'seq)
(require 'subr-x)
(require 'tuned-git-gutter)
(require 'tuned-async)
(require 'tuned-git-core)
(require 'tuned-git-test-kit)

;;; The diff

(defun tuned-git-gutter-test--diff (old new &optional cap)
  "Return the hunks between the texts OLD and NEW, with at most CAP changes."
  (let ((a (generate-new-buffer " *gutter-a*"))
        (b (generate-new-buffer " *gutter-b*")))
    (unwind-protect
        (progn
          (with-current-buffer a (insert old))
          (with-current-buffer b (insert new))
          (tuned-git-gutter--diff a b (or cap 400)))
      (kill-buffer a)
      (kill-buffer b))))

(ert-deftest tuned-git-gutter-diff-finds-each-kind-of-change ()
  (should (equal (tuned-git-gutter-test--diff "a\nb\n" "a\nb\n") nil))
  (should (equal (tuned-git-gutter-test--diff "a\nc\n" "a\nb\nc\n") '((1 0 1 1))))
  (should (equal (tuned-git-gutter-test--diff "a\nb\nc\n" "a\nB\nc\n") '((1 1 1 1))))
  (should (equal (tuned-git-gutter-test--diff "a\nb\nc\n" "a\nc\n") '((1 1 1 0))))
  (should (equal (tuned-git-gutter-test--diff "" "a\n") '((0 0 0 1))))
  (should (equal (tuned-git-gutter-test--diff "a\n" "") '((0 1 0 0))))
  (should (equal (tuned-git-gutter-test--diff "中文\n行\n" "中文\n列\n") '((1 1 1 1)))))

(ert-deftest tuned-git-gutter-diff-sees-the-final-newline-and-case ()
  "A lost last newline and a change of case are changes, whatever the user's
`case-fold-search'."
  (should (equal (tuned-git-gutter-test--diff "a\nb\n" "a\nb") '((1 1 1 1))))
  (let ((case-fold-search t))
    (should (equal (tuned-git-gutter-test--diff "a\n" "A\n") '((0 1 0 1))))))

(ert-deftest tuned-git-gutter-diff-past-the-cap-is-one-change ()
  (should (equal (tuned-git-gutter-test--diff "x\n1\n2\n3\ny\n" "x\n4\n2\n5\ny\n" 2)
                 '((1 3 1 3))))
  (should (equal (tuned-git-gutter-test--diff "x\ny\n" "x\n1\n2\n3\ny\n" 2)
                 '((1 0 1 3)))))

(ert-deftest tuned-git-gutter-diff-ignores-narrowing ()
  (let ((a (generate-new-buffer " *gutter-a*"))
        (b (generate-new-buffer " *gutter-b*")))
    (unwind-protect
        (progn
          (with-current-buffer a (insert "a\nb\nc\n"))
          (with-current-buffer b
            (insert "a\nb\nC\n")
            (narrow-to-region 1 3))
          (should (equal (tuned-git-gutter--diff a b 400) '((2 1 2 1)))))
      (kill-buffer a)
      (kill-buffer b))))

(defun tuned-git-gutter-test--distance (a b)
  "Return the lines deleted plus inserted between the lists A and B, slowly."
  (let ((row (make-vector (1+ (length b)) 0)))
    (dolist (x a)
      (let ((corner 0) (j 0))
        (dolist (y b)
          (setq j (1+ j))
          (let ((above (aref row j)))
            (aset row j (if (equal x y) (1+ corner) (max above (aref row (1- j)))))
            (setq corner above)))))
    (- (+ (length a) (length b)) (* 2 (aref row (length b))))))

(ert-deftest tuned-git-gutter-diff-is-shortest-and-rebuilds-the-text ()
  "Random texts: the hunks turn the old lines into the new ones, and change
no more lines than a dynamic programme does."
  (random "tuned-git-gutter")
  (dotimes (_ 400)
    (cl-flet ((lines () (cl-loop repeat (random 14)
                                 collect (nth (random 4) '("a\n" "b\n" "c\n" "\n")))))
      (let* ((old (lines))
             (new (lines))
             (hunks (tuned-git-gutter-test--diff (string-join old) (string-join new)))
             (at 0)
             rebuilt)
        (pcase-dolist (`(,start ,length ,from ,count) hunks)
          (setq rebuilt (append rebuilt
                                (seq-subseq old at start)
                                (seq-subseq new from (+ from count)))
                at (+ start length)))
        (should (equal (append rebuilt (nthcdr at old)) new))
        (should (= (cl-loop for hunk in hunks sum (+ (nth 1 hunk) (nth 3 hunk)))
                   (tuned-git-gutter-test--distance old new)))))))

(ert-deftest tuned-git-gutter-signs-mark-the-line-after-a-deletion ()
  (should (equal (tuned-git-gutter--signs '((1 1 1 0)) 3) '((1 . delete))))
  (should (equal (tuned-git-gutter--signs '((3 1 3 0)) 3) '((2 . delete))))
  (should (equal (tuned-git-gutter--signs '((0 1 0 0)) 0) '((0 . delete))))
  (should (equal (tuned-git-gutter--signs '((0 0 0 2) (3 1 5 1)) 9)
                 '((0 . add) (1 . add) (5 . change))))
  (should (equal (tuned-git-gutter--signs '((0 0 0 9)) 9 2) '((0 . add) (1 . add)))))

;;; In a repository

(defun tuned-git-gutter-test--settle ()
  "Run the pending look and wait for git, as the idle timer and Emacs would."
  (let ((end (+ (float-time) 10)))
    (when tuned-git-gutter--timer (cancel-timer tuned-git-gutter--timer))
    (tuned-git-gutter--run)
    (while (and tuned-git-gutter--asked (< (float-time) end))
      (accept-process-output nil 0.02))
    (should-not tuned-git-gutter--asked)))

(defun tuned-git-gutter-test--signs ()
  "Return this buffer's signs as (LINE . KIND), lines from 1."
  (mapcar (lambda (overlay)
            (cons (line-number-at-pos (overlay-start overlay) t)
                  (overlay-get overlay 'tuned-git-gutter-kind)))
          tuned-git-gutter--overlays))

(defmacro tuned-git-gutter-test--with-file (content &rest body)
  "Run BODY in a buffer visiting a committed file of CONTENT, the mode on."
  (declare (indent 1))
  `(let* ((repo (file-name-as-directory (make-temp-file "tuned-gutter-" t)))
          ;; Windows Emacs passes only its ANSI code page on a command line,
          ;; so there the name stays in ASCII.
          (file (expand-file-name (if (eq system-type 'windows-nt)
                                      "some file.txt"
                                    "some file 中.txt")
                                  repo))
          (process-environment (tuned-git-test--environment))
          (vc-handled-backends nil)
          (tuned-git-gutter--pending nil)
          buffer)
     (unwind-protect
         (progn
           (tuned-git-test--run-ok repo "init" "-q")
           (let ((coding-system-for-write 'utf-8-unix))
             (write-region ,content nil file nil 'silent))
           (tuned-git-test--run-ok repo "add" ".")
           (tuned-git-test--run-ok repo "commit" "-qm" "one")
           (tuned-git-gutter-mode 1)
           (setq buffer (find-file-noselect file))
           (with-current-buffer buffer
             (set-buffer-file-coding-system 'utf-8-unix)
             (set-buffer-modified-p nil)
             ,@body))
       (tuned-git-gutter-mode -1)
       (when (buffer-live-p buffer)
         (with-current-buffer buffer (set-buffer-modified-p nil))
         (kill-buffer buffer))
       (delete-directory repo t))))

(ert-deftest tuned-git-gutter-opening-a-file-starts-nothing ()
  "The visit only notes the buffer: no process before the idle timer."
  (tuned-git-gutter-test--with-file "a\n"
    (should (memq buffer tuned-git-gutter--pending))
    (should (timerp tuned-git-gutter--timer))
    (should-not tuned-git-gutter--asked)
    (should-not (get-buffer-process buffer))))

(ert-deftest tuned-git-gutter-follows-edits-without-another-process ()
  (tuned-git-gutter-test--with-file "a\nb\nc\nd\n"
    (tuned-git-gutter-test--settle)
    (should-not (tuned-git-gutter-test--signs))
    (goto-char (point-min))
    (forward-line 1)
    (insert "new\n")
    (should (timerp tuned-git-gutter--timer))
    (cl-letf (((symbol-function 'tuned-async-start)
               (lambda (&rest _) (ert-fail "an edit started a process"))))
      (tuned-git-gutter-test--settle)
      (should (equal (tuned-git-gutter-test--signs) '((2 . add))))
      (save-buffer)
      (tuned-git-gutter-test--settle)
      (should (equal (tuned-git-gutter-test--signs) '((2 . add))))
      (goto-char (point-min))
      (delete-line)
      (tuned-git-gutter-test--settle)
      (should (equal (tuned-git-gutter-test--signs) '((1 . change)))))))

(ert-deftest tuned-git-gutter-follows-the-index ()
  (tuned-git-gutter-test--with-file "a\n"
    (tuned-git-gutter-test--settle)
    (goto-char (point-max))
    (insert "b\n")
    (save-buffer)
    (tuned-git-gutter-test--settle)
    (should (equal (tuned-git-gutter-test--signs) '((2 . add))))
    (tuned-git-test--run-ok repo "add" ".")
    (tuned-git-gutter--visit)
    (tuned-git-gutter-test--settle)
    (should-not (tuned-git-gutter-test--signs))))

(ert-deftest tuned-git-gutter-survives-a-major-mode-change ()
  (tuned-git-gutter-test--with-file "a\n"
    (tuned-git-gutter-test--settle)
    ;; Nothing may read `after-change-functions' between the mode change
    ;; and the edit: reading it makes Emacs see the kept hook, and the test
    ;; would pass by itself.
    (text-mode)
    (goto-char (point-max))
    (insert "b\n")
    (should (timerp tuned-git-gutter--timer))
    (tuned-git-gutter-test--settle)
    (should (equal (tuned-git-gutter-test--signs) '((2 . add))))
    (should (= (length (overlays-in (point-min) (point-max))) 1))))

(ert-deftest tuned-git-gutter-draws-nothing-for-an-untracked-file ()
  (tuned-git-gutter-test--with-file "a\n"
    (let* ((other (expand-file-name "untracked.txt" repo))
           (inner (progn (write-region "x\n" nil other nil 'silent)
                         (find-file-noselect other))))
      (unwind-protect
          (with-current-buffer inner
            (tuned-git-gutter-test--settle)
            (should-not tuned-git-gutter--base)
            (should-not tuned-git-gutter--overlays))
        (kill-buffer inner)))))

(ert-deftest tuned-git-gutter-compares-in-work-tree-line-endings ()
  "With `core.autocrlf' the blob has LF and the file CRLF: no change."
  (tuned-git-gutter-test--with-file "a\nb\n"
    (tuned-git-test--run-ok repo "config" "core.autocrlf" "true")
    (let ((coding-system-for-write 'utf-8-unix))
      (write-region "a\r\nb\r\n" nil file nil 'silent))
    (revert-buffer t t)
    (tuned-git-gutter-test--settle)
    (should tuned-git-gutter--base)
    (should-not (tuned-git-gutter-test--signs))))

(ert-deftest tuned-git-gutter-leaves-nothing-behind ()
  (tuned-git-gutter-test--with-file "a\n"
    (tuned-git-gutter-test--settle)
    (insert "b\n")
    (tuned-git-gutter-test--settle)
    (let ((base tuned-git-gutter--base))
      (should (buffer-live-p base))
      (tuned-git-gutter-mode -1)
      (should-not (buffer-live-p base))
      (should-not (overlays-in (point-min) (point-max))))
    (tuned-git-gutter-mode 1)
    (tuned-git-gutter-test--settle)
    (let ((base tuned-git-gutter--base))
      (set-buffer-modified-p nil)
      (kill-buffer)
      (should-not (buffer-live-p base)))))

(ert-deftest tuned-git-gutter-moves-between-changes ()
  (tuned-git-gutter-test--with-file "a\nb\nc\nd\ne\n"
    (tuned-git-gutter-test--settle)
    (erase-buffer)
    (insert "A\nB\nc\nd\nE\n")
    (tuned-git-gutter-test--settle)
    (goto-char (point-min))
    (tuned-git-gutter-next-hunk)
    (should (= (line-number-at-pos) 5))
    (should-error (tuned-git-gutter-next-hunk) :type 'user-error)
    (tuned-git-gutter-previous-hunk)
    (should (= (line-number-at-pos) 1))))

;; A deletion mark and the next change sit on adjacent lines.
(ert-deftest tuned-git-gutter-stops-at-a-change-next-to-a-deletion ()
  (tuned-git-gutter-test--with-file "a\nb\nc\nd\n"
    (tuned-git-gutter-test--settle)
    (erase-buffer)
    (insert "a\nc\nD\n")
    (tuned-git-gutter-test--settle)
    (goto-char (point-min))
    (tuned-git-gutter-next-hunk)
    (should (= (line-number-at-pos) 2))
    (tuned-git-gutter-next-hunk)
    (should (= (line-number-at-pos) 3))))

;;; How soon

(ert-deftest tuned-git-gutter-a-quick-buffer-waits-little ()
  (with-temp-buffer
    (let ((tuned-git-gutter-idle-delay 0.1)
          (tuned-git-gutter-fast-delay 0.01)
          (tuned-git-gutter-fast-cost 0.002))
      (should (= (tuned-git-gutter--delay (current-buffer)) 0.01))
      (setq tuned-git-gutter--cost 0.001)
      (should (= (tuned-git-gutter--delay (current-buffer)) 0.01))
      (setq tuned-git-gutter--cost 0.04)
      (should (= (tuned-git-gutter--delay (current-buffer)) 0.1))
      ;; A user's shorter delay is not lengthened.
      (setq tuned-git-gutter--cost nil
            tuned-git-gutter-idle-delay 0.005)
      (should (= (tuned-git-gutter--delay (current-buffer)) 0.005)))))

(ert-deftest tuned-git-gutter-an-update-records-its-cost ()
  (with-temp-buffer
    (tuned-git-gutter-update)
    (should (floatp tuned-git-gutter--cost))))

(ert-deftest tuned-git-gutter-a-slow-buffer-arms-the-timer-again ()
  "A slow buffer noted after a quick one is not looked at early."
  (let ((tuned-git-gutter--pending nil)
        (tuned-git-gutter--timer nil)
        (tuned-git-gutter--armed nil))
    (unwind-protect
        (with-temp-buffer
          (let ((quick (current-buffer)))
            (with-temp-buffer
              (setq tuned-git-gutter--cost 1.0)
              (tuned-git-gutter--schedule quick)
              (should (= tuned-git-gutter--armed tuned-git-gutter-fast-delay))
              (tuned-git-gutter--schedule)
              (should (= tuned-git-gutter--armed tuned-git-gutter-idle-delay))
              (let ((timer tuned-git-gutter--timer))
                (tuned-git-gutter--schedule quick)
                (should (eq timer tuned-git-gutter--timer))))))
      (when tuned-git-gutter--timer
        (cancel-timer tuned-git-gutter--timer)))))

;;; Time

(ert-deftest tuned-git-gutter-an-update-is-quick ()
  "One edit in a 5000-line file is diffed well inside a frame.  The bound is
loose: this runs the source, on whatever machine."
  (skip-unless (not (eq system-type 'windows-nt)))
  (let* ((text (mapconcat (lambda (i) (format "line %d of the file" i))
                          (number-sequence 1 5000) "\n"))
         (edited (string-replace "line 2500 " "line 2500! " text))
         (a (generate-new-buffer " *gutter-a*"))
         (b (generate-new-buffer " *gutter-b*")))
    (unwind-protect
        (progn
          (with-current-buffer a (insert text))
          (with-current-buffer b (insert edited))
          (let ((times (cl-loop repeat 9
                                collect (let ((start (float-time)))
                                          (tuned-git-gutter--diff a b 400)
                                          (- (float-time) start)))))
            (should (< (nth 4 (sort times #'<)) 0.02))))
      (kill-buffer a)
      (kill-buffer b))))

(provide 'tuned-git-gutter-tests)
;;; tuned-git-gutter-tests.el ends here
