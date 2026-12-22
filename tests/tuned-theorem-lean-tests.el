;;; tuned-theorem-lean-tests.el --- the Lean model of Emacs Lisp against Emacs -*- lexical-binding: t; -*-

;; Run: emacs -Q --batch -L lisp -L tests \
;;        -l tests/tuned-theorem-lean-tests.el -f ert-run-tests-batch-and-exit
;;
;; A theorem proved in Lean is about the model of Emacs Lisp in
;; lean/Tuned/Elisp/.  These tests run the model and the real functions on the
;; same arguments and compare the outcomes, signals and their data included.
;; They are skipped when `lake' is not on PATH; the Lean CI job runs them.

;;; Code:

(setq load-prefer-newer t)

(require 'ert)
(require 'seq)
(require 'bytecomp)
(require 'tuned-theorem)

(defconst tuned-theorem-lean--dir
  (expand-file-name "../lean/"
                    (file-name-directory (or load-file-name buffer-file-name)))
  "The directory of the Lean project.")

;; ============================================================
;; Running the model
;; ============================================================
(defun tuned-theorem-lean--lake (&rest arguments)
  "Run lake with ARGUMENTS in the Lean project and return its output lines.
Skip the test when there is no lake, unless Lean is required."
  (unless (executable-find "lake")
    (if (getenv "TUNED_REQUIRE_LEAN")
        (ert-fail "lake is required (TUNED_REQUIRE_LEAN) but is not on PATH")
      (ert-skip "lake is not on PATH; the Lean CI job runs this test")))
  (let ((default-directory tuned-theorem-lean--dir)
        (coding-system-for-read 'utf-8)
        (errors (make-temp-file "tuned-theorem-stderr-")))
    (unwind-protect
        (with-temp-buffer
          (let ((status (apply #'call-process "lake" nil
                               (list (current-buffer) errors) nil arguments)))
            (unless (eq status 0)
              (ert-fail (format "lake %S failed (%s): %s%s" arguments status
                                (buffer-string)
                                (with-temp-buffer
                                  (insert-file-contents errors)
                                  (buffer-string))))))
          (split-string (buffer-string) "\n" t))
      (delete-file errors))))

(defun tuned-theorem-lean--text (string)
  "Return the characters of STRING as the codec of the model writes them."
  (mapconcat #'number-to-string (append string nil) "."))

(defun tuned-theorem-lean--write (value)
  "Return VALUE as the codec of the model writes it."
  (cond ((integerp value) (format "i%d" value))
        ((symbolp value)
         (concat "y" (tuned-theorem-lean--text (symbol-name value))))
        ((stringp value) (concat "s" (tuned-theorem-lean--text value)))
        ((consp value)
         (format "c %s %s" (tuned-theorem-lean--write (car value))
                 (tuned-theorem-lean--write (cdr value))))
        (t (error "%S is not a value of the model" value))))

(defun tuned-theorem-lean--outcome (function arguments)
  "Return what calling FUNCTION with ARGUMENTS does, as the model writes it."
  (condition-case err
      (concat "ok " (tuned-theorem-lean--write
                     (apply function (tuned-theorem--copy arguments))))
    (arith-error "arith-error")
    (wrong-type-argument
     (format "wrong-type-argument %s %s" (nth 1 err)
             (tuned-theorem-lean--write (nth 2 err))))
    (wrong-number-of-arguments "wrong-number-of-arguments")))

(defun tuned-theorem-lean--compare (cases run)
  "Fail on the first of CASES where Emacs and the model differ.
Each case is (NAME FUNCTION . ARGUMENTS); the model knows FUNCTION as NAME.
RUN returns the answers of the model for a file with one case per line."
  (let ((file (make-temp-file "tuned-theorem-cases-")))
    (unwind-protect
        (let (answers)
          (with-temp-file file
            (dolist (case cases)
              (insert (mapconcat #'identity
                                 (cons (car case)
                                       (mapcar #'tuned-theorem-lean--write
                                               (cddr case)))
                                 " ")
                      "\n")))
          (setq answers (funcall run file))
          (should (= (length cases) (length answers)))
          (seq-mapn
           (lambda (case answer)
             (let ((outcome (tuned-theorem-lean--outcome (cadr case)
                                                         (cddr case))))
               (unless (equal outcome answer)
                 (ert-fail (format "%S\n  Lean: %s\n  Emacs: %s"
                                   (cons (car case) (cddr case))
                                   answer outcome)))))
           cases answers))
      (delete-file file))))

;; ============================================================
;; The primitives
;; ============================================================
(defconst tuned-theorem-lean--arities
  '((1 null not consp atom listp integerp stringp symbolp car cdr length
       reverse 1+ 1-)
    (2 equal cons nth nthcdr member assoc mod %)
    ((0 5) list append + - *)
    ((1 5) / < <= > >= = min max))
  "The primitives of the model by the arguments they take: N or (LEAST MOST).")

(defun tuned-theorem-lean--argument ()
  "Return an argument for a primitive, of any type and mostly small.
Small ones make equal elements and equal keys likely."
  (pcase (tuned-theorem--random 8)
    (0 (tuned-theorem--generate 'val 12))
    ((or 1 2) (tuned-theorem--generate 'int 3))
    (3 (tuned-theorem--generate 'int 30))
    (4 (tuned-theorem--generate '(list int) 4))
    ;; An association list, now and then with something else in it or dotted.
    (5 (let ((pairs (and (= 0 (tuned-theorem--random 4))
                         (tuned-theorem--generate 'val 1))))
         (dotimes (_ (tuned-theorem--random 5))
           (push (if (= 0 (tuned-theorem--random 5))
                     (tuned-theorem--generate 'val 1)
                   (cons (tuned-theorem--generate 'int 3)
                         (tuned-theorem--generate 'val 1)))
                 pairs))
         pairs))
    (6 (let ((tail (tuned-theorem--generate 'val 1)))
         (append (tuned-theorem--generate '(list int) 4) tail)))
    (_ (tuned-theorem--generate 'val 1))))

(defun tuned-theorem-lean--primitive-cases (count)
  "Return COUNT cases for each primitive, wrong-typed arguments included.
Half of them are numbers only, or a function of numbers would seldom return."
  (let ((tuned-theorem--state tuned-theorem--seed)
        cases)
    (pcase-dolist (`(,arity . ,names) tuned-theorem-lean--arities)
      (dolist (name names)
        (dotimes (i count)
          (let ((arguments nil)
                (length (if (integerp arity) arity
                          (+ (car arity)
                             (tuned-theorem--random
                              (1+ (- (cadr arity) (car arity))))))))
            (dotimes (_ length)
              (push (if (= 0 (mod i 2))
                        (tuned-theorem-lean--argument)
                      (tuned-theorem--generate 'int (if (= 1 (mod i 4)) 2 30)))
                    arguments))
            (push `(,(symbol-name name) ,name ,@arguments) cases)))))
    (nreverse cases)))

(ert-deftest tuned-theorem-lean-every-primitive-is-tested ()
  "The table of the model and the list tested here name the same functions."
  (should (equal (sort (tuned-theorem-lean--lake "exe" "elisp-check")
                       #'string<)
                 (sort (mapcar #'symbol-name
                               (mapcan (lambda (entry)
                                         (copy-sequence (cdr entry)))
                                       tuned-theorem-lean--arities))
                       #'string<))))

(ert-deftest tuned-theorem-lean-primitives-agree ()
  "Every primitive returns the same value or the same signal as in Emacs."
  (tuned-theorem-lean--compare
   (append
    ;; Corners that random arguments could miss.
    (mapcar (lambda (call) (cons (symbol-name (car call)) call))
            `((nth 2 (1 . 2)) (nth 0 5) (nth -1 (1 . 2)) (nth ,(ash 1 70) (1 2))
              (nthcdr ,(ash 1 70) (1 . 2)) (nthcdr ,(- (ash 1 70)) 5)
              (append (1 . 2) (3)) (append "é中" 5) (append 5) (append)
              (length "é中😀") (reverse "é中") (reverse "")
              (mod 1 -5) (mod -7 5) (mod ,(ash 1 70) -7) (% -7 5) (% 7 -5)
              (/ -7 2) (/ 7 -2) (/ 1 0 a) (/ 0) (/ -1) (/ 5)
              (< a) (< 2 1 a) (- 5) (-) (* 0 a)))
    (tuned-theorem-lean--primitive-cases 300))
   (lambda (file) (tuned-theorem-lean--lake "exe" "elisp-check" file))))

(ert-deftest tuned-theorem-lean-byte-code-agrees ()
  "A compiled call returns what the function does, or signals as well.
Only the data of the signal may differ: byte code calls `nth' on a dotted
list wrong by its tail, the function by the whole list.  No claim can tell,
since the subset has nothing that handles an error."
  (let ((byte-compile-warnings nil)
        (compiled (make-hash-table :test #'equal)))
    (pcase-dolist (`(,_ ,name . ,arguments)
                   (tuned-theorem-lean--primitive-cases 60))
      (let* ((variables (seq-map-indexed
                         (lambda (_ i) (intern (format "x%d" i))) arguments))
             (key (cons name variables))
             (function (or (gethash key compiled)
                           (puthash key
                                    (byte-compile
                                     `(lambda ,variables (,name ,@variables)))
                                    compiled)))
             (plain (tuned-theorem-lean--outcome name arguments))
             (fast (tuned-theorem-lean--outcome function arguments)))
        (unless (or (equal plain fast)
                    (not (or (string-prefix-p "ok " plain)
                             (string-prefix-p "ok " fast))))
          (ert-fail (format "%S: %s, compiled %s"
                            (cons name arguments) plain fast)))))))

(provide 'tuned-theorem-lean-tests)
;;; tuned-theorem-lean-tests.el ends here
