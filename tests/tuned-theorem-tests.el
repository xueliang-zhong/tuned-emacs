;;; tuned-theorem-tests.el --- deftheorem, and every theorem of lisp/ -*- lexical-binding: t; -*-

;; Run: emacs -Q --batch -L lisp -L tests \
;;        -l tests/tuned-theorem-tests.el -f ert-run-tests-batch-and-exit
;;
;; The tests called theorem/NAME are the theorems stated in lisp/, tried on
;; generated inputs.  The others check `deftheorem' itself.

;;; Code:

(setq load-prefer-newer t)

(require 'ert)
(require 'tuned-theorem)

(defconst tuned-theorem-tests--lisp-dir
  (file-name-directory (locate-library "tuned-theorem"))
  "The directory of the Lisp under test; the mutation check uses a copy.")

(tuned-theorem-load-directory tuned-theorem-tests--lisp-dir)

;; ============================================================
;; Helpers
;; ============================================================
(defun tuned-theorem-tests--run (form)
  "Run the theorem FORM and return its failure message, or nil if it passes.
A failure of another kind than `ert-fail' is returned as the error itself."
  (let* ((tuned-theorem-mode 'ert)
         (expansion (macroexpand-1 form)))
    (should (eq (car expansion) 'ert-deftest))
    (condition-case err
        (progn (eval (car (last expansion)) t) nil)
      (ert-test-failed (cadr err))
      (error err))))

(defmacro tuned-theorem-tests--with-file (variable contents &rest body)
  "Run BODY with VARIABLE bound to a temporary .el file with CONTENTS."
  (declare (indent 2))
  `(let* ((directory (make-temp-file "tuned-theorem-" t))
          (,variable (expand-file-name "tuned-sample.el" directory)))
     (unwind-protect
         (progn
           (with-temp-file ,variable (insert ,contents))
           ,@body)
       (delete-directory directory t))))

(defconst tuned-theorem-tests--sample "\
;;; tuned-sample.el --- a sample -*- lexical-binding: t; -*-
(eval-when-compile (require 'tuned-theorem))
(defun tuned-sample-next (n) (1+ n))

;; A comment with (deftheorem not-a-theorem () t) in it.
(deftheorem tuned-sample-next-is-larger ((n int))
  \"The next number is larger.\"
  (< n (tuned-sample-next n)))
(provide 'tuned-sample)
")

;; ============================================================
;; The form
;; ============================================================
(ert-deftest tuned-theorem-expands-to-nothing ()
  (let ((tuned-theorem-mode nil))
    (should-not (macroexpand-1 '(deftheorem any ((n int)) (= n n))))))

(ert-deftest tuned-theorem-rejects-a-malformed-form ()
  "A mistake in the form is an error also where it expands to nothing."
  (dolist (form '((deftheorem any ((n float)) t)
                  (deftheorem any ((n (list))) t)
                  (deftheorem any (n) t)
                  (deftheorem any ((n int) (n int)) t)
                  (deftheorem any ((nil int)) t)
                  (deftheorem any ((n int)))
                  (deftheorem any ((n int)) t t)
                  (deftheorem any ((n int)) :given t)
                  (deftheorem any ((n int)) :when t t)
                  (deftheorem any ((n int)) :given t :given t t)
                  (deftheorem any ((n int)) :by simp t)
                  (deftheorem any ((n int)) :by (lean) t)))
    (should-error (macroexpand-1 form))))

(ert-deftest tuned-theorem-reads-every-part ()
  (let ((theorem (tuned-theorem--parse
                  'any '((n nat))
                  '("Doc." :by (lean "M") :given (< 0 n) (< n 2)))))
    (should (equal "Doc." (plist-get theorem :doc)))
    (should (equal '(lean "M") (plist-get theorem :by)))
    (should (equal '(< 0 n) (plist-get theorem :given)))
    (should (equal '(< n 2) (plist-get theorem :claim))))
  ;; A lone string is the claim, not a docstring.
  (should (equal "x" (plist-get (tuned-theorem--parse 'any nil '("x"))
                                :claim))))

;; ============================================================
;; The property test
;; ============================================================
(ert-deftest tuned-theorem-accepts-a-true-claim ()
  (should-not (tuned-theorem-tests--run
               '(deftheorem any ((xs (list val)) (ys (list val)))
                  (equal (length (append xs ys))
                         (+ (length ys) (length xs)))))))

(ert-deftest tuned-theorem-shrinks-a-counterexample ()
  "The reported inputs are the smallest that still fail."
  (dolist (case '(((deftheorem any ((xs (list int))) (equal xs (reverse xs)))
                   "((xs (1 0)))")
                  ((deftheorem any ((n int)) (< n 17)) "((n 17))")
                  ((deftheorem any ((n int)) (< -5 n)) "((n -5))")
                  ((deftheorem any ((s string)) (< (length s) 3))
                   "((s \"aaa\"))")
                  ((deftheorem any ((a bool) (b bool)) (or (not a) b))
                   "((a t) (b nil))")
                  ((deftheorem any ((a bool) (b bool)) (not (and a b)))
                   "((a t) (b t))")
                  ((deftheorem any ((v val)) (not (consp v)))
                   "((v (nil)))")))
    (let ((message (tuned-theorem-tests--run (car case))))
      (should (stringp message))
      (should (string-prefix-p "theorem/any: counterexample " message))
      (should (string-search (cadr case) message)))))

(ert-deftest tuned-theorem-an-error-is-a-failure ()
  "A claim that signals fails, and the report names the inputs."
  (let ((message (tuned-theorem-tests--run
                  '(deftheorem any ((v val)) (progn (car v) t)))))
    (should (string-search "counterexample ((v " message))
    (should (string-search "wrong-type-argument listp" message)))
  (should (string-search
           "arith-error"
           (tuned-theorem-tests--run
            '(deftheorem any ((n int)) (integerp (/ 1 n)))))))

(ert-deftest tuned-theorem-endless-recursion-is-a-failure ()
  (defalias 'tuned-theorem-tests--down
    (lambda (n) (or (= n 0) (tuned-theorem-tests--down (1- n)))))
  (should (string-search
           "counterexample ((n -1))"
           (tuned-theorem-tests--run
            '(deftheorem any ((n int)) :given (< (abs n) 100)
               (tuned-theorem-tests--down n))))))

(ert-deftest tuned-theorem-is-not-vacuous ()
  "A condition that holds too rarely, or signals, fails the test."
  (dolist (given '((< n n) (car 5) (= n 1000)))
    (should (string-search
             "too-few-cases"
             (tuned-theorem-tests--run
              `(deftheorem any ((n int)) :given ,given t))))))

(ert-deftest tuned-theorem-notices-a-changed-input ()
  (dolist (claim '((progn (setcar xs 5) t)
                   (progn (nreverse xs) t)))
    (should (string-search
             "the inputs were changed"
             (tuned-theorem-tests--run
              `(deftheorem any ((xs (list int))) :given (consp xs)
                 ,claim))))))

(ert-deftest tuned-theorem-is-reproducible ()
  (let ((form '(deftheorem any ((v val) (s string)) (< (length s) 4))))
    (should (equal (tuned-theorem-tests--run form)
                   (tuned-theorem-tests--run form)))))

(ert-deftest tuned-theorem-generates-the-corners ()
  "The first inputs are the empty ones, and bignums and long lists follow."
  (let ((tuned-theorem--state tuned-theorem--seed))
    (dolist (case '((int . 0) (nat . 0) (string . "") ((list val) . nil)))
      (should (equal (cdr case) (tuned-theorem--generate (car case) 0))))
    (let (ints lists)
      (dotimes (_ 500)
        (push (tuned-theorem--generate 'int 30) ints)
        (push (length (tuned-theorem--generate '(list int) 30)) lists))
      (should (seq-some #'bignump ints))
      (should (seq-some #'cl-minusp ints))
      (should (< 20 (apply #'max lists))))))

;; ============================================================
;; Source files
;; ============================================================
(ert-deftest tuned-theorem-load-defines-the-tests ()
  (tuned-theorem-tests--with-file file tuned-theorem-tests--sample
    (let ((test 'theorem/tuned-sample-next-is-larger))
      (unwind-protect
          (progn
            (should (equal (list test) (tuned-theorem-load file)))
            (should (ert-test-boundp test))
            ;; Again, as when another file has loaded it as a dependency.
            (should (equal (list test) (tuned-theorem-load file)))
            (let ((theorem (car (tuned-theorem-read file))))
              (should (= 6 (plist-get theorem :line)))))
        (ert-make-test-unbound test)
        (unload-feature 'tuned-sample t)))))

(ert-deftest tuned-theorem-load-refuses-byte-code ()
  (should-error (tuned-theorem-load "tuned-sample.elc")))

(ert-deftest tuned-theorem-load-notices-a-missing-test ()
  "A file that does not define what it states is an error, not a success."
  (tuned-theorem-tests--with-file file
      (concat ";;; -*- lexical-binding: t; -*-\n"
              "(defmacro deftheorem (&rest _) nil)\n"
              "(deftheorem tuned-sample-lost ((n int)) (= n n))\n")
    (let ((macro (symbol-function 'deftheorem)))
      (unwind-protect
          (should-error (tuned-theorem-load file))
        (fset 'deftheorem macro)))))

(ert-deftest tuned-theorem-names-are-global ()
  (tuned-theorem-tests--with-file file tuned-theorem-tests--sample
    (should (= 1 (length (tuned-theorem-read-directory
                          (file-name-directory file)))))
    (copy-file file (expand-file-name "tuned-other.el"
                                      (file-name-directory file)))
    (should-error (tuned-theorem-read-directory (file-name-directory file)))))

(ert-deftest tuned-theorem-costs-nothing-in-byte-code ()
  "Compiled, a file with a theorem loads neither ERT nor `tuned-theorem'."
  (tuned-theorem-tests--with-file file tuned-theorem-tests--sample
    (let ((emacs (expand-file-name invocation-name invocation-directory)))
      (with-temp-buffer
        (unless (eq 0 (call-process emacs nil t nil "-Q" "--batch"
                                    "-L" tuned-theorem-tests--lisp-dir
                                    "-f" "batch-byte-compile" file))
          (ert-fail (buffer-string)))
        ;; No warning either.
        (should (equal "" (buffer-string))))
      (with-temp-buffer
        (call-process emacs nil t nil "-Q" "--batch" "-l" (concat file "c")
                      "--eval"
                      "(prin1 (list (tuned-sample-next 1) (featurep 'ert) \
(featurep 'tuned-theorem) (fboundp 'deftheorem)))")
        (should (equal "(2 nil nil nil)" (buffer-string))))
      (with-temp-buffer
        (insert-file-contents-literally (concat file "c"))
        (should-not (search-forward "is-larger" nil t))))))

(provide 'tuned-theorem-tests)
;;; tuned-theorem-tests.el ends here
