;;; tuned-theorem-lean-tests.el --- the Lean model of Emacs Lisp against Emacs -*- lexical-binding: t; -*-

;; Run: emacs -Q --batch -L lisp -L tests \
;;        -l tests/tuned-theorem-lean-tests.el -f ert-run-tests-batch-and-exit
;;
;; A theorem proved in Lean is about the model of Emacs Lisp in
;; lean/Tuned/Elisp/.  These tests run the model and the real functions on the
;; same arguments and compare the outcomes, signals and their data included.
;; They do the same with the definitions that lean/theorem-export.el makes.
;; Without `lake' on PATH they are skipped; the Lean CI job runs them.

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

(load (expand-file-name "theorem-export.el" tuned-theorem-lean--dir) nil t t)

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

(defun tuned-theorem-lean--unicode-p (value)
  "Return non-nil when the strings in VALUE have only Unicode characters."
  (cond ((consp value) (and (tuned-theorem-lean--unicode-p (car value))
                            (tuned-theorem-lean--unicode-p (cdr value))))
        ((stringp value)
         ;; In a unibyte string what is not ASCII is a raw byte.
         (let ((most (if (multibyte-string-p value) #x10ffff 127)))
           (seq-every-p (lambda (c) (and (<= c most)
                                         (not (<= #xd800 c #xdfff))))
                        value)))
        (t t)))

(defun tuned-theorem-lean--outcome (function arguments)
  "Return what calling FUNCTION with ARGUMENTS does, as the model writes it."
  (condition-case err
      (let ((value (apply function (tuned-theorem--copy arguments))))
        (if (tuned-theorem-lean--unicode-p value)
            (concat "ok " (tuned-theorem-lean--write value))
          "outside"))
    (args-out-of-range
     (concat "args-out-of-range " (tuned-theorem-lean--write (cdr err))))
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
       reverse 1+ 1- cadr cddr car-safe cdr-safe string-empty-p)
    (2 equal cons nth nthcdr member assoc mod % aref string-prefix-p
       string-suffix-p string= string-equal make-string)
    ((1 3) substring)
    ((0 5) list append + - * concat)
    ((1 5) / < <= > >= = min max))
  "The primitives of the model by the arguments they take: N or (LEAST MOST).")

(defun tuned-theorem-lean--argument ()
  "Return an argument for a primitive, of any type and mostly small.
Small ones make equal elements and equal keys likely."
  (pcase (tuned-theorem--random 9)
    (8 (tuned-theorem--generate 'string 3))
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
Half of them are numbers only, or a function of numbers would seldom return,
and a quarter have a string first."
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
            (when (and arguments (= 0 (mod i 4)))
              (setcar arguments (tuned-theorem--generate 'string 6))
              ;; A piece of it, for the functions that compare two strings.
              (when (and (cdr arguments) (= 0 (mod i 8)))
                (setcar (cdr arguments)
                        (substring (car arguments)
                                   (tuned-theorem--random
                                    (1+ (length (car arguments))))))
                (when (= 0 (mod i 16))
                  (setq arguments (cons (cadr arguments)
                                        (cons (car arguments)
                                              (cddr arguments)))))))
            (push `(,(symbol-name name) ,name ,@arguments) cases)))))
    (nreverse cases)))

(ert-deftest tuned-theorem-lean-every-primitive-is-tested ()
  "The table of the model and the list tested here name the same functions."
  (should (equal (sort (tuned-theorem-lean--lake "exe" "elisp-check" "primitives")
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
              (< a) (< 2 1 a) (- 5) (-) (* 0 a)
              (concat "a" (98 99) nil "é") (concat (98 . b) 5) (concat (a . b))
              (concat (b) 5) (concat (-1)) (concat (,(ash 1 70)))
              (concat (55296)) (concat (4194303)) (concat (4194304))
              (substring "aé中" -2) (substring "abc" -2 -1)
              (substring "abc" 2 1) (substring "abc" 4) (substring "abc" -4)
              (substring "abc" nil 2) (substring "abc" 0 ,(ash 1 70))
              (substring "abc" 5 a) (substring 5 a) (substring nil 0)
              (aref "aé中" 2) (aref "abc" 3) (aref "abc" -1) (aref a b)
              (aref "abc" ,(ash 1 70)) (aref "abc" ,(ash 1 60))
              (aref "abc" ,(ash 1 61)) (aref "abc" ,(- (ash 1 61)))
              (string-prefix-p (1 2 3) "a") (string-prefix-p (97) "abc")
              (string-prefix-p "" nil) (string-prefix-p 5 6)
              (string-suffix-p 5 6) (string-suffix-p "b中" "ab中")
              (string-suffix-p (1 . 2) (3 . 4)) (string-suffix-p nil "a")
              (string= nil "nil") (string= a "a") (string= 5 6)
              (make-string 2 20013) (make-string 0 a) (make-string -1 b)
              (make-string 2 55296) (make-string 2 ,(ash 1 70))
              (make-string ,(ash 1 70) 97)))
    (tuned-theorem-lean--primitive-cases 300))
   (lambda (file) (tuned-theorem-lean--lake "exe" "elisp-check" "primitives"
                                            file))))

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

;; ============================================================
;; The exported definitions
;; ============================================================
(defun tuned-theorem-lean--ends-p (function arguments)
  "Return non-nil unless calling FUNCTION with ARGUMENTS recurses too deep.
The model would not come back from a recursion without end."
  (condition-case nil
      (progn (apply function (tuned-theorem--copy arguments)) t)
    (excessive-lisp-nesting nil)
    (error t)))

(defun tuned-theorem-lean--exported-cases (directory count)
  "Return COUNT cases for each definition exported from DIRECTORY.
A condition or a claim gets values of the sorts of its variables, and a
function gets anything.  The files must be loaded."
  (let ((tuned-theorem--state tuned-theorem--seed)
        (theorems (seq-filter (lambda (theorem) (plist-get theorem :by))
                              (tuned-theorem-read-directory directory)))
        cases)
    (cl-flet ((add (name function arguments)
                (dotimes (i count)
                  (let ((arguments (funcall arguments i)))
                    (when (tuned-theorem-lean--ends-p function arguments)
                      (push `(,name ,function ,@arguments) cases))))))
      (dolist (theorem theorems)
        (let ((variables (plist-get theorem :variables)))
          (dolist (part '(:given :claim))
            (unless (eq t (plist-get theorem part))
              (add (format "%s.%s" (plist-get theorem :name)
                           (substring (symbol-name part) 1))
                   (eval `(lambda ,(mapcar #'car variables)
                            ,(plist-get theorem part))
                         t)
                   (lambda (i)
                     (mapcar (lambda (variable)
                               (tuned-theorem--generate (cadr variable)
                                                        (/ i 8)))
                             variables)))))))
      ;; The table of the exporter names the functions.
      (with-temp-buffer
        (insert (cdr (assoc "Table.lean"
                            (tuned-theorem-export--files directory))))
        (goto-char (point-min))
        (while (re-search-forward "^  (\"\\([^\"]+\\)\", fun\n    | \\[\\(.*\\)\\]"
                                  nil t)
          (let ((name (match-string 1))
                (arity (length (split-string (match-string 2) ", " t))))
            (unless (string-match-p "\\.\\(given\\|claim\\)\\'" name)
              (add name (intern name)
                   (lambda (i)
                     (let (arguments)
                       (dotimes (_ arity)
                         (push (pcase (mod i 3)
                                 (0 (tuned-theorem-lean--argument))
                                 (1 (tuned-theorem--generate 'int 10))
                                 ;; Without proper lists a function of lists
                                 ;; would do little but signal.
                                 (_ (tuned-theorem--generate
                                     (nth (tuned-theorem--random 4)
                                          '((list int) (list (list int))
                                            (list val) (list string)))
                                     5)))
                               arguments))
                       arguments))))))))
    (nreverse cases)))

(ert-deftest tuned-theorem-lean-exported-functions-agree ()
  "The definitions made from lisp/ do what the functions of lisp/ do."
  (let ((directory (tuned-theorem-export--lisp-dir)))
    (tuned-theorem-load-directory directory)
    (tuned-theorem-lean--compare
     (tuned-theorem-lean--exported-cases directory 200)
     (lambda (file)
       (tuned-theorem-lean--lake "exe" "elisp-check" "generated" file)))))

(ert-deftest tuned-theorem-lean-exported-files-are-fresh ()
  "The committed files are what the Lisp exports to."
  (tuned-theorem-export-check))

(defconst tuned-theorem-lean--sample "\
;;; tuned-sample.el --- every form of the subset -*- lexical-binding: t; -*-
(eval-when-compile (require 'tuned-theorem))
(defconst tuned-sample-limit 3 \"A constant.\")
(defconst tuned-sample-names '(\"a\\\"b\\\\\" nil (t . :key) -4 \"\\n\\t\\0é中\"))
(defun tuned-sample-reverse (xs)
  \"Return XS in reverse.\"
  (declare (pure t))
  (if (null xs) nil
    (append (tuned-sample-reverse (cdr xs)) (list (car xs)))))
(defun tuned-sample-swap (a b)
  (let ((a b) (b a) (c (list a b))) (list a b c)))
(defun tuned-sample-in-turn (a b)
  (let* ((a (cons b a)) b (c (list a b))) (list a b c)))
(defun tuned-sample-cond (x y)
  (cond ((eq x 'foo) 1)
        ((car (cond ((consp x) x) (t nil))))
        ((integerp x) (1+ x) (cond ((< x 0)) ((= x 0) nil) ((> x 5) y)))
        ((stringp x) (length x))
        (t (list x y))))
(defun tuned-sample-logic (x y)
  (list (and) (or) (and x) (or x) (and x y 1) (or x y 1)
        (or (cdr-safe-of x) (or (null y) x) y)
        (when x) (when x 1 y) (unless x) (unless x 1 y)
        (if x y) (if x y 1 2) (not x)))
(defun cdr-safe-of (x) (and (consp x) (cdr x)))
(defun tuned-sample-text (x y n)
  (list (cadr (list x y)) (cddr (list x y n)) (car-safe x) (cdr-safe y)
        (eq n ?\\\\) (eq ?a (car-safe x))
        (if (stringp x)
            (list (substring x 0) (concat x \"é\\n\" (list ?b) nil)
                  (string= x \"a\") (string-empty-p x)
                  (if (< 0 (length x)) (aref x 0) (make-string 3 ?中))
                  (string-prefix-p \"a\" x) (string-suffix-p x \"ba\"))
          (substring \"hello\" n (car-safe x)))))
(defun tuned-sample-assign (x y)
  \"An assignment is seen by what comes after it, and only by that.\"
  (let ((a x) b)
    (setq b (list a y) a (car-safe b))
    (when (consp x) (setq a (cdr x)) (push a b))
    (if (setq y (consp y)) (setq x 1) (setq x (list x (setq a 5))))
    (cond ((null a) (setq a 7)) ((setq a (list a)) (setq y a)) (t (setq y 9)))
    (let ((c (list a (setq a 6) a)) (d a) (e 8))
      (setq a (list a d c e))
      (push a b))
    (list a b x y (or (and (setq b nil) 1) b (setq y 3)) b y
          (prog1 a (setq a 0)) a)))
(defun tuned-sample-parallel (x y)
  (let ((x y) (y (setq y (list x)))) (setq x (list x y)) x))
(defun tuned-sample-while (xs n)
  (let ((count 0) seen last)
    (while (and xs (not (eq last 'foo)))
      (setq last (pop xs))
      (unless (equal last n)
        (push last seen)
        (setq count (1+ count))))
    (list count (nreverse seen) xs last)))
(defun tuned-sample-nested (rows)
  (let ((total 0) all)
    (dolist (row rows (list total (nreverse all)))
      (let ((sum 0))
        (dolist (n row) (setq sum (+ sum n) total (+ total 1)))
        (push sum all)))))
(defun tuned-sample-times (n x)
  (let (all)
    (dotimes (i n) (push (cons i x) all) (setq x i i 100))
    (list all x (dotimes (i n i)) (dotimes (i 3) x))))
(defun tuned-sample-check (xs)
  \"Loops that assign nothing, for what they signal.\"
  (dolist (x xs) (car x))
  (while (integerp (car-safe xs)) (setq xs (cdr xs)))
  (let ((i 0)) (while (< i 3) (setq i (1+ i))) i))
(defun tuned-sample-test (xs)
  \"The condition of a loop that assigns.\"
  (let (x (n 0))
    (while (setq x (pop xs)) (setq n (+ n 1)))
    (list n x xs)))
(defun tuned-sample-mappers (xs y)
  (let ((n 0))
    (list (mapcar (lambda (x) (list x y)) xs)
          (mapcar #'car-safe xs)
          (mapcar (lambda (x) (let ((k 0)) (while (< k 3) (setq k (+ k 2)))
                                (cons k x)))
                  (progn (setq n 4) xs))
          (seq-filter (lambda (x) (and (integerp x) (< x n))) xs)
          (seq-find (lambda (x) (equal x y)) xs)
          (seq-some (lambda (x) (cdr-safe-of x)) xs)
          (mapcar 'tuned-sample-first
                  (seq-filter #'consp (progn (setq n 5) xs))))))
(defun tuned-sample-first (x)
  (seq-some (lambda (y) (and y (list y n-constant))) x))
(defconst n-constant 'c)
(defun tuned-sample-filter (xs) (seq-filter (lambda (x) (< x 2)) xs))
(defun tuned-sample-find (xs) (seq-find (lambda (x) (< x 2)) xs))
(defun tuned-sample-some (xs) (seq-some (lambda (x) (cdr x)) xs))
(defun tuned-sample-map (xs) (mapcar #'1+ xs))
(defun tuned-sample-callback-signals (xs)
  \"Which signal comes first.\"
  (seq-filter (lambda (x) (car x)) (mapcar (lambda (x) (cdr x)) xs)))
(defun tuned-sample-order (x y)
  \"Which signal comes first tells the order.\"
  (progn (car x) (+ (progn (cdr y) 1) (car x) (length y))))
(defun tuned-sample-lazy (x y)
  \"A branch that is not taken signals nothing.\"
  (if (or (null x) (integerp x)) x (if (consp x) (+ (car x) y) (/ 1 y))))
(defun tuned-sample-numbers (x &optional y z)
  (list (min x 2 tuned-sample-limit) (max x) (- x) (- x 1 2) (+) (* x)
        (/ x 2 -3) (< 0 x 5) (= x x x) (mod x 3) (% x -3) y z
        tuned-sample-names tuned-sample-limit))
(defun tuned-sample-calls (x)
  (list (tuned-sample-numbers (+ x 1))
        (tuned-sample-numbers x (tuned-sample-swap x x))))
(defun tuned-sample-long (first-long-name second-long-name)
  \"Long enough to be broken into lines.\"
  (let ((third-long-name (append first-long-name second-long-name nil))
        (fourth-long-name (list first-long-name (if (consp second-long-name)
                                                    (car second-long-name)
                                                  second-long-name))))
    (if (member (car first-long-name) (cdr third-long-name))
        (append (nthcdr 1 fourth-long-name) (nthcdr (length third-long-name)
                                                    first-long-name))
      (assoc (nth 1 third-long-name) (list fourth-long-name third-long-name)))))
(deftheorem tuned-sample-all ((x val) (y val) (n int))
  \"Calls every function; it is run, not proved.\"
  :by (lean \"None\")
  (list (tuned-sample-reverse x) (tuned-sample-swap x y)
        (tuned-sample-in-turn x y) (tuned-sample-cond x y)
        (tuned-sample-logic x y) (tuned-sample-lazy x y)
        (tuned-sample-order x y) (tuned-sample-calls n)
        (tuned-sample-long x y) (tuned-sample-text x y n)
        (tuned-sample-assign x y) (tuned-sample-parallel x y)
        (tuned-sample-while x y) (tuned-sample-nested x)
        (tuned-sample-times n x) (tuned-sample-check x)
        (tuned-sample-test x) (tuned-sample-mappers x y)
        (tuned-sample-callback-signals x) (tuned-sample-filter x)
        (tuned-sample-find x) (tuned-sample-some x) (tuned-sample-map x)))
(deftheorem tuned-sample-sorts ((i int) (n nat) (b bool) (s string)
                                (xs (list int)) (ys (list (list val))) (v val))
  :given (or b (< i n) (null xs))
  :by auto
  (and (integerp i) (<= 0 n) (or b (not b)) (stringp s) (listp xs)
       (<= 0 (length (append xs ys)))
       (equal (reverse (reverse ys)) ys)
       (equal v v)))
"
  "Functions that use every form of the subset, and claims about them.")

(defmacro tuned-theorem-lean--with-sample (contents &rest body)
  "Run BODY with DIRECTORY bound to one with CONTENTS as tuned-sample.el."
  (declare (indent 1))
  `(let ((directory (file-name-as-directory
                     (make-temp-file "tuned-theorem-" t)))
         (coding-system-for-write 'utf-8-unix))
     (unwind-protect
         (progn
           (with-temp-file (expand-file-name "tuned-sample.el" directory)
             (insert ,contents))
           ,@body)
       (delete-directory directory t))))

(ert-deftest tuned-theorem-lean-every-form-agrees ()
  "Each form of the subset does in Lean what it does in Emacs."
  (tuned-theorem-lean--with-sample tuned-theorem-lean--sample
    (let ((files (tuned-theorem-export--files directory))
          (program (expand-file-name "Sample.lean" directory)))
      (load (expand-file-name "tuned-sample.el" directory) nil t t)
      ;; One file for all of it, so nothing is built in the project.
      (with-temp-file program
        (insert "import Tuned.Elisp.Lemmas\nimport Tuned.Elisp.Codec\n")
        (dolist (name '("Sample.lean" "Table.lean"))
          (insert (replace-regexp-in-string "^import .*\n" ""
                                            (cdr (assoc name files)))))
        (insert "
def main (args : List String) : IO Unit := do
  for line in (← IO.FS.lines args.head!) do
    IO.println (Tuned.Elisp.Codec.answer Tuned.Generated.table line)\n"))
      (tuned-theorem-lean--compare
       (tuned-theorem-lean--exported-cases directory 150)
       (lambda (file)
         (tuned-theorem-lean--lake "env" "lean" "--run" program file))))))

(ert-deftest tuned-theorem-lean-export-refuses-the-rest ()
  "What is outside the subset stops the export and says where it is."
  (pcase-dolist
      (`(,reason ,body . ,before)
       '(("a variable that is not local" (setq y 1))
         ("a variable that is not local" (setq dyn 1) (defvar dyn nil))
         ("a variable that is not local" (push 1 y))
         ("hides one that is assigned"
          (let ((y 1)) (progn (if x (let ((y 2)) (setq x y)) (setq y 3)) y)))
         ("calls itself inside a loop" (progn (while x (f 1)) x))
         ("built here by `push'" (nreverse x))
         ("built here by `push'" (let ((y x)) (push 1 y) (nreverse y)))
         ("built here by `push'"
          (let (y) (push 1 y) (cons y (nreverse y))))
         ("built here by `push'"
          (let (y) (while x (push (pop x) y) (nreverse y)) 1))
         ("built here by `push'"
          (let (y) (setq y x) (nreverse y)))
         ("not in the subset" (while (point) nil))
         ("assigns a variable outside of it"
          (let (y) (mapcar (lambda (z) (setq y z)) x)))
         ("does not take one argument" (mapcar (lambda (y z) y) x))
         ("is not written out here" (mapcar x x))
         ("calls itself inside a loop" (mapcar (lambda (y) (f y)) x))
         ("calls itself inside a loop" (mapcar #'f x))
         ("wrong number of arguments" (seq-find #'car x 1))
         ("built here by `push'"
          (let (y) (push 1 y) (mapcar (lambda (z) (nreverse y)) x)))
         ("not in the subset" (mapcar (lambda (y) (print y)) x))
         ("not in the subset" (dolist (y x) (print y)))
         ("not in the subset" (tuned-sample-unknown x))
         ("not in the subset" (point))
         ("a free variable" y)
         ("a free variable" (car load-path))
         ("a constant whose value is computed" c (defconst c (list 1)))
         ("a dynamic binding" (let ((case-fold-search nil)) x))
         ("a dynamic binding" (let ((dyn 1)) x) (defvar dyn nil))
         ("needs a literal symbol" (eq x x))
         ("needs a literal symbol" (eq x (1+ x)))
         ("wrong number of arguments" (car x x))
         ("wrong number of arguments" (/))
         ("wrong number of arguments" (g) (defun g (x) x))
         ("&rest is not in the subset" (g x) (defun g (&rest x) x))
         ("a function defined twice" (g) (defun g () 1) (defun g () 2))
         ("functions that call each other" (g x)
          (defun g (x) (h x)) (defun h (x) (g x)))
         ("a value that is not modelled" 1.5)
         ("a value that is not modelled" [1])
         ("a value that is not modelled" '(1 . 2.0))
         ("a variable bound twice" (let ((y 1) (y 2)) y))
         ("a name Lean cannot have" (let ((y\' 1)) y\'))))
    (tuned-theorem-lean--with-sample
        (concat ";;; -*- lexical-binding: t; -*-\n"
                (mapconcat #'prin1-to-string
                           `(,@before
                             (defun f (x) ,body)
                             (deftheorem claim ((x val)) :by auto (f x)))
                           "\n"))
      (let ((message (error-message-string
                      (should-error (tuned-theorem-export--files directory))))
            (case-fold-search t))
        (should (string-match-p (regexp-quote reason) message))
        (unless (string-search "each other" message)
          (should (string-prefix-p "tuned-sample.el: " message)))))))

(ert-deftest tuned-theorem-lean-export-only-what-asks-for-a-proof ()
  "A theorem without `:by' may use all of Lisp."
  (tuned-theorem-lean--with-sample
      "(deftheorem claim ((x val)) (progn (point) (mapcar #'list (list x))))"
    (should (equal "" (cdr (assoc "theorems.txt"
                                  (tuned-theorem-export--files directory)))))))

(provide 'tuned-theorem-lean-tests)
;;; tuned-theorem-lean-tests.el ends here
