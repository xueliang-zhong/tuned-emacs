;;; tuned-theorem.el --- Theorems beside the functions they are about -*- lexical-binding: t; -*-

;; Author: Xueliang Zhong
;; Version: 0.1.0
;; Package-Requires: ((emacs "30.1"))
;; Keywords: lisp, tools

;; Commentary:
;; `deftheorem' states a claim about a pure function next to its `defun':
;;
;;   (deftheorem my-wrap-in-range ((index int) (count int))
;;     "The wrapped index is a valid position."
;;     :given (< 0 count)
;;     (let ((i (my-wrap index count)))
;;       (and (<= 0 i) (< i count))))
;;
;; It means: for all values of the variables in their sorts, if the `:given'
;; condition evaluates to non-nil, then evaluating the claim terminates,
;; signals no error and returns non-nil.
;;
;; In normal use the form expands to nothing.  `tuned-theorem-load' loads a
;; source file with `tuned-theorem-mode' set to `ert', and each theorem becomes
;; the ERT test theorem/NAME, which tries the claim on generated inputs.
;; lean/theorem-export.el turns the same form into a Lean proposition.  The
;; design is lean/DEFTHEOREM.md.
;;
;; A file that states theorems starts with
;;
;;   (eval-when-compile (require 'tuned-theorem))
;;
;; so its byte code loads neither this file nor ERT.

;;; Code:

(declare-function ert-fail "ert" (data))
(declare-function ert-make-test-unbound "ert" (symbol))
(declare-function ert-test-boundp "ert" (symbol))

(defvar tuned-theorem-mode nil
  "What `deftheorem' expands to: nil for nothing, `ert' for an ERT test.")

;; ============================================================
;; The form
;; ============================================================
(defun tuned-theorem--sort-p (sort)
  "Return non-nil when SORT is a sort a theorem can quantify over."
  (or (memq sort '(int nat bool string val))
      (and (eq (car-safe sort) 'list)
           (consp (cdr sort))
           (null (cddr sort))
           (tuned-theorem--sort-p (cadr sort)))))

(defun tuned-theorem--proof-p (proof)
  "Return non-nil when PROOF is a valid value of `:by'."
  (or (eq proof 'auto)
      (and (eq (car-safe proof) 'lean)
           (stringp (car-safe (cdr proof)))
           (null (cddr proof)))))

(defun tuned-theorem--parse (name variables body)
  "Return the theorem NAME over VARIABLES with BODY as a plist.
The keys are :name, :variables, :doc, :given, :by and :claim.  Signal an
error that says what is wrong when the form is not a theorem."
  (let ((fail (lambda (format &rest arguments)
                (error "Theorem %s: %s" name
                       (apply #'format format arguments))))
        doc given by seen)
    (unless (and name (symbolp name))
      (funcall fail "the name must be a symbol"))
    (unless (proper-list-p variables)
      (funcall fail "the variables must be a list"))
    (dolist (variable variables)
      (unless (and (proper-list-p variable) (= (length variable) 2)
                   (symbolp (car variable))
                   (not (memq (car variable) '(nil t)))
                   (not (keywordp (car variable))))
        (funcall fail "%S is not (VAR SORT)" variable))
      (unless (tuned-theorem--sort-p (cadr variable))
        (funcall fail "unknown sort %S of %s" (cadr variable) (car variable)))
      (when (memq (car variable) seen)
        (funcall fail "the variable %s is there twice" (car variable)))
      (push (car variable) seen))
    (setq seen nil)
    (when (and (stringp (car body)) (cdr body))
      (setq doc (pop body)))
    (while (and (keywordp (car body)) (cdr body))
      (let ((key (pop body))
            (value (pop body)))
        (when (memq key seen)
          (funcall fail "%s is there twice" key))
        (push key seen)
        (pcase key
          (:given (setq given value))
          (:by (unless (tuned-theorem--proof-p value)
                 (funcall fail "%S is neither auto nor (lean \"MODULE\")"
                          value))
               (setq by value))
          (_ (funcall fail "unknown keyword %s" key)))))
    (unless (and body (null (cdr body)))
      (funcall fail "expected exactly one claim, found %d" (length body)))
    (list :name name :variables variables :doc doc
          :given (if (memq :given seen) given t)
          :by by :claim (car body))))

(defmacro deftheorem (name variables &rest body)
  "State the theorem NAME: a claim for all values of VARIABLES.
VARIABLES is a list of (VAR SORT); a sort is `int', `nat', `bool', `string',
`val' (any value of the Lean model) or (list SORT).

BODY is [DOCSTRING] [:given CONDITION] [:by PROOF] CLAIM.  Whenever CONDITION
is non-nil, evaluating CLAIM terminates, signals no error and returns
non-nil.  PROOF is `auto' or (lean \"MODULE\"); without it the theorem is
tested only.

The form expands to nothing unless `tuned-theorem-mode' says otherwise.

\(fn NAME ((VAR SORT)...) [DOCSTRING] [:given CONDITION] [:by PROOF] CLAIM)"
  (declare (indent 2) (doc-string 3))
  (let* ((theorem (tuned-theorem--parse name variables body))
         (names (mapcar #'car variables)))
    (when (eq tuned-theorem-mode 'ert)
      `(ert-deftest ,(tuned-theorem--test-name name) ()
         ,@(and (plist-get theorem :doc) (list (plist-get theorem :doc)))
         (tuned-theorem--check
          ',name ',variables
          (lambda ,names (ignore ,@names) ,(plist-get theorem :given))
          (lambda ,names (ignore ,@names) ,(plist-get theorem :claim)))))))

(defun tuned-theorem--test-name (name)
  "Return the name of the ERT test of the theorem NAME."
  (intern (format "theorem/%s" name)))

;; ============================================================
;; Generated inputs
;; ============================================================
(defconst tuned-theorem--seed 20261212
  "The seed of the generated inputs; fixed, so a failure can be replayed.")

(defconst tuned-theorem--cases 200
  "How many inputs must satisfy the condition of a theorem.")

(defconst tuned-theorem--attempts 2000
  "How many inputs are tried to find `tuned-theorem--cases' of them.")

(defconst tuned-theorem--max-size 30
  "The size the generated inputs grow to.")

(defconst tuned-theorem--characters
  (append "ab z09-_/.\\\"'\n\t\0é中文😀" (list #x301))
  "The characters of generated strings, simple ones first.")

(defconst tuned-theorem--symbols '(nil t a b foo :key)
  "The symbols of generated values.")

(defvar tuned-theorem--state tuned-theorem--seed
  "The state of the generator.")

(defun tuned-theorem--random (limit)
  "Return the next generated integer from 0 below LIMIT, at most 65536.
The steps are those of tests/tuned-pure-model-tests.el, but only the high
bits are used: the lowest bit alternates, so two booleans in a row would
never be equal."
  (setq tuned-theorem--state
        (logand (+ (* tuned-theorem--state 1103515245) 12345) #x7fffffff))
  (mod (ash tuned-theorem--state -15) limit))

(defun tuned-theorem--generate-nat (size)
  "Return an integer from 0, up to SIZE or, now and then, a bignum."
  (if (and (>= size 10) (= 0 (tuned-theorem--random 40)))
      (+ (ash 1 62) (tuned-theorem--random 100))
    (tuned-theorem--random (1+ size))))

(defun tuned-theorem--generate (sort size)
  "Return a value of SORT that is no larger than SIZE."
  (pcase sort
    ('nat (tuned-theorem--generate-nat size))
    ('int (let ((n (tuned-theorem--generate-nat size)))
            (if (= 0 (tuned-theorem--random 2)) n (- n))))
    ('bool (= 0 (tuned-theorem--random 2)))
    ('string
     (let (characters)
       (dotimes (_ (tuned-theorem--random (1+ (min size 12))))
         (push (nth (tuned-theorem--random (length tuned-theorem--characters))
                    tuned-theorem--characters)
               characters))
       (concat characters)))
    ('val
     (pcase (tuned-theorem--random (if (< size 2) 3 6))
       (0 (nth (tuned-theorem--random (length tuned-theorem--symbols))
               tuned-theorem--symbols))
       (1 (tuned-theorem--generate 'int size))
       (2 (tuned-theorem--generate 'string size))
       (3 (cons (tuned-theorem--generate 'val (/ size 2))
                (tuned-theorem--generate 'val (/ size 2))))
       (_ (tuned-theorem--generate '(list val) (/ size 2)))))
    (`(list ,element)
     (let (items)
       (dotimes (_ (tuned-theorem--random (1+ size)))
         (push (tuned-theorem--generate
                element (if (consp element) (/ size 2) size))
               items))
       items))))

(defun tuned-theorem--copy (value)
  "Return a copy of VALUE that shares no list or string with it."
  (cond ((consp value)
         (let (items)
           (while (consp value)
             (push (tuned-theorem--copy (pop value)) items))
           (nconc (nreverse items) (tuned-theorem--copy value))))
        ((stringp value) (copy-sequence value))
        (t value)))

;; ============================================================
;; Smaller inputs
;; ============================================================
(defun tuned-theorem--smaller-items (items smaller)
  "Return lists a little smaller than the proper list ITEMS.
SMALLER returns what is smaller than one item."
  (let ((length (length items))
        lists)
    (when items
      (push nil lists)
      (when (> length 3)
        (push (take (/ length 2) items) lists)
        (push (nthcdr (/ length 2) items) lists))
      (dotimes (i length)
        (push (append (take i items) (nthcdr (1+ i) items)) lists))
      (dotimes (i length)
        (dolist (item (funcall smaller (nth i items)))
          (push (append (take i items) (list item) (nthcdr (1+ i) items))
                lists))))
    (nreverse lists)))

(defun tuned-theorem--smaller (sort value)
  "Return values of SORT that are simpler than VALUE, simplest first."
  (pcase sort
    ((or 'int 'nat)
     (unless (= value 0)
       (delete-dups
        (append (list 0)
                (and (< value 0) (list (- value)))
                (list (/ value 2) (if (< value 0) (1+ value) (1- value)))))))
    ('bool (and value (list nil)))
    ('string
     (mapcar #'concat
             (tuned-theorem--smaller-items
              (append value nil)
              (lambda (character) (unless (eq character ?a) (list ?a))))))
    ('val
     (cond ((null value) nil)
           ((symbolp value) (list nil))
           ((integerp value)
            (cons nil (tuned-theorem--smaller 'int value)))
           ((stringp value)
            (cons nil (tuned-theorem--smaller 'string value)))
           (t
            (append
             (list nil (car value) (cdr value))
             (mapcar (lambda (new) (cons new (cdr value)))
                     (tuned-theorem--smaller 'val (car value)))
             (mapcar (lambda (new) (cons (car value) new))
                     (tuned-theorem--smaller 'val (cdr value)))))))
    (`(list ,element)
     (tuned-theorem--smaller-items
      value (lambda (item) (tuned-theorem--smaller element item))))))

(defun tuned-theorem--shrink (sorts values fails)
  "Return the simplest inputs found for which FAILS still returns non-nil.
VALUES are failing inputs of SORTS.  FAILS takes a list of inputs."
  (let ((budget 5000)
        (progress t))
    (while progress
      (setq progress nil)
      (let ((index 0))
        (while (and (< index (length values)) (not progress))
          (let ((candidates (tuned-theorem--smaller (nth index sorts)
                                                    (nth index values))))
            (while (and candidates (not progress) (> budget 0))
              (let ((new (append (take index values)
                                 (list (pop candidates))
                                 (nthcdr (1+ index) values))))
                (setq budget (1- budget))
                (when (funcall fails new)
                  (setq values new
                        progress t)))))
          (setq index (1+ index)))))
    values))

;; ============================================================
;; The test
;; ============================================================
(defun tuned-theorem--problem (given claim values)
  "Return why the theorem is wrong for VALUES, `skipped', or nil.
GIVEN and CLAIM are functions of the variables."
  (let ((kept (tuned-theorem--copy values))
        (problem 'skipped))
    (when (ignore-errors (apply given values))
      (setq problem
            (condition-case err
                (if (apply claim values) nil "the claim is nil")
              (error (format "the claim signals %S" err)))))
    (if (equal-including-properties kept values)
        problem
      "the inputs were changed")))

(defun tuned-theorem--check (name variables given claim)
  "Try the theorem NAME on generated values of VARIABLES.
GIVEN and CLAIM are functions of the variables.  Fail the ERT test on a
counterexample, and when too few inputs satisfy GIVEN."
  (let* ((tuned-theorem--state tuned-theorem--seed)
         (sorts (mapcar #'cadr variables))
         (problem (lambda (values)
                    ;; The function gets a copy, so that one that changes its
                    ;; input cannot change what is reported.
                    (let ((problem (tuned-theorem--problem
                                    given claim (tuned-theorem--copy values))))
                      (and (not (eq problem 'skipped)) (list problem)))))
         (cases 0)
         (attempts 0))
    (while (and (< cases tuned-theorem--cases)
                (< attempts tuned-theorem--attempts))
      (let* ((size (min tuned-theorem--max-size (/ attempts 4)))
             (values (mapcar (lambda (sort)
                               (tuned-theorem--generate sort size))
                             sorts))
             (result (funcall problem values)))
        (setq attempts (1+ attempts))
        (when result
          (setq cases (1+ cases))
          (when (car result)
            (setq values (tuned-theorem--shrink
                          sorts values
                          (lambda (values) (car (funcall problem values)))))
            (ert-fail
             (format "theorem/%s: counterexample %S: %s" name
                     (seq-mapn (lambda (variable value)
                                  (list (car variable) value))
                                variables values)
                     (car (funcall problem values))))))))
    (when (< cases tuned-theorem--cases)
      (ert-fail
       (format "theorem/%s: too-few-cases: %d of %d inputs satisfy :given"
               name cases attempts)))))

;; ============================================================
;; Source files
;; ============================================================
(defun tuned-theorem-read (file)
  "Return the theorems at the top level of the source FILE, in order.
Each is the plist of `tuned-theorem--parse' with :file and :line."
  (with-temp-buffer
    (insert-file-contents file)
    (set-syntax-table emacs-lisp-mode-syntax-table)
    (let (theorems)
      (condition-case nil
          (while t
            (forward-comment (point-max))
            (let ((line (line-number-at-pos))
                  (form (read (current-buffer))))
              (when (eq (car-safe form) 'deftheorem)
                (push (append (tuned-theorem--parse
                               (nth 1 form) (nth 2 form) (nthcdr 3 form))
                              (list :file file :line line))
                      theorems))))
        (end-of-file nil))
      (nreverse theorems))))

(defun tuned-theorem-read-directory (directory)
  "Return the theorems of the tuned-*.el files in DIRECTORY.
Signal an error when two theorems have the same name."
  (let ((theorems (mapcan #'tuned-theorem-read
                          (directory-files directory t
                                           "\\`tuned-.*\\.el\\'")))
        names)
    (dolist (theorem theorems)
      (let ((name (plist-get theorem :name)))
        (when (memq name names)
          (error "Two theorems are called %s" name))
        (push name names)))
    theorems))

(defun tuned-theorem-load (file)
  "Load the source FILE and define an ERT test for each of its theorems.
Signal an error when a theorem in the text has no test afterwards.  FILE is
loaded as it is named: in byte code the theorems have expanded to nothing."
  (require 'ert)
  (unless (string-suffix-p ".el" file)
    (error "Theorems are loaded from source, not from %s" file))
  (let ((tests (mapcar (lambda (theorem)
                         (tuned-theorem--test-name (plist-get theorem :name)))
                       (tuned-theorem-read file))))
    ;; The file may have been loaded as a dependency of another one, and ERT
    ;; refuses to define a test twice.
    (dolist (test tests)
      (when (ert-test-boundp test)
        (ert-make-test-unbound test)))
    (let ((tuned-theorem-mode 'ert))
      (load (expand-file-name file) nil t t))
    (dolist (test tests)
      (unless (ert-test-boundp test)
        (error "%s states %s, but loading it defined no such test"
               file test)))
    tests))

(defun tuned-theorem-load-directory (directory)
  "Define an ERT test for each theorem of the files in DIRECTORY.
Return the names of the tests."
  (mapcan #'tuned-theorem-load
          (delete-dups
           (mapcar (lambda (theorem) (plist-get theorem :file))
                   (tuned-theorem-read-directory directory)))))

(provide 'tuned-theorem)
;;; tuned-theorem.el ends here
