;;; cover-lean-tests.el --- the Lean side against Emacs -*- lexical-binding: t; -*-

;; Run: lean-cover/cover.sh test
;;
;; A proof is about definitions that were generated.  These tests run them and
;; the real functions on the same arguments, and check that `cover.sh check'
;; does not take a false proof.

;;; Code:

(require 'cover-tests (expand-file-name "cover-tests.el"
                                        (file-name-directory load-file-name)))

;; ============================================================
;; Values
;; ============================================================
(defvar cover-tests--state 1 "The state of the generator of random numbers.")

(defun cover-tests--random (n)
  "Return a number from 0 below N, the same in every run."
  (setq cover-tests--state (mod (+ (* cover-tests--state 1103515245) 12345)
                                (ash 1 31)))
  (mod (ash cover-tests--state -8) n))

(defvar cover-tests--objects nil "The objects met so far; equal ones are one.")

(defconst cover-tests--samples
  (list 1.5 2.0 (copy-marker 1) (vector 1 2) (vector) (make-symbol "x") "\377"
        (make-hash-table) (current-buffer) (record 'foo 1)
        (make-bool-vector 3 t))
  "One value of each kind that the model does not look into.")

(defun cover-tests--text (string)
  "Return the characters of STRING as the codec of the model writes them."
  (mapconcat #'number-to-string (append string nil) "."))

(defun cover-tests--unicode-p (string)
  "Return non-nil when STRING has only characters of Unicode."
  (let ((most (if (multibyte-string-p string) #x10ffff 127)))
    (seq-every-p (lambda (c) (and (<= c most) (not (<= #xd800 c #xdfff))))
                 string)))

(defun cover-tests--write (value)
  "Return VALUE as the codec of the model writes it."
  (cond ((integerp value) (format "i%d" value))
        ((and (symbolp value) (eq value (intern-soft (symbol-name value))))
         (concat "y" (cover-tests--text (symbol-name value))))
        ((and (stringp value) (cover-tests--unicode-p value))
         (concat "s" (cover-tests--text value)))
        ((consp value) (format "c %s %s" (cover-tests--write (car value))
                               (cover-tests--write (cdr value))))
        (t
         (unless (member value cover-tests--objects)
           (setq cover-tests--objects
                 (append cover-tests--objects (list value))))
         (format "%s%d"
                 (cond ((floatp value) "f") ((markerp value) "m")
                       ((stringp value) "r") ((symbolp value) "u")
                       ((or (arrayp value) (recordp value)
                            (byte-code-function-p value))
                        "a")
                       (t "o"))
                 (seq-position cover-tests--objects value #'equal)))))

(defun cover-tests--value (depth)
  "Return a random value, with lists down to DEPTH."
  (pcase (cover-tests--random (if (> depth 0) 14 9))
    ((or 0 1) (- (cover-tests--random 7) 2))
    (2 (nth (cover-tests--random 4) (list 92 77 (ash 1 70) -30)))
    ((or 3 4) (nth (cover-tests--random 7) '("" "a" "a\\$b$" "$" "é中" "abc" "ref: refs/heads/x")))
    ((or 5 6) (nth (cover-tests--random 5) '(nil t a list int)))
    (7 nil)
    (8 (nth (cover-tests--random (length cover-tests--samples))
            cover-tests--samples))
    ((or 9 10 11)
     (cl-loop repeat (cover-tests--random 4)
              collect (cover-tests--value (1- depth))))
    (_ (cons (cover-tests--value (1- depth)) (cover-tests--value (1- depth))))))

(defun cover-tests--arguments (count i)
  "Return COUNT arguments; I, the number of the case, chooses what kind."
  (let ((kind (mod i 4)))
    (cl-loop repeat count
             collect (pcase kind
                       (0 (- (cover-tests--random 40) 5))
                       (1 (cover-tests--random 6))
                       (_ (cover-tests--value 3))))))

;; ============================================================
;; Running both sides
;; ============================================================
(defun cover-tests--outcome (function arguments)
  "Return what FUNCTION does with ARGUMENTS, as the model writes it."
  (condition-case err
      (with-timeout (2 "endless")
        (concat "ok " (cover-tests--write
                       (apply function (copy-tree arguments)))))
    (args-out-of-range
     (concat "args-out-of-range " (cover-tests--write (cdr err))))
    (arith-error "arith-error")
    (wrong-type-argument (format "wrong-type-argument %s %s" (nth 1 err)
                                 (cover-tests--write (nth 2 err))))
    (wrong-number-of-arguments "wrong-number-of-arguments")))

(defun cover-tests--compare (directory table cases same-signal)
  "Run CASES, of (NAME FUNCTION . ARGUMENTS), on TABLE in the project DIRECTORY.
Fail where the answer is not that of Emacs.  `outside' says nothing, so it
agrees with all.  Unless SAME-SIGNAL, it is enough that both signal: byte code
gives other data than the function in a few signals.
Return how many answers were `outside'."
  (let ((file (make-temp-file "cover-cases-")) (outside 0)
        (default-directory directory) answers)
    (unwind-protect
        (progn
          (with-temp-file file
            (dolist (case cases)
              (insert (string-join (cons (car case)
                                         (mapcar #'cover-tests--write (cddr case)))
                                   " ")
                      "\n")))
          (with-temp-buffer
            (let ((coding-system-for-read 'utf-8))
              (unless (eq 0 (call-process "lake" nil '(t nil) nil "exe"
                                          "cover-run" table file))
                (ert-fail (buffer-string))))
            (setq answers (split-string (buffer-string) "\n" t)))
          (should (= (length answers) (length cases)))
          (cl-loop
           for case in cases for answer in answers
           do (if (equal answer "outside") (cl-incf outside)
                (let ((real (cover-tests--outcome (cadr case) (cddr case))))
                  (unless (or (equal answer real)
                              (and (not same-signal)
                                   (not (string-prefix-p "ok " answer))
                                   (not (string-prefix-p "ok " real))
                                   (not (equal answer "endless"))))
                    (ert-fail (format "%S\n  Lean:  %s\n  Emacs: %s"
                                      (cons (car case) (cddr case))
                                      answer real)))))))
      (delete-file file))
    outside))

(defmacro cover-tests--with-project (&rest body)
  "Run BODY with DIRECTORY bound to a copy of the Lean project."
  (declare (indent 0))
  `(let ((directory (file-name-as-directory (make-temp-file "cover-lean-" t))))
     (unwind-protect
         (progn
           (dolist (name '(".lake" "Cover" "CoverRun.lean" "Cover.lean" "lakefile.toml"
                           "lake-manifest.json" "lean-toolchain" "covered.txt"))
             (let ((from (expand-file-name name cover-tests--dir))
                   (to (expand-file-name name directory)))
               (if (file-directory-p from) (copy-directory from to nil t t)
                 (copy-file from to nil t))))
           ,@body)
       (delete-directory directory t))))

(ert-deftest cover-primitives-agree-with-emacs ()
  "Every primitive returns the same value or the same signal as in Emacs."
  (let* ((default-directory cover-tests--dir)
         (names (split-string (cdr (cover--lake "exe" "cover-run" "primitives"))
                              "\n" t))
         (names (seq-remove (lambda (n) (string-search " " n)) names))
         (cover-tests--state 1) cases)
    ;; What the generator uses is what is tested.
    (should (equal (sort (copy-sequence names) #'string<)
                   (sort (mapcar (lambda (e) (symbol-name (car e)))
                                 (assq-delete-all
                                  'negate (copy-alist cover-lean--primitives)))
                         #'string<)))
    (dolist (name names)
      (pcase-let ((`(,least . ,most)
                   (pcase (cddr (assq (intern name) cover-lean--primitives))
                     ('(list) '(0 . 4))
                     (`(2 ,_ ,least) (cons least 4))
                     (`((,least . ,most)) (cons least most))
                     (`(,count) (cons count count)))))
        (dotimes (i 300)
          (let ((count (+ least (cover-tests--random (1+ (- most least))))))
            (push (append (list name (intern name))
                          (cover-tests--arguments count i))
                  cases)))))
    (let ((outside (cover-tests--compare cover-tests--dir "primitives" cases t)))
      ;; The model must not hide behind `outside'.
      (should (< outside (/ (length cases) 8))))))

(defun cover-tests--define (file)
  "Evaluate the definitions in FILE of lisp/ and nothing else.
To load it would run code that is meant for the user's own Emacs: some files
turn on modes that write to `user-emacs-directory'."
  (with-temp-buffer
    (insert-file-contents (expand-file-name file cover-lisp-dir))
    (let (form)
      (while (setq form (condition-case nil (read (current-buffer))
                          (end-of-file nil)))
        (when (memq (car-safe form) '(defun defsubst defalias defmacro cl-defun
                                       cl-defsubst cl-defstruct))
          (eval form t))))))

(ert-deftest cover-generated-functions-agree-with-the-lisp ()
  "Every function of lisp/ that can be written as Lean does the same there."
  (cover-ledger)
  (let* ((names (seq-remove #'cover-lean-obstacle
                            (mapcar (lambda (f) (plist-get f :name))
                                    cover-functions)))
         (cover-tests--state 1) cases)
    (should (> (length names) 40))
    (cover-tests--with-project
      ;; All of them, and none of the proofs.
      (let ((modules (cover-lean-closure names)))
        (dolist (module modules)
          (cover--write (expand-file-name
                         (format "Cover/Generated/%s.lean" (car module)) directory)
                        (cdr module)))
        (cover--write (expand-file-name "Cover/Generated/Table.lean" directory)
                      (cover--table (mapcar #'car modules))))
      (dolist (file (seq-uniq (mapcar (lambda (name)
                                        (plist-get (cover-function name) :file))
                                      names)))
        (cover-tests--define file))
      (dolist (name names)
        (dotimes (i 200)
          (push (append (list (symbol-name name) name)
                        (cover-tests--arguments
                         (length (plist-get (cover-function name) :parameters)) i))
                cases)))
      (let ((default-directory directory))
        (with-temp-buffer
          (unless (eq 0 (call-process "lake" nil t nil "build" "cover-run"))
            (ert-fail (buffer-string)))))
      (cover-tests--compare directory "generated" cases nil))))

;; ============================================================
;; False proofs
;; ============================================================
(defun cover-tests--check (directory)
  "Return the error of `cover.sh check' in the project DIRECTORY, or nil."
  (let ((cover-dir directory) (cover--status nil)
        (standard-output #'ignore))
    (make-directory (expand-file-name ".build" directory) t)
    (condition-case err (progn (cover-command-check) nil)
      (error (error-message-string err)))))

(ert-deftest cover-check-refuses-a-false-proof ()
  "Each way to claim more than was shown makes the check fail."
  (cover-tests--with-project
    (let* ((name "tuned-git-core--label")
           (file (expand-file-name (format "Cover/Proofs/%s.lean" name) directory))
           (good (cover--read file)))
      (cl-flet ((refused (from to reason)
                  (should (string-search from good))
                  (cover--write file (string-replace from to good))
                  (let ((problem (cover-tests--check directory)))
                    (should (string-match-p reason (or problem "accepted"))))))
        (should-not (cover-tests--check directory))
        ;; A hole.
        (refused "simp [elisp, «tuned-git-core--label».post]" "sorry" "uses sorry")
        ;; An axiom, in the open.
        (refused "theorem «tuned-git-core--label».covered :"
                 "axiom «tuned-git-core--label».covered :" "")
        (refused "namespace Cover.Lisp\n"
                 "namespace Cover.Lisp\n\naxiom wrong : False\n" "axiom")
        ;; A contract that nothing satisfies.
        (refused "Prop := True" "Prop := False" "lake build failed")
        ;; The right name on another statement.
        (refused "theorem «tuned-git-core--label».covered :"
                 "theorem «tuned-git-core--label».covered : True := trivial\n\ntheorem other :"
                 "does not show the statement")
        ;; Nothing is promised to everyone any more.
        (refused "theorem «tuned-git-core--label».total" "theorem other"
                 "now asks something")
        ;; No proof at all.
        (delete-file file)
        (should (string-match-p "Out of date\\|its proof is gone"
                                (or (cover-tests--check directory) "accepted")))))))

(ert-deftest cover-check-notices-a-change-of-the-lisp ()
  "Breaking a covered function in lisp/ turns the check red."
  (cover-tests--with-project
    (let* ((root (file-name-as-directory (make-temp-file "cover-lisp-" t)))
           (cover-build-dir (expand-file-name "build/" root)))
      (unwind-protect
          (progn
            (copy-directory cover-lisp-dir (expand-file-name "lisp" root) nil t t)
            (copy-file (expand-file-name "../VERSION" cover-lisp-dir) root)
            (let* ((cover-lisp-dir (expand-file-name "lisp/" root))
                   (file (expand-file-name "tuned-markdown-math.el" cover-lisp-dir))
                   (text (cover--read file)))
              (should (string-search "(<= (+ i (length close)) length)" text))
              ;; It would look one place too far.
              (cover--write file (string-replace
                                  "(<= (+ i (length close)) length)"
                                  "(<= (+ i (length close)) (1+ length))" text))
              (should (string-match-p "The Lisp has changed"
                                      (or (cover-tests--check directory)
                                          "accepted")))
              ;; Generating again does not help: the claim is false now.
              (let ((cover-dir directory)) (cover-ledger) (cover--sync))
              (should (string-match-p "lake build failed"
                                      (or (cover-tests--check directory)
                                          "accepted")))))
        (delete-directory root t)))))

(provide 'cover-lean-tests)
;;; cover-lean-tests.el ends here
