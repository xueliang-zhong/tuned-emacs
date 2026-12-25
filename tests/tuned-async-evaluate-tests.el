;;; tuned-async-evaluate-tests.el --- tests for the program of a child -*- lexical-binding: t; -*-

;; Run: emacs -Q --batch -L lisp -L tests -l tests/tuned-async-evaluate-tests.el -f ert-run-tests-batch-and-exit
;;
;; The choice itself is compared with its Lean model in
;; tuned-pure-model-tests.el.  Here the names on the list are used in both
;; programs, when lemacs is built (cd lemacs && lake build).

;;; Code:

(require 'ert)
(require 'cl-lib)
(require 'tuned-async-evaluate)

(defconst tuned-async-evaluate-tests--lemacs
  (expand-file-name "../lemacs/.lake/build/bin/lemacs"
                    (file-name-directory (or load-file-name buffer-file-name)))
  "The fast program, when it is built.")

(defconst tuned-async-evaluate-tests--forms
  '((let ((n 0) (l nil))
      (while (< n 4) (setq n (1+ n)) (push (* n n) l))
      (list n l (pop l) (reverse l) (nreverse l)))
    (progn (defun zz-fib (n) "Doc." (if (< n 2) n (+ (zz-fib (1- n)) (zz-fib (- n 2)))))
           (list (zz-fib 18) (mapcar #'zz-fib '(1 5)) (funcall 'zz-fib 7)))
    (let ((k 3)) (list (defun zz-count (x) (setq k (+ k x))) (zz-count 1) (zz-count 1) k))
    (let ((zz-x 1)) (defun zz-opt (a &optional b &rest c) (list a b c zz-x))
         (list (zz-opt 1) (zz-opt 1 2 3 4) (condition-case nil (zz-opt) (wrong-number-of-arguments 'arity))))
    (progn (defun zz-even (n) (or (= n 0) (zz-odd (1- n)))) (defun zz-odd (n) (and (/= n 0) (zz-even (1- n))))
           (list (zz-even 40) (zz-odd 40)))
    (progn (defun zz-twice (x) (* 2 x)) (defun zz-twice (x) (* 3 x)) (zz-twice 2))
    (list (condition-case e (zz-nothing 1) (error e))
          (progn (defun zz-free () zz-unbound) (condition-case e (let ((zz-unbound 1)) (zz-free)) (error e))))
    (progn (defun zz-walk (tree) (cond ((null tree) 0) ((consp tree) (+ (zz-walk (car tree)) (zz-walk (cdr tree)))) (t 1)))
           (zz-walk '(1 (2 3) ((4)))))
    (let* ((x 1) (y (1+ x))) (cond ((> x y) 'more) ((and x (not nil)) (or nil (list x y)))))
    (if (null nil) (progn 1 2) 3)
    (list (when t 1) (unless t 1) (prog1 1 2) (prog2 1 2 3) (identity 5) (ignore 1))
    (let ((s 0)) (dolist (x '(1 2 3) s) (setq s (+ s x))))
    (let ((s nil)) (dotimes (i 3) (push i s)) s)
    (list (catch 'tag-a (throw 'tag-a 7)) (ignore-errors (car 5)))
    (let ((done nil)) (list (condition-case e (unwind-protect (error "Bad %d" 3) (setq done t)) (error e)) done))
    (condition-case e (signal 'wrong-type-argument '(1 2)) (error e))
    (list (funcall #'+ 1 2) (apply #'max '(3 9 2)) (funcall (function car) '(1)) (quote zz))
    (list (eq 'zz 'zz) (eql 1.5 1.5) (equal '(1 "a") '(1 "a")) (consp nil) (atom 1) (listp nil) (symbolp 'zz) (stringp "") (integerp 1.0) (floatp 1.0) (numberp 1) (vectorp [1]) (zerop 0) (natnump -1))
    (list (- 5) (- 5 2 1) (/ 7 2) (/ -7 2) (/ 7 2.0) (% -7 2) (mod -7 2) (1- 3) (= 1 1.0) (/= 1 2) (<= 1 2) (>= 1 2) (min 2 1.5) (abs -3))
    (list (floor -7 2) (ceiling 2.1) (round 2.5) (truncate -2.7) (float 3) (sqrt 2) (logand 12 10) (logior 12 10) (logxor 12 10) (lognot 5) (ash 1 70) (ash -9 -1))
    (list (number-to-string 0.1) (number-to-string 1e21) (string-to-number "12.5x") (* 99999999999 99999999999))
    (condition-case e (/ 1 0) (error e))
    (list (cons 1 2) (cdr '(1 2)) (caar '((1))) (cadr '(1 2)) (cdar '((1 2))) (cddr '(1 2 3)) (nth 1 '(1 2)) (nthcdr 2 '(1 2 3)) (last '(1 2)) (butlast '(1 2 3)))
    (list (append '(1) '(2) nil) (append [1 2] nil) (nconc (list 1) (list 2)) (length "abc") (length [1 2]))
    (let ((c (list 1 2 3))) (setcar c 9) (setcdr (cdr c) nil) c)
    (list (memq 'b '(a b c)) (member "b" '("a" "b")) (assq 'b '((a . 1) (b . 2))) (assoc "b" '(("b" . 2))) (rassq 2 '((a . 2))) (rassoc "x" '((a . "x"))) (alist-get 'b '((b . 3))) (plist-get '(:a 1 :b 2) :b))
    (list (delq 'a (list 'a 'b 'a)) (delete "a" (list "a" "b")) (remove 1 '(1 2)) (remq 'a '(a b)) (delete-dups (list 1 2 1)) (take 2 '(1 2 3)) (number-sequence 1 7 3) (make-list 2 'x) (copy-sequence "abc"))
    (list (mapcar #'1+ '(1 2)) (mapc #'ignore '(1)) (mapconcat #'number-to-string '(1 2) "-") (mapcan (lambda (x) (list x x)) '(1 2)))
    (list (sort (list 3 1 2) #'<) (sort '((2 . "b") (1 . "a")) (lambda (a b) (< (car a) (car b)))) (sort (list "b" "a") #'string<))
    (let ((v (vector 1 2 3))) (aset v 0 'x) (list v (aref v 0) (elt v 2) (vconcat [1] '(2)) (make-vector 2 0)))
    (list (seq-filter #'zerop '(0 1 0)) (seq-remove #'zerop '(0 1)) (seq-reduce #'+ [1 2] 0) (seq-find #'zerop '(1 0)) (seq-some #'zerop '(1)) (seq-every-p #'numberp '(1 2)) (seq-uniq '(1 1 2)))
    (list (concat "a" "b") (substring "hello" 1 -1) (format "%5d|%-4s|%S|%.2f|%x|%05.1f" 42 "ab" "q\"" 3.14159 255 2.5) (string= "a" "a") (string< "a" "b") (string-equal "a" "b") (string-lessp "b" "a"))
    (list (string-prefix-p "ab" "abc") (string-suffix-p "bc" "abc") (string-search "c" "abc") (string-replace "a" "xx" "banana") (string-join '("a" "b") ",") (string-trim "  a ") (split-string " a  b ") (split-string "a,b,,c" ",") (string-empty-p ""))
    (list (string-match "b\\(.\\)" "abcd") (match-string 1 "abcd") (match-beginning 0) (match-end 1) (string-match-p "z" "abc") (regexp-quote "a.b") (replace-regexp-in-string "[aeiou]" #'upcase "hello") (downcase "ABC"))
    (let ((h (make-hash-table :test 'equal)) (out nil))
      (dolist (w (split-string "b a b c a b")) (puthash w (1+ (gethash w h 0)) h))
      (remhash "c" h)
      (maphash (lambda (k v) (push (cons k v) out)) h)
      (list out (hash-table-count h) (hash-table-count (clrhash h))))
    (with-temp-buffer
      (insert "one 1\ntwo 22\n")
      (goto-char (point-min))
      (let ((r nil))
        (while (re-search-forward "\\([a-z]+\\) \\([0-9]+\\)" nil t)
          (push (cons (match-string 1) (string-to-number (match-string 2))) r))
        (goto-char (point-min))
        (list r (bobp) (bolp) (progn (forward-char 1) (looking-at "ne")) (progn (forward-line 1) (point)) (eolp) (eobp)
              (search-forward "tw") (progn (goto-char 1) (search-forward "one") (replace-match "uno") (buffer-substring 1 6))
              (progn (delete-region 1 3) (buffer-string)) (point-max)))))
  "Forms that together use every name on the list.")

(defun tuned-async-evaluate-tests--wait (proc)
  "Wait for PROC and return its result."
  (let ((end (+ (float-time) 60)))
    (while (and (null (tuned-async-evaluate-result proc)) (< (float-time) end))
      (accept-process-output nil 0.05))
    (tuned-async-evaluate-result proc)))

(defun tuned-async-evaluate-tests--symbols (form)
  "Return the symbols in FORM."
  (cond ((and form (symbolp form)) (list form))
        ((vectorp form) (mapcan #'tuned-async-evaluate-tests--symbols (append form nil)))
        ((consp form) (nconc (tuned-async-evaluate-tests--symbols (car form))
                             (tuned-async-evaluate-tests--symbols (cdr form))))))

(ert-deftest tuned-async-evaluate-the-option-is-off ()
  "Without the option the command line is the one it always was."
  (should-not (default-value 'tuned-async-evaluate-fast-program))
  (should-not (tuned-async-evaluate--choose-program '(+ 1 2) nil nil))
  (should (equal (tuned-async-evaluate--command "n0" nil nil)
                 (tuned-async-evaluate--command "n0")))
  (should (equal (car (tuned-async-evaluate--command "n0"))
                 (expand-file-name invocation-name invocation-directory))))

(ert-deftest tuned-async-evaluate-emacs-keeps-what-needs-emacs ()
  "Forms with effects, unknown code or no plain text stay with Emacs."
  (let ((tuned-async-evaluate-fast-program
         (expand-file-name invocation-name invocation-directory)))
    (should (tuned-async-evaluate--choose-program '(+ 1 2) nil nil))
    (dolist (form (list '(delete-file "x") '(funcall 'delete-file "x")
                        '(native-compile "x.el") '(insert-file-contents "x")
                        '(let ((load-path nil)) 1) '(mapcar 'load '("x"))
                        '(%process "sh") '(eval '(+ 1 2)) '(list "é")
                        (list 'list (propertize "a" 'face 'bold))
                        '(defun car (x) x) '(defun cl-loop (x) x) '(funcall 'defun)
                        '(defun delete-file (f) f) '(let ((argv 1)) argv)
                        '(should 1) '(defun) '(defmacro zz-m () 1)
                        (list 'list (make-hash-table)) (list (make-symbol "car") nil)))
      (should-not (tuned-async-evaluate--choose-program form nil nil)))
    (should-not (tuned-async-evaluate--choose-program '(+ 1 2) "/profile" nil))
    (should-not (tuned-async-evaluate--choose-program '(+ 1 2) nil '("/lib")))
    (let ((circular (list 1 2)))
      (setcdr (cdr circular) circular)
      (should-not (tuned-async-evaluate--choose-program circular nil nil))))
  (let ((tuned-async-evaluate-fast-program "/nonexistent/program"))
    (should-not (tuned-async-evaluate--choose-program '(+ 1 2) nil nil))))

(ert-deftest tuned-async-evaluate-the-sample-covers-the-list ()
  "Every name on the list is used in the forms that are compared."
  (should-not (cl-set-difference
               tuned-async-evaluate--fast-names
               (tuned-async-evaluate-tests--symbols
                tuned-async-evaluate-tests--forms))))

(ert-deftest tuned-async-evaluate-lemacs-has-no-names-of-its-own ()
  "What lemacs has and a bare Emacs does not is reserved.
Otherwise a form could define or bind a name that means something there."
  (skip-unless (file-executable-p tuned-async-evaluate-tests--lemacs))
  (let* ((ours (with-temp-buffer
                 (call-process tuned-async-evaluate-tests--lemacs nil t nil "--batch" "--eval"
                               "(mapatoms (lambda (s) (when (or (fboundp s) (special-variable-p s)) (princ (format \"%s\\n\" s)))))")
                 (split-string (buffer-string) "\n" t)))
         (others (seq-remove (lambda (name) (string-match-p tuned-async-evaluate--fast-reserved name))
                             ours))
         (proc (tuned-async-evaluate
                `(seq-remove (lambda (name) (let ((s (intern name))) (or (fboundp s) (boundp s))))
                             ',others))))
    (should (> (length ours) 1000))
    (should (equal (tuned-async-evaluate-tests--wait proc) '(:ok nil)))))

(ert-deftest tuned-async-evaluate-both-programs-agree ()
  "Each sample form has the same value in a bare Emacs and in lemacs."
  (skip-unless (file-executable-p tuned-async-evaluate-tests--lemacs))
  (let* ((form `(list ,@(mapcar (lambda (form) `(condition-case zz-e ,form (error (list 'zz-failed zz-e))))
                                tuned-async-evaluate-tests--forms)))
         (emacs (tuned-async-evaluate form))
         (tuned-async-evaluate-fast-program tuned-async-evaluate-tests--lemacs)
         (fast (tuned-async-evaluate form))
         (want (tuned-async-evaluate-tests--wait emacs))
         (got (tuned-async-evaluate-tests--wait fast)))
    (should (equal (car (process-command fast)) tuned-async-evaluate-tests--lemacs))
    ;; When this test runs inside lemacs, the default child is lemacs too:
    ;; there is no second program to tell apart.
    (unless (equal (expand-file-name invocation-name invocation-directory)
                   tuned-async-evaluate-tests--lemacs)
      (should-not (equal (car (process-command emacs)) tuned-async-evaluate-tests--lemacs)))
    (should (eq (car want) :ok))
    (cl-loop for form in tuned-async-evaluate-tests--forms
             for a in (cadr want) for b in (cadr got)
             do (should (equal (list form a) (list form b))))
    (should (equal want got))))

(ert-deftest tuned-async-evaluate-fast-child-reports-errors ()
  "An error in the fast program arrives as an error, once."
  (skip-unless (file-executable-p tuned-async-evaluate-tests--lemacs))
  (let* ((tuned-async-evaluate-fast-program tuned-async-evaluate-tests--lemacs)
         (calls 0)
         (proc (tuned-async-evaluate '(car 5) (lambda (_) (setq calls (1+ calls))))))
    (should (equal (tuned-async-evaluate-tests--wait proc)
                   '(:error "Wrong type argument: listp, 5")))
    (accept-process-output nil 0.2)
    (should (= calls 1))))

(provide 'tuned-async-evaluate-tests)
;;; tuned-async-evaluate-tests.el ends here
