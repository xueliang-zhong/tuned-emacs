;;; cover-tests.el --- tests of the ledger -*- lexical-binding: t; -*-

;; Run: emacs -Q --batch -l lean-cover/test/cover-tests.el \
;;        -f ert-run-tests-batch-and-exit
;;
;; These need Emacs 31.1 with native compilation and no Lean.

;;; Code:

(require 'ert)
(setq native-comp-jit-compilation nil)

(defconst cover-tests--dir
  (expand-file-name "../" (file-name-directory (or load-file-name
                                                   buffer-file-name))))
;; `cover.sh test' has the byte code, which is much faster, in the path already.
(unless (locate-library "cover")
  (add-to-list 'load-path (expand-file-name "emacs/" cover-tests--dir)))
(require 'cover)

(defmacro cover-tests--with (source &rest body)
  "Run BODY with the ledger of a lisp/ that has one file, SOURCE."
  (declare (indent 1))
  `(let* ((root (file-name-as-directory (make-temp-file "cover-test-" t)))
          (cover-lisp-dir (expand-file-name "lisp/" root))
          (cover-build-dir (expand-file-name "build/" root))
          cover-functions cover-files cover-index cover-entries cover-callers
          cover-given-away cover--status)
     (unwind-protect
         (progn
           (make-directory cover-lisp-dir)
           (with-temp-file (expand-file-name "sample.el" cover-lisp-dir)
             (insert ";;; -*- lexical-binding: t -*-\n" ,source))
           (cover-ledger)
           ,@body)
       (delete-directory root t))))

(defun cover-tests--rules (name)
  "Return (RULE EXPRESSION) for each entry of NAME, without `callee'."
  (delq nil (mapcar (lambda (e) (unless (eq (nth 1 e) 'callee)
                                  (list (nth 1 e) (nth 3 e))))
                    (gethash name cover-entries))))

;; ============================================================
;; Deterministic and total
;; ============================================================
(defun cover-tests--export (directory)
  "Extract the real lisp/ from nothing and write its ledger to DIRECTORY."
  (let ((cover-build-dir (expand-file-name "build/" directory)))
    (cover-command-export (expand-file-name "ledger/" directory))
    (with-temp-buffer
      (dolist (file (directory-files (expand-file-name "ledger/" directory) t
                                     "\\.el\\'"))
        (insert-file-contents file)
        (goto-char (point-max)))
      (buffer-string))))

(ert-deftest cover-two-runs-are-identical ()
  "Two extractions of lisp/ from nothing give the same bytes, and no byte of
them depends on where the copy was."
  (let ((one (make-temp-file "cover-one-" t)) (two (make-temp-file "cover-two-" t)))
    (unwind-protect
        (let ((a (cover-tests--export one)) (b (cover-tests--export two)))
          (should (> (length a) 100000))
          (should (equal (secure-hash 'sha256 a) (secure-hash 'sha256 b)))
          (should-not (string-match-p (regexp-quote temporary-file-directory) a)))
      (delete-directory one t)
      (delete-directory two t))))

(ert-deftest cover-every-rule-is-needed ()
  "Without a rule for an instruction or an opcode that lisp/ uses, there is no
ledger; without one for another function, the strongest rule takes its place."
  (cover-ledger)
  (let ((instructions nil) (opcodes nil))
    (dolist (function cover-functions)
      (dolist (block (plist-get function :blocks))
        (dolist (insn (cdr block)) (cl-pushnew (car insn) instructions)))
      (cover--walk function (lambda (_ kind _arguments)
                              (when (consp kind) (cl-pushnew (car kind) opcodes)))))
    (should (> (length instructions) 10))
    (should (> (length opcodes) 60))
    ;; One function that uses each is enough to see the extraction stop.
    (cl-flet ((stops-p (uses)
                (let ((function (seq-find uses cover-functions)))
                  (should function)
                  (should-error (cover--read-function function)))))
      (dolist (instruction instructions)
        (let ((cover-instructions (assq-delete-all
                                   instruction (copy-alist cover-instructions))))
          (stops-p (lambda (f)
                     (seq-some (lambda (b) (assq instruction (cdr b)))
                               (plist-get f :blocks))))))
      (dolist (opcode opcodes)
        (let ((user (seq-find
                     (lambda (f)
                       (catch 'uses
                         (cover--walk f (lambda (_ kind _arguments)
                                          (when (equal kind (list opcode))
                                            (throw 'uses t))))
                         nil))
                     cover-functions))
              (cover-opcodes (assq-delete-all opcode (copy-alist cover-opcodes))))
          (should user)
          (should-error (cover--read-function user)))))
    (dolist (entry cover-outside)
      (let ((cover-outside (remq entry cover-outside)))
        (unless (assq (car entry) cover-opcodes)
          (should (member (cover-outside-rules (car entry))
                          (if (or (function-get (car entry) 'side-effect-free)
                                  (function-get (car entry) 'pure))
                              '((domain))
                            '((outside))))))))
    ;; No table names a rule that does not exist.
    (dolist (table (list cover-opcodes cover-outside))
      (dolist (entry table) (mapc #'cover-rule (cdr entry))))))

(defun cover-tests--values ()
  "Return one value of every type."
  (list nil t 'a :k 0 -1 7 (ash 1 70) 1.5 0.0e+NaN "" "abc" "é" "\377" '(1 2)
        '(1 . 2) '((a . 1)) [1 2] (make-hash-table) (point-marker) (make-marker)
        (current-buffer) (selected-window) (selected-frame) #'car
        (lambda (x) x) (make-symbol "u") (make-bool-vector 3 t)
        (record 'foo 1) (make-char-table 'x)
        (with-temp-buffer (current-buffer))))

(ert-deftest cover-what-assumes-nothing-never-signals ()
  "The functions said to assume nothing take arguments of every type.
This is where a wrong table would hide an assumption."
  (let* ((values (cover-tests--values))
         (names (delq nil (mapcar (lambda (e) (and (null (cdr e)) (car e)))
                                  (append cover-opcodes cover-outside)))))
    (setq names (seq-filter (lambda (name)
                              (and (fboundp name) (functionp name)))
                            names))
    (should (> (length names) 20))
    (dolist (name names)
      (pcase-let ((`(,least . ,most) (func-arity name)))
        (dolist (x values)
          (dolist (y (if (and (numberp most) (< most 2)) '(nil) values))
            (let ((arguments (seq-take (list x y nil nil)
                                       (max least (min 2 (if (numberp most) most 2))))))
              (condition-case err (apply name arguments)
                (error (ert-fail (list name arguments err)))))))))))

;; ============================================================
;; The rules
;; ============================================================
(ert-deftest cover-finds-what-a-function-takes-for-granted ()
  "The entries of small functions, compared with a list made by hand."
  (cover-tests--with "
(defun s-nth (s i) (aref s i))
(defun s-loop (n) (while (> n 0) (setq n (1- n))) n)
(defun s-divide (a b) (/ a b))
(defun s-half (a) (/ a 2))
(defun s-same (a b) (eq a b))
(defun s-is-x (a) (eq a 'x))
(defun s-put (cell x) (setcar cell x))
(defun s-visit (b) (with-current-buffer b (insert \"x\")))
(defun s-wait () (sit-for 1))
(defun s-word (s) (and (string-match \"a\" s) (match-beginning 0)))
(defvar s-state nil)
(defun s-set (x) (setq s-state x))
(defun s-get () s-state)
(defun s-call (f) (funcall f 1))
(defun s-quiet () (ignore-errors (s-divide 1 0)))
(defun s-later (b) (run-at-time 1 nil (lambda () (s-visit b))))"
    (pcase-dolist
        (`(,name . ,expected)
         '((s-nth (domain (aref s i)) (range (aref s i)))
           (s-loop (domain (> v0 0)) (domain (1- v0)) (quit (comp-maybe-gc-or-quit))
                   (ends (loop bb_0)))
           (s-divide (domain (/ a b)) (arith (/ a b)))
           (s-half (domain (/ a 2)))
           (s-same (identity (eq a b)))
           (s-is-x)
           (s-put (domain (setcar cell x)) (owned (setcar cell x)))
           (s-visit (domain (set-buffer b)) (alive (set-buffer b))
                    (domain (insert "x")) (current (insert "x"))
                    (writable (insert "x")))
           (s-wait (outside (sit-for 1)) (yields (sit-for 1)))
           (s-word (domain (string-match "a" s))
                   (domain (match-beginning 0)) (match (match-beginning 0)))
           (s-set (keeps (set_internal 's-state x)))
           (s-get (bound (symbol-value 's-state)))
           (s-call (computed (funcall f 1)))
           (s-quiet (handled (condition-case '(error)))
                    (requires (s-divide 1 0)))
           (s-later/1 (requires (s-visit captured0)))))
      (let ((found (seq-remove
                    ;; The type the compiler infers varies with its tables.
                    (lambda (e) (eq (car e) 'predicted))
                    (mapcar (lambda (e)
                              (list (car e)
                                    (if (equal (nth 1 e) 'comp-maybe-gc-or-quit)
                                        '(comp-maybe-gc-or-quit)
                                      (nth 1 e))))
                            (cover-tests--rules name)))))
        (should (equal (list name (sort (mapcar #'prin1-to-string found) #'string<))
                       (list name (sort (mapcar #'prin1-to-string expected)
                                        #'string<))))))
    (should (seq-find (lambda (e) (eq (car e) 'captured))
                      (cover-tests--rules 's-later)))
    (should (equal (gethash 's-visit cover-callers) '(s-later/1)))
    (should (eq (cover-root-p 's-later/1) 'given-away))
    (should-not (cover-root-p 's-divide))))

(ert-deftest cover-a-captured-variable-is-not-a-number ()
  "The IR has a captured variable as a number; the ledger must not."
  (cover-tests--with "
(defun s-adder (n) (lambda (x) (+ x n 0)))"
    (should (member '(domain (+ x captured0))
                    (mapcar (lambda (e)
                              (list (car e) (seq-take (nth 1 e) 3)))
                            (cover-tests--rules 's-adder/1))))))

(ert-deftest cover-closures-of-one-shape-are-kept-apart ()
  "Closures whose byte code differs in the constants only are two functions,
and each belongs to the function that makes it."
  (cover-tests--with "
(defun s-one (x) (lambda () (when (process-live-p x) (delete-process x))))
(defun s-two (x) (lambda () (when (buffer-name x) (kill-buffer x))))"
    (should (member '(outside (delete-process captured0))
                    (cover-tests--rules 's-one/1)))
    (should (member '(outside (kill-buffer captured0))
                    (cover-tests--rules 's-two/1)))
    (should-not (seq-find (lambda (f) (string-prefix-p
                                       "toplevel:" (symbol-name (plist-get f :name))))
                          cover-functions))))

(ert-deftest cover-recursion-has-to-end ()
  "A function that can reach itself through others has an entry for that."
  (cover-tests--with "
(defun s-even (n) (if (= n 0) t (s-odd (1- n))))
(defun s-odd (n) (if (= n 0) nil (s-even (1- n))))
(defun s-user (n) (s-even n))"
    (should (member '(ends (s-odd (1- n))) (cover-tests--rules 's-even)))
    (should (member '(ends (s-even (1- n))) (cover-tests--rules 's-odd)))
    (should-not (assq 'ends (cover-tests--rules 's-user)))))

(ert-deftest cover-ids-survive-an-edit-elsewhere ()
  "Adding a function leaves the ids of the others alone."
  (let (before after)
    (cover-tests--with "(defun s-nth (s i) (aref s i))"
      (setq before (mapcar #'car (gethash 's-nth cover-entries))))
    (cover-tests--with "(defun s-new (x) (car x))\n(defun s-nth (s i) (aref s i))"
      (setq after (mapcar #'car (gethash 's-nth cover-entries))))
    (should before)
    (should (equal before after))))

(ert-deftest cover-says-why-a-function-cannot-be-written ()
  "What the model does not know stops the generator, with a reason, or gives a
function with state."
  (cover-tests--with "
(defvar s-state nil)
(defun s-get () s-state)
(defun s-user () (list (s-get)))
(defun s-same (a b) (eq a b))
(defun s-float () 1.5)
(defun s-vector () [1 2])
(defun s-rest (&rest xs) xs)
(defun s-change (x) (setcar x 1))
(defun s-fail () (error \"No\"))
(defun s-handle () (ignore-errors (s-get)))
(defun s-changed-inside (x)
  (let ((n 0)) (condition-case nil (progn (setq n 1) (car x)) (error n))))
(defun s-fine (a &optional b) (if b (list a) 'no))
(defun s-short (a) (s-fine a))
(defun s-closure (a) (lambda (b) (list a b)))"
    (pcase-dolist (`(,name ,reason)
                   '((s-vector "not modelled") (s-rest "variable number")
                     (s-change "changes a list")
                     (s-changed-inside "changes a local variable")))
      (should (string-match-p reason (or (cover-lean-obstacle name) "nothing"))))
    (dolist (name '(s-same s-float s-fine s-short s-closure s-closure/1))
      (should (cover-lean-pure-p name)))
    (dolist (name '(s-get s-user s-fail s-handle))
      (should-not (cover-lean-pure-p name))
      (should-not (cover-lean-obstacle name)))
    (cl-flet ((text (name) (plist-get (cover-lean-module name) :text)))
      (should (string-search "«s-fine» «a» Val.nil" (text 's-short)))
      ;; A function with state is unknown to the others unless they ask for it.
      (should (string-search "E.run \"s-get\" []" (text 's-user)))
      (should (string-search "Val.closure \"s-closure/1\" (Val.cons «a» Val.nil)"
                             (text 's-closure)))
      ;; What runs later cannot rely on the state it was made in.
      (should (string-search "(«captured0» «b» : Val)" (text 's-closure/1))))))

(provide 'cover-tests)
;;; cover-tests.el ends here
