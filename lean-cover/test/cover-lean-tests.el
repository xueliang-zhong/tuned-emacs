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
                              ;; A function has a name in the model only.
                              (and (string-match-p " x[0-9.]+ " answer)
                                   (string-prefix-p "ok " real))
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
  (let* ((names (seq-filter #'cover-lean-pure-p
                            (mapcar (lambda (f) (plist-get f :name))
                                    (seq-filter (lambda (f) (plist-get f :line))
                                                cover-functions))))
         (cover-tests--state 1) cases)
    (should (> (length names) 40))
    (cover-tests--with-project
      ;; All of them, and none of the proofs.
      (let ((modules (cover-lean-closure names)))
        (dolist (module modules)
          (cover--write (expand-file-name
                         (format "Cover/Generated/%s.lean"
                                 (cover-lean-file-name (car module)))
                         directory)
                        (plist-get (cdr module) :text)))
        (cover--write (expand-file-name "Cover/Generated/Table.lean" directory)
                      (cover--table (cover--testable modules))))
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
;; State
;; ============================================================
(defconst cover-tests--stateful "
(defvar s-a 1)
(defvar s-b 2)
(defvar-local s-c 3)
(defun s-set (b x y) (setq s-a x s-c y) (list s-a s-b s-c))
(defun s-visit (b x y)
  (when (buffer-live-p b) (with-current-buffer b (setq s-a x s-c y) (list s-a s-c))))
(defun s-jump (b x y) (set-buffer b) (setq s-c x) (list (current-buffer) s-c))
(defun s-let (b x y)
  (let ((s-a x) (s-c y)) (setq s-b (list s-a s-c)) (setq s-a 7 s-c 8)) (list s-a s-b s-c))
(defun s-let-elsewhere (b x y)
  (list (let ((s-a x) (s-c y)) (set-buffer b) (setq s-a 5 s-c 6) (list s-a s-c)) s-a s-c))
(defun s-nested (b x y)
  (let ((s-a x)) (save-current-buffer (let ((s-a y)) (set-buffer b) (setq s-b s-a))
    (setq s-c s-a)) (list s-a s-b s-c (current-buffer))))
(defun s-excursion (b x y)
  (save-excursion (set-buffer b) (setq s-c x)) (list s-c (current-buffer)))
(defun s-same (b x y) (list (eq b (current-buffer)) (buffer-live-p b) (eq x 'a)))
(defun s-loop (b x y)
  (let ((n 0)) (while (< n 3) (setq s-a (cons n s-a) n (1+ n))) s-a))
(defun s-bound (b x y) (list (boundp 's-a) (boundp 's-nowhere)))
(defun s-void (b x y) (if (buffer-live-p b) s-nowhere (setq s-a s-nowhere)))
(defun s-catch (b x y) (condition-case e (car x) (error (list 'caught e))))
(defun s-catch-range (b x y) (condition-case e (aref \"abc\" x) (error e)))
(defun s-catch-arith (b x y) (condition-case e (/ x 0) (error e)))
(defun s-catch-void (b x y) (condition-case e s-nowhere (error e)))
(defun s-catch-other (b x y) (condition-case nil (car x) (arith-error 'no)))
(defun s-catch-dead (b x y)
  (condition-case e (with-current-buffer b (setq s-c x) (car y))
    (error (list e s-c (current-buffer)))))
(defun s-catch-let (b x y)
  (let ((s-a 5))
    (condition-case nil
        (let ((s-a 6) (s-c x)) (set-buffer b) (setq s-b (list s-a s-c)) (car x))
      (error (list s-a s-b s-c (current-buffer))))))
(defun s-catch-inner (b x y)
  (condition-case e
      (condition-case nil (progn (setq s-a y) (car x)) (void-variable 'inner))
    (wrong-type-argument (list 'outer s-a (cdr e)))))
(defun s-again (b x y)
  (condition-case e
      (condition-case i (car x) (error (setq s-b 'seen) (signal (car i) (cdr i))))
    (wrong-type-argument (list s-b e))))
(defun s-signal (b x y)
  (condition-case e (signal 'args-out-of-range (list x y)) (error e)))
(defun s-escape (b x y) (setq s-a x) (signal 'arith-error nil))
(defun s-user-error (b x y) (condition-case e (user-error \"No\") (error (car e))))
(defun s-throw (b x y)
  (catch 'out
    (condition-case nil
        (let ((s-a 9)) (when (eq x 'a) (throw 'out (list s-a y))) (car x))
      (error (list 'error s-a)))))
(defun s-throw-past (b x y)
  (catch 'out (catch 'in (when (eq x 'a) (throw 'out y)) (setq s-a 'in)) (list s-a)))
(defun s-catch-loop (b x y)
  (let ((n 0))
    (while (< n 3) (condition-case nil (progn (setq s-b n) (car x)) (error (setq s-a n)))
      (setq n (1+ n)))
    (list n s-a s-b)))
" "Functions that use every part of the state model and nothing unknown.
Each takes a buffer and two values.")

(defconst cover-tests--state-names
  '(s-set s-visit s-jump s-let s-let-elsewhere s-nested s-excursion s-same
    s-loop s-bound s-void s-catch s-catch-range
    s-catch-arith s-catch-void s-catch-other s-catch-dead s-catch-let
    s-catch-inner s-again s-signal s-escape s-user-error s-throw s-throw-past
    s-catch-loop))

(defun cover-tests--state-runner (names)
  "Return a Lean program that runs NAMES in a world the tests set up too."
  (concat
   "import Cover.Semantics.Codec\n"
   (mapconcat (lambda (n) (cover-lean-import "Generated" n)) names "")
   "open Cover\n
def E : Emacs := ⟨fun _ _ w => (.ok .nil, w), fun w => w.other, fun _ _ => false⟩

/-- Buffer 0 is current, 1 is alive with a local s-a, 2 was killed. -/
def start : World where
  vars n := match n with
    | \"s-a\" => some (.int 1) | \"s-b\" => some (.int 2) | \"s-c\" => some (.int 3)
    | _ => none
  locals b n := if b = 1 ∧ n = \"s-a\" then some (.int 10) else none
  auto n := n = \"s-c\"
  live := [0, 1]
  next := 3
  current := 0
  undo := []
  other := 0

/-- What can be seen of a world: the variables in the live buffers. -/
def seen (w : World) : String :=
  let all := [0, 1].flatMap fun b => [\"s-a\", \"s-b\", \"s-c\"].map fun n =>
    match { w with current := b }.value n with
    | some v => Codec.write v
    | none => \"void\"
  s!\"{w.current} {w.undo.length} {\"; \".intercalate all}\"

def functions : List (String × (Emacs → Val → Val → Val → Act Val)) := ["
   (mapconcat (lambda (n) (format "(\"%s\", Lisp.%s)" n (cover-lean-name n))) names ", ")
   "]

def main (args : List String) : IO Unit := do
  for line in (← IO.FS.lines args.head!) do
    match line.splitOn \" \" with
    | name :: words =>
        match functions.lookup name, Codec.readAll words.length words with
        | some f, some [b, x, y] =>
            match f E b x y start with
            | none => IO.println \"endless\"
            | some (r, w) =>
                IO.println s!\"{Codec.writeRes (match r with | .ok v => pure v | .error e => throw e)} | {seen w}\"
        | _, _ => IO.println \"unreadable\"
    | _ => IO.println \"unreadable\"
"))

(defun cover-tests--state-real (name b x y)
  "Return what NAME does with the buffer number B, X and Y in this Emacs.
The buffers and variables are set up as in `cover-tests--state-runner'."
  (let* ((buffers (list (generate-new-buffer "s0") (generate-new-buffer "s1")
                        (generate-new-buffer "s2")))
         (cover-tests--objects nil)
         (buffer (nth b buffers))
         ;; Buffers are written by their number here.
         (write (lambda (value)
                  (cl-labels ((w (v)
                                (cond ((bufferp v)
                                       (format "b%d" (seq-position buffers v)))
                                      ((consp v)
                                       (format "c %s %s" (w (car v)) (w (cdr v))))
                                      (t (cover-tests--write v)))))
                    (w value)))))
    (unwind-protect
        (progn
          (set-default 's-a 1) (set-default 's-b 2) (set-default 's-c 3)
          (with-current-buffer (nth 1 buffers) (setq-local s-a 10))
          (kill-buffer (nth 2 buffers))
          (with-temp-buffer
            (set-buffer (nth 0 buffers))
            (let ((outcome
                   (condition-case err
                       (concat "ok " (funcall write (funcall name buffer x y)))
                     (void-variable
                      (concat "void-variable " (cover-tests--write (cadr err))))
                     (wrong-type-argument
                      (format "wrong-type-argument %s %s" (nth 1 err)
                              (funcall write (nth 2 err))))
                     (error (if (equal (cadr err) "Selecting deleted buffer")
                                "deleted-buffer"
                              (format "raised %s %s" (car err)
                                      (funcall write (cdr err))))))))
              ;; After a signal the bindings are gone here and not in the
              ;; model, where nobody has caught it yet: only the outcome counts.
              (if (not (string-prefix-p "ok " outcome)) outcome
                (format "%s | %d 0 %s" outcome
                        (seq-position buffers (current-buffer))
                        (mapconcat
                         (lambda (b)
                           (with-current-buffer (nth b buffers)
                             (mapconcat (lambda (n) (funcall write (symbol-value n)))
                                        '(s-a s-b s-c) "; ")))
                         '(0 1) "; "))))))
      (mapc (lambda (b) (when (buffer-live-p b) (kill-buffer b))) buffers))))

(ert-deftest cover-state-agrees-with-emacs ()
  "Variables, `let', local values and dead buffers do in the model what they do
in Emacs."
  (cover-tests--with cover-tests--stateful
    (dolist (name cover-tests--state-names)
      (should-not (cover-lean-pure-p name))
      (should-not (cover-lean-obstacle name)))
    (cover-tests--with-project
      (dolist (module (cover-lean-closure cover-tests--state-names))
        (should-not (string-match-p "E\\.\\(run\\|ask\\)" (plist-get (cdr module) :text)))
        (cover--write (expand-file-name (format "Cover/Generated/%s.lean" (car module))
                                        directory)
                      (plist-get (cdr module) :text)))
      (cover--write (expand-file-name "StateRun.lean" directory)
                    (cover-tests--state-runner cover-tests--state-names))
      (cover--write (expand-file-name "lakefile.toml" directory)
                    (concat (cover--read (expand-file-name "lakefile.toml" directory))
                            "\n[[lean_exe]]\nname = \"state-run\"\nroot = \"StateRun\"\n"))
      (with-temp-buffer
        (insert cover-tests--stateful)
        (goto-char (point-min))
        (let (form)
          (while (setq form (condition-case nil (read (current-buffer))
                              (end-of-file nil)))
            (eval form t))))
      (let ((file (expand-file-name "cases" directory)) (cases nil)
            (cover-dir directory))
        (dolist (name cover-tests--state-names)
          (dolist (b '(0 1 2))
            (dolist (x '(a 5 nil)) (dolist (y '(b "t" (1 2)))
              (push (list name b x y) cases)))))
        (with-temp-file file
          (dolist (case cases)
            (insert (format "%s b%d %s %s\n" (nth 0 case) (nth 1 case)
                            (cover-tests--write (nth 2 case))
                            (cover-tests--write (nth 3 case))))))
        (pcase-let* ((`(,status . ,output) (cover--lake "exe" "state-run" file))
                     (answers (seq-filter
                               (lambda (l) (string-match-p
                                            "^\\(ok\\|raised\\|thrown\\|void\\|deleted\\|outside\\|wrong\\|endless\\|unread\\)" l))
                               (split-string output "\n" t))))
          (unless (and (eq status 0) (= (length answers) (length cases)))
            (ert-fail output))
          (cl-loop
           for case in cases for answer in answers
           do (let ((real (apply #'cover-tests--state-real case)))
                (should (equal (list case real)
                               (list case (if (string-prefix-p "ok " answer) answer
                                            (car (split-string answer " | ")))))))))))))

(ert-deftest cover-try-tells-safe-callbacks-from-unsafe-ones ()
  "The automation takes a callback that checks its buffer, and none that uses
a buffer which may be dead by then."
  (cover-tests--with "
(defvar s-buffer nil)
(defun s-other () (kill-buffer (car (buffer-list))))
(defun s-safe (b) (when (buffer-live-p b) (with-current-buffer b (s-other))))
(defun s-unchecked (b) (with-current-buffer b (s-other)))
(defun s-too-late (b) (when (buffer-live-p b) (s-other) (set-buffer b)))
(defun s-variable () (when (buffer-live-p s-buffer) (set-buffer s-buffer)))
(defun s-variable-too-late () (when (buffer-live-p s-buffer) (s-other) (set-buffer s-buffer)))
(defun s-ignored (b) (ignore-errors (with-current-buffer b (s-other))))
(defun s-other-error (b) (condition-case nil (set-buffer b) (arith-error nil)))
(defun s-in-handler (b) (condition-case nil (s-other) (error (set-buffer b))))
(defun s-make (b) (dolist (f '(s-safe s-unchecked s-too-late)) (run-at-time 1 nil f b))
  (run-at-time 1 nil #'s-ignored b) (run-at-time 1 nil #'s-other-error b)
  (run-at-time 1 nil #'s-in-handler b)
  (run-at-time 1 nil #'s-variable) (run-at-time 1 nil #'s-variable-too-late))"
    (cover-tests--with-project
      (let* ((cover-dir directory)
             (output (with-output-to-string
                       (cover-command-try "s-safe" "s-unchecked" "s-too-late"
                                          "s-variable" "s-variable-too-late"
                                          "s-ignored" "s-other-error" "s-in-handler"))))
        (dolist (line '("holds   s-safe" "stuck   s-unchecked" "stuck   s-too-late"
                        "holds   s-variable" "stuck   s-variable-too-late"
                        "holds   s-ignored" "stuck   s-other-error" "stuck   s-in-handler"))
          (should (string-match-p (concat "^" (regexp-quote line) "$") output)))))))

;; ============================================================
;; False proofs
;; ============================================================
(defun cover-tests--only (name directory)
  "Leave only the proof of NAME in the project DIRECTORY, to build less."
  (let ((cover-dir directory) (claims (expand-file-name "covered.txt" directory)))
    (dolist (file (directory-files (expand-file-name "Cover/Proofs" directory) t
                                   "\\.lean\\'"))
      (unless (equal (file-name-base file) name) (delete-file file)))
    (cover--write claims
                  (concat (string-join
                           (seq-filter (lambda (line)
                                         (member name (split-string line " ")))
                                       (split-string (cover--read claims) "\n"))
                           "\n")
                          "\n"))
    (cover-ledger)
    (cover--sync)))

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
      (cover-tests--only name directory)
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
      (cover-tests--only "tuned-markdown-math--find" directory)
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
