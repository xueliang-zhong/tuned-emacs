;;; cover-worker.el --- read the IR of one Lisp file -*- lexical-binding: t; -*-

;; Commentary:
;; Runs in an Emacs of its own, once for each file, on a copy of lisp/ that has
;; no byte code.  It compiles the file up to LIMPLE, before any optimisation of
;; the native compiler, and writes what it finds as plain Lisp data.  It is the
;; only part that depends on the internals of comp.el.
;;
;; The file holds one plist:
;;   :file      name of the source
;;   :missing   packages that were not there to load
;;   :toplevel  the forms that are run when the file is loaded
;;   :functions plists with :name :line :arity :parameters :captures
;;              :interactive :predicted :blocks
;; An operand is (slot N), (const VALUE), (function NAME), (captured N) or
;; (opaque TYPE).

;;; Code:

(require 'comp)
(require 'help)

(defvar cover-worker--missing nil "The features that could not be loaded.")
(defvar cover-worker--names nil "Hash table from `comp-func' to its name.")
(defvar cover-worker--owners nil
  "Hash table from a byte-code object to its `comp-func'.")
(defvar cover-worker--result nil "The plists of the functions, in order.")
(defvar cover-worker--toplevel nil "The forms run at load time.")

(defun cover-worker--require (require feature &rest arguments)
  "Call REQUIRE on FEATURE and ARGUMENTS; note a package that is not there."
  (condition-case err
      (apply require feature arguments)
    (file-missing
     (cl-pushnew (cons (bare-symbol feature) (nth 3 err)) cover-worker--missing
                 :test #'equal)
     feature)))

(defun cover-worker--mark-captured (data)
  "Mark the captured variables in the byte code of the current context.
`byte-compile-get-closed-var' writes the constant N of a closure as
\(byte-constant . N) and a real constant as (byte-constant VALUE . I).
`comp--limplify' turns both into a number, so they have to be told apart here.
Return DATA."
  (maphash
   (lambda (_ function)
     (dolist (insn (comp-func-lap function))
       (when (and (eq (car-safe insn) 'byte-constant)
                  (integerp (cdr insn)))
         (setcdr insn (intern (format "cover-captured:%d" (cdr insn)))))))
   (comp-ctxt-funcs-h comp-ctxt))
  data)

(defun cover-worker--same-code-p (value code)
  "Return non-nil when VALUE is CODE, or what `make-closure' copies of it.
The copy has the captured variables V0, V1, ... before the constants.  The
constants count: two closures can differ in nothing else."
  (or (eq value code)
      (and (byte-code-function-p code)
           (equal (aref value 0) (aref code 0))
           (equal (aref value 1) (aref code 1))
           (let* ((mine (append (aref value 2) nil))
                  (theirs (append (aref code 2) nil))
                  (extra (- (length mine) (length theirs))))
             (and (>= extra 0)
                  (equal (seq-take mine extra)
                         (mapcar (lambda (i) (intern (format "V%d" i)))
                                 (number-sequence 0 (1- extra))))
                  (equal (nthcdr extra mine) theirs))))))

(defun cover-worker--function-of (value)
  "Return the `comp-func' whose byte code is VALUE, or nil if it is no code.
Of functions that are the same in all, each value gets one of its own."
  (when (byte-code-function-p value)
    (or (gethash value cover-worker--owners)
        (let (candidates)
          (maphash (lambda (_ function)
                     (when (and (comp-func-byte-func function)
                                (cover-worker--same-code-p
                                 value (comp-func-byte-func function)))
                       (push function candidates)))
                   (comp-ctxt-funcs-h comp-ctxt))
          (setq candidates (nreverse candidates))
          (unless candidates
            (error "A function is not among those of the file: %S" value))
          (puthash value
                   (or (seq-find (lambda (f) (eq (comp-func-byte-func f) value))
                                 candidates)
                       (seq-find (lambda (f)
                                   (not (gethash f cover-worker--names)))
                                 candidates)
                       (car candidates))
                   cover-worker--owners)))))

(defun cover-worker--functions-in (value)
  "Return the functions of this file inside the constant VALUE, in order."
  (cond ((cover-worker--function-of value)
         (list (cover-worker--function-of value)))
        ((consp value)
         (append (cover-worker--functions-in (car value))
                 (cover-worker--functions-in (cdr value))))
        ((vectorp value) (mapcan #'cover-worker--functions-in
                                 (append value nil)))))

(defun cover-worker--plain (value)
  "Return VALUE as data that can be printed and read again."
  (cond ((cover-worker--function-of value)
         (list 'cover-function (gethash (cover-worker--function-of value)
                                        cover-worker--names)))
        ((symbolp value) (bare-symbol value))
        ((numberp value) value)
        ((stringp value) (substring-no-properties value))
        ((consp value) (cons (cover-worker--plain (car value))
                             (cover-worker--plain (cdr value))))
        ((vectorp value) (vconcat (mapcar #'cover-worker--plain value)))
        (t (list 'cover-opaque (type-of value)))))

(defun cover-worker--operand (operand)
  "Return the OPERAND of an instruction as plain data."
  (cond ((comp-mvar-p operand)
         (cond ((not (comp-cstr-imm-vld-p operand))
                (list 'slot (comp-mvar-slot operand)))
               ((cover-worker--function-of (comp-cstr-imm operand))
                (list 'function (cadr (cover-worker--plain
                                       (comp-cstr-imm operand)))))
               ((and (symbolp (comp-cstr-imm operand))
                     (string-match "\\`cover-captured:\\([0-9]+\\)\\'"
                                   (symbol-name (comp-cstr-imm operand))))
                (list 'captured (string-to-number
                                 (match-string 1 (symbol-name
                                                  (comp-cstr-imm operand))))))
               ((let ((value (comp-cstr-imm operand)))
                  (or (symbolp value) (numberp value) (stringp value)
                      (consp value) (vectorp value)))
                (list 'const (cover-worker--plain (comp-cstr-imm operand))))
               (t (list 'opaque (type-of (comp-cstr-imm operand))))))
        ((consp operand)
         (cons (car operand) (mapcar #'cover-worker--operand (cdr operand))))
        (t operand)))

(defun cover-worker--instruction (insn)
  "Return the instruction INSN as plain data."
  (cons (car insn)
        (if (memq (car insn) '(setimm))
            ;; The value itself, not a variable that holds it.
            (list (cover-worker--operand (nth 1 insn))
                  (cover-worker--operand
                   (make--comp-mvar :constant (nth 2 insn))))
          (mapcar #'cover-worker--operand (cdr insn)))))

(defun cover-worker--constants (function)
  "Return the constants in the instructions of FUNCTION, in order."
  (let (constants)
    (cl-labels ((visit (x)
                  (cond ((comp-mvar-p x)
                         (when (comp-cstr-imm-vld-p x)
                           (push (comp-cstr-imm x) constants)))
                        ((proper-list-p x) (mapc #'visit x)))))
      (maphash (lambda (_ block)
                 (dolist (insn (comp-block-insns block))
                   (if (eq (car insn) 'setimm)
                       (push (nth 2 insn) constants)
                     (visit (cdr insn)))))
               (comp-func-blocks function)))
    (nreverse constants)))

(defun cover-worker--name-functions ()
  "Give every function of the file a name, and return them in order.
One without a name is PARENT/N, or toplevel/N outside of any function."
  (let ((order nil) (used (make-hash-table :test #'equal)))
    (cl-labels
        ((add (function name)
           (let ((count (cl-incf (gethash name used 0))))
             (puthash function
                      (if (= count 1) name (intern (format "%s~%d" name count)))
                      cover-worker--names)
             (push function order)
             (children function)))
         (children (function)
           (let ((n 0) (name (gethash function cover-worker--names)))
             (dolist (value (cover-worker--constants function))
               (dolist (child (cover-worker--functions-in value))
                 (unless (gethash child cover-worker--names)
                   (add child (intern (format "%s/%d" name
                                              (cl-incf n))))))))))
      (dolist (form (comp-ctxt-top-level-forms comp-ctxt))
        (when (byte-to-native-func-def-p form)
          (add (gethash (byte-to-native-func-def-c-name form)
                        (comp-ctxt-funcs-h comp-ctxt))
               (byte-to-native-func-def-name form))))
      (let ((n 0))
        (maphash (lambda (_ function)
                   (unless (or (gethash function cover-worker--names)
                               (eq (comp-func-name function) 'top-level-run))
                     (add function
                          (intern (format "toplevel:%s/%d"
                                          (getenv "COVER_FILE")
                                          (cl-incf n))))))
                 (comp-ctxt-funcs-h comp-ctxt))))
    (nreverse order)))

(defun cover-worker--arity (function)
  "Return (LEAST MOST REST) for FUNCTION, MOST without the rest argument."
  (let ((args (and (comp-func-l-p function) (comp-func-l-args function))))
    (cond ((comp-args-p args) (list (comp-args-min args) (comp-args-max args) nil))
          ((comp-nargs-p args) (list (comp-nargs-min args)
                                     (comp-nargs-nonrest args)
                                     (and (comp-nargs-rest args) t)))
          (t 'dynamic))))

(defun cover-worker--parameters (function)
  "Return the names of the parameters of FUNCTION.
The byte compiler keeps them in the documentation, in capitals."
  (let* ((usage (car (help-split-fundoc (comp-func-doc function) nil)))
         (names (and usage
                     (condition-case nil
                         (mapcar (lambda (x) (intern (downcase (format "%s" x))))
                                 (cdr (car (read-from-string usage))))
                       (error nil))))
         (names (seq-remove (lambda (x) (memq x '(&optional &rest))) names))
         (arity (cover-worker--arity function))
         (count (if (consp arity) (+ (nth 1 arity) (if (nth 2 arity) 1 0)) 0)))
    (if (and (= (length names) count)
             (= (length (seq-uniq names)) count))
        names
      (mapcar (lambda (i) (intern (format "argument%d" i)))
              (number-sequence 1 count)))))

(defun cover-worker--line (name)
  "Return the line where NAME is defined in the source, or nil."
  (save-excursion
    (goto-char (point-min))
    (and (re-search-forward
          (concat "^(\\(?:cl-\\)?\\(?:def\\|define\\)[a-z-]*[ \t\n]+"
                  (regexp-quote (symbol-name name)) "\\_>")
          nil t)
         (line-number-at-pos (match-beginning 0)))))

(defun cover-worker--describe (function)
  "Return the plist of FUNCTION, whose IR is not optimised yet."
  (let (blocks captures)
    (maphash
     (lambda (name block)
       (push (cons name
                   (delq nil
                         (mapcar (lambda (insn)
                                   (unless (eq (car insn) 'comment)
                                     (cover-worker--instruction insn)))
                                 (comp-block-insns block))))
             blocks))
     (comp-func-blocks function))
    (setq blocks (nreverse blocks))
    (cl-labels ((visit (x)
                  (when (consp x)
                    (if (eq (car x) 'captured)
                        (cl-pushnew (cadr x) captures)
                      (unless (eq (car x) 'const)
                        (while (consp x) (visit (pop x))))))))
      (visit blocks))
    (let ((name (gethash function cover-worker--names)))
      (list :name name
            :line (cover-worker--line name)
            :arity (cover-worker--arity function)
            :parameters (cover-worker--parameters function)
            :captures (sort captures #'<)
            :interactive (let ((spec (comp-func-int-spec function)))
                           (cond ((null spec) nil)
                                 ((null (cadr spec)) t)
                                 ((stringp (cadr spec)) t)
                                 (t 'code)))
            :blocks blocks))))

(defun cover-worker--snapshot (data)
  "Record every function of the current context.  Return DATA."
  (setq cover-worker--names (make-hash-table :test #'eq)
        cover-worker--owners (make-hash-table :test #'eq))
  (let ((functions (cover-worker--name-functions)))
    (setq cover-worker--result
          (mapcar (lambda (f) (cons f (cover-worker--describe f))) functions)
          cover-worker--toplevel
          (delq nil
                (mapcar (lambda (form)
                          (when (byte-to-native-top-level-p form)
                            (cover-worker--plain
                             (byte-to-native-top-level-form form))))
                        (comp-ctxt-top-level-forms comp-ctxt)))))
  data)

(defun cover-worker--types (data)
  "Add to each function the type the compiler infers for it.  Return DATA.
What it infers for a closure means nothing: see
`cover-worker--mark-captured'."
  (dolist (entry cover-worker--result)
    (let ((type (and (null (plist-get (cdr entry) :captures))
                     (comp-func-type (car entry))
                     (comp-cstr-to-type-spec (comp-func-type (car entry))))))
      (when (eq (car-safe type) 'member) (setq type (cadr type)))
      (setcdr entry (plist-put (cdr entry) :predicted
                               (and (eq (car-safe type) 'function)
                                    (not (memq (nth 2 type) '(t nil)))
                                    (nth 2 type))))))
  data)

(defun cover-worker (file output)
  "Write the IR of the Lisp FILE to OUTPUT."
  (setenv "COVER_FILE" (file-name-base file))
  (advice-add 'require :around #'cover-worker--require)
  (with-temp-buffer
    (insert-file-contents file)
    (emacs-lisp-mode)
    (let ((comp-passes
           (append '(comp--spill-lap cover-worker--mark-captured
                     comp--limplify cover-worker--snapshot)
                   (remq 'comp--final (cdr (memq 'comp--limplify comp-passes)))
                   '(cover-worker--types)))
          (native-comp-speed 2)
          (byte-compile-verbose nil)
          (byte-compile-warnings nil))
      (comp--native-compile file nil (concat output ".eln"))))
  (let ((coding-system-for-write 'utf-8-unix)
        (print-escape-newlines t) (print-length nil) (print-level nil)
        (print-symbols-bare t))
    (with-temp-file output
      (prin1 (list :file (file-name-nondirectory file)
                   :missing (sort (mapcar #'car cover-worker--missing)
                                  #'string<)
                   :toplevel cover-worker--toplevel
                   :functions (mapcar #'cdr cover-worker--result))
             (current-buffer)))))

(provide 'cover-worker)
;;; cover-worker.el ends here
