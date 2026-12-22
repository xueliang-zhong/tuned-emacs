;;; cover-lean.el --- write a function of the IR as Lean -*- lexical-binding: t; -*-

;; Commentary:
;; Each function gets a module Cover/Generated/NAME.lean: one definition for
;; each block, one for the function, and the statement `NAME.Covered' that a
;; proof has to show.  The module of a function imports those it calls.
;;
;; Only functions without state can be written so far.  For the others
;; `cover-lean-obstacle' says what is in the way.

;;; Code:

(require 'cover-ledger)

(defconst cover-lean--primitives
  '((consp "consp" 1) (listp "listp" 1) (integerp "integerp" 1)
    (numberp "numberp" 1) (stringp "stringp" 1) (symbolp "symbolp" 1)
    (null "null" 1) (not "not" 1) (atom "atom" 1) (equal "equal" 2)
    (cons "cons" 2) (car "car" 1) (cdr "cdr" 1) (car-safe "carSafe" 1)
    (cdr-safe "cdrSafe" 1) (cadr "cadr" 1) (cddr "cddr" 1)
    (nth "nth" 2) (nthcdr "nthcdr" 2) (length "length" 1)
    (reverse "reverse" 1) (member "member" 2) (assoc "assoc" 2)
    (mod "mod" 2) (% "rem" 2) (1+ "succ" 1) (1- "pred" 1)
    (aref "aref" 2) (substring "substring" (1 . 3))
    (string-prefix-p "stringPrefix" 2) (string-suffix-p "stringSuffix" 2)
    (string= "stringEq" 2) (string-equal "stringEq" 2)
    (string-empty-p "stringEmpty" 1) (make-string "makeString" 2)
    (negate "subN" list) (list "list" list) (concat "concat" list)
    (append "append" 2 "appendN" 0)
    (+ "add" 2 "addN" 0) (- "sub" 2 "subN" 0) (* "mul" 2 "mulN" 0)
    (/ "div" 2 "divN" 1)
    (< "lt" 2 "ltN" 1) (<= "le" 2 "leN" 1) (> "gt" 2 "gtN" 1)
    (>= "ge" 2 "geN" 1) (= "numEq" 2 "numEqN" 1)
    (min "min" 2 "minN" 1) (max "max" 2 "maxN" 1))
  "The functions of `Cover.Prim', as one of
\(LISP LEAN COUNT)            COUNT arguments, or (LEAST . MOST), nil if left out
\(LISP LEAN list)             a list of the arguments
\(LISP LEAN 2 LEAN-N LEAST)   LEAN for two, LEAN-N on a list for other counts.")

(defun cover-lean--stop (format &rest arguments)
  "Stop writing the function; FORMAT with ARGUMENTS says why."
  (throw 'cover-lean-obstacle (apply #'format format arguments)))

;; ============================================================
;; Text
;; ============================================================
(defun cover-lean-name (symbol &optional suffix)
  "Return SYMBOL as a name of Lean, with the plain name SUFFIX after a dot."
  (let ((name (symbol-name symbol)))
    (when (string-match-p "[«»[:cntrl:]]" name)
      (cover-lean--stop "Lean has no name for `%s'" name))
    (concat "«" name "»" (and suffix (concat "." suffix)))))

(defun cover-lean--string (string)
  "Return STRING as a literal of Lean."
  (concat
   "\""
   (mapconcat
    (lambda (c)
      (cond ((memq c '(?\" ?\\)) (string ?\\ c))
            ((eq c ?\n) "\\n")
            ((or (> c #x10ffff) (<= #xd800 c #xdfff)
                 (and (> c 127) (not (multibyte-string-p string))))
             (cover-lean--stop "a string has a character outside Unicode"))
            ((or (< c 32) (= c 127)) (format "\\x%02x" c))
            (t (string c))))
    string "")
   "\""))

(defun cover-lean--literal (value)
  "Return the constant VALUE as an atomic term of Lean."
  (cond ((null value) "Val.nil")
        ((eq value t) "Val.t")
        ((integerp value) (format (if (< value 0) "(Val.int (%d))" "(Val.int %d)")
                                  value))
        ((stringp value) (format "(Val.str %s)" (cover-lean--string value)))
        ((and (symbolp value) (eq (intern-soft (symbol-name value)) value))
         (format "(Val.sym %s)" (cover-lean--string (symbol-name value))))
        ((memq (car-safe value) '(cover-function cover-opaque))
         (cover-lean--stop "a function or an object is used as a value"))
        ((consp value) (format "(Val.cons %s %s)"
                               (cover-lean--literal (car value))
                               (cover-lean--literal (cdr value))))
        (t (cover-lean--stop "the constant %s has a type that is not modelled"
                             (cover-text value)))))

;; ============================================================
;; One function
;; ============================================================
(defvar cover-lean--calls nil "Functions of lisp/ called by the current one.")

(defun cover-lean--arguments (function)
  "Return the names of all parameters of FUNCTION, or stop."
  (pcase (plist-get function :arity)
    (`(,_ ,_ nil) (plist-get function :parameters))
    ('dynamic (cover-lean--stop "it uses dynamic binding"))
    (_ (cover-lean--stop "it takes a &rest argument"))))

(defun cover-lean--application (name operands atoms)
  "Return the Lean term of a call to NAME.
OPERANDS are as in the IR and ATOMS are their terms."
  (let ((count (length atoms)))
    (pcase (assq name cover-lean--primitives)
      (`(,_ ,lean list) (format "Prim.%s [%s]" lean (string-join atoms ", ")))
      ((and `(,_ ,lean 2 ,_ ,_) (guard (= count 2)))
       (format "Prim.%s %s" lean (string-join atoms " ")))
      (`(,_ ,_ 2 ,lean ,least)
       (when (< count least)
         (cover-lean--stop "`%s' gets too few arguments" name))
       (format "Prim.%s [%s]" lean (string-join atoms ", ")))
      (`(,_ ,lean (,least . ,most))
       (unless (<= least count most)
         (cover-lean--stop "`%s' gets %d arguments" name count))
       (format "Prim.%s %s" lean
               (string-join (append atoms (make-list (- most count) "Val.nil"))
                            " ")))
      (`(,_ ,lean ,(pred (eql count)))
       (format "Prim.%s %s" lean (string-join atoms " ")))
      (`(,_ . ,_) (cover-lean--stop "`%s' gets %d arguments" name count))
      (_
       (cond
        ((memq name '(eq memq))
         ;; Identity is equality when one side is a symbol or a small integer.
         (unless (seq-some
                  (lambda (operand)
                    (pcase operand
                      (`(const ,(and v (or (pred symbolp) (pred fixnump))))
                       (ignore v) (or (eq name 'eq) (eq operand (car operands))))
                      (`(const ,(and v (pred consp) (pred proper-list-p)))
                       (and (eq name 'memq)
                            (seq-every-p (lambda (x) (or (symbolp x) (fixnump x)))
                                         v)))))
                  operands)
           (cover-lean--stop "`%s' compares values whose identity is not known"
                             name))
         (format "Prim.%s %s" (if (eq name 'eq) "equal" "member")
                 (string-join atoms " ")))
        ((gethash name cover-index)
         (let* ((callee (gethash name cover-index))
                (all (length (cover-lean--arguments callee))))
           (unless (<= (car (plist-get callee :arity)) count all)
             (cover-lean--stop "`%s' gets %d arguments" name count))
           (cl-pushnew name cover-lean--calls)
           (concat (cover-lean-name name)
                   (mapconcat (lambda (a) (concat " " a))
                              (append atoms (make-list (- all count) "Val.nil"))
                              ""))))
        ((assq name cover-opcodes)
         (cover-lean--stop "`%s' reads or changes state, or is not modelled" name))
        (t (cover-lean--stop "`%s' is not modelled" name)))))))

(defun cover-lean--skip (block)
  "Return the block that BLOCK, as (NAME . INSNS), only jumps to, or nil.
The end of a round of a loop is one: without state C-g does no harm there."
  (pcase (remove '(call comp-maybe-gc-or-quit) (cdr block))
    (`((jump ,to)) to)))

(defun cover-lean--shorten (function)
  "Return FUNCTION with jumps to a block that only jumps going on to its end.
Such blocks are dropped."
  (let* ((blocks (plist-get function :blocks))
         (end (lambda (name)
                (let ((seen nil) next)
                  (while (and (not (memq name seen))
                              (setq next (cover-lean--skip (assq name blocks))))
                    (push name seen)
                    (setq name next))
                  name)))
         (first (car blocks))
         (all (mapcar
               (lambda (block)
                 (cons (car block)
                       (mapcar (lambda (insn)
                                 (pcase insn
                                   (`(jump ,to) (list 'jump (funcall end to)))
                                   (`(cond-jump ,a ,b ,then ,else)
                                    (list 'cond-jump a b (funcall end then)
                                          (funcall end else)))
                                   (_ insn)))
                               (cdr block))))
               blocks))
         (reached (list (car first)))
         (queue (list (car first))))
    (while queue
      (dolist (next (cover-successors (assq (pop queue) all)))
        (unless (memq next reached) (push next reached) (push next queue))))
    (plist-put (copy-sequence function) :blocks
               (seq-filter (lambda (b) (memq (car b) reached)) all))))

(defun cover-lean--block (function block live)
  "Return the lines of the body of BLOCK of FUNCTION, a do block.
LIVE is what `cover-live' returns."
  (let* ((slot-name (cover-slot-names function))
         (parameters (plist-get function :parameters))
         (name (lambda (slot) (cover-lean-name (funcall slot-name slot))))
         (env (mapcar (lambda (slot) (cons slot (list (funcall name slot)
                                                      (list 'slot slot))))
                      (cdr (assq (car block) live))))
         (count 0) lines)
    ;; A value is (TERM OPERAND): what to write, and the constant if it is one.
    ;; A constant may only name the function to call, so one that cannot be
    ;; written has (REASON) as its TERM and stops us when it is used.
    (cl-labels
        ((value (operand)
           (pcase operand
             (`(slot ,n) (or (cdr (assq n env))
                             (error "Slot %s of %s is read before it is set" n
                                    (car block))))
             (`(const ,v)
              (let ((term (catch 'cover-lean-obstacle
                            (list (cover-lean--literal v)))))
                (list (if (consp term) (car term) (list term)) operand)))
             (_ (list (list "a function or an object is used as a value")
                      operand))))
         (text (value)
           (if (consp (car value)) (cover-lean--stop "%s" (caar value))
             (car value)))
         (call (source)
           (let* ((function (nth 1 source)) (operands (nthcdr 2 source)))
             (when (eq function 'funcall)
               ;; The first argument is the function, never a value.
               (pcase (pcase (car operands)
                        (`(slot ,n) (cadr (cdr (assq n env))))
                        (operand operand))
                 (`(const ,(and f (pred symbolp) (pred identity)))
                  (setq function f operands (cdr operands)))
                 (_ (cover-lean--stop "it calls a function it was given"))))
             (let ((values (mapcar #'value operands))
                   (result (format "t_%d" (cl-incf count))))
               (push (format "let %s ← %s" result
                             (cover-lean--application
                              function (mapcar #'cadr values)
                              (mapcar #'text values)))
                     lines)
               (list result nil))))
         (go (to)
           (concat (cover-lean-name (plist-get function :name)
                                    (symbol-name to))
                   (mapconcat (lambda (slot)
                                (concat " " (text (value (list 'slot slot)))))
                              (cdr (assq to live)) ""))))
      (dolist (insn (cdr block))
        (pcase insn
          (`(set-par-to-local (slot ,n) ,i)
           (setf (alist-get n env)
                 (list (cover-lean-name (nth i parameters)) nil)))
          ('(call comp-maybe-gc-or-quit))
          (`(,(or 'set 'setimm) (slot ,n) (,(or 'call 'callref) . ,rest))
           (setf (alist-get n env) (call (cons 'call rest))))
          (`(,(or 'set 'setimm) (slot ,n) ,source)
           (setf (alist-get n env) (value source)))
          (`(,(or 'call 'callref) . ,_) (call insn))
          (`(jump ,to) (push (go to) lines))
          (`(cond-jump ,a ,b ,then ,else)
           (let ((a (value a)) (b (value b)))
             (unless (seq-some
                      (lambda (v) (pcase (cadr v)
                                    (`(const ,(or (pred symbolp) (pred fixnump)))
                                     t)))
                      (list a b))
               (cover-lean--stop "a jump compares values by identity"))
             (push (format "if %s = %s then %s\nelse %s" (text a) (text b)
                           (go then) (go else))
                   lines)))
          (`(return ,v) (push (concat "pure " (text (value v))) lines))
          (`(,(or 'push-handler 'pop-handler 'fetch-handler) . ,_)
           (cover-lean--stop "it handles errors"))
          (_ (cover-lean--stop "it takes a variable number of arguments")))))
    (nreverse lines)))

(defun cover-lean--definition (function part live recursive)
  "Return the text of PART of FUNCTION, a block or nil for the function itself.
RECURSIVE says that it can reach itself."
  (let* ((name (plist-get function :name))
         (block (or part (car (plist-get function :blocks))))
         (slot-name (cover-slot-names function))
         (arguments (if part (mapcar slot-name (cdr (assq (car part) live)))
                      (cover-lean--arguments function))))
    (concat
     (unless recursive "@[elisp] ")
     "def " (cover-lean-name name (and part (symbol-name (car part))))
     (when arguments
       (format "\n    (%s : Val)" (mapconcat #'cover-lean-name arguments " ")))
     " : Res Val := do\n"
     (mapconcat (lambda (line)
                  (concat "  " (string-replace "\n" "\n  " line) "\n"))
                (cover-lean--block function block live) "")
     (when recursive "partial_fixpoint\n"))))

(defun cover-lean--statement (function)
  "Return the statement that a proof about FUNCTION has to show."
  (let* ((name (cover-lean-name (plist-get function :name)))
         (arguments (mapcar #'cover-lean-name (cover-lean--arguments function)))
         (list (string-join arguments " "))
         (type (string-join (make-list (length arguments) "Val → ") "")))
    (concat
     "/-- What covers the function: for all arguments that satisfy `pre`, it\n"
     "ends, signals nothing and returns a value that satisfies `post`. -/\n"
     "def " name ".Covered (pre : " type "Prop)\n"
     "    (post : " type "Val → Prop) : Prop :=\n  "
     (if arguments
         (format "∀ %s : Val, pre %s →\n    Runs (%s %s) (post %s)"
                 list list name list list)
       (format "pre → Runs %s post" name))
     "\n")))

(defvar cover-lean--modules nil
  "A pair of the `cover-index' it is for and a hash table of modules.")

(defun cover-lean-module (name)
  "Return (TEXT . CALLEES) for the module of the function NAME.
When the function cannot be written yet, return the reason, a string."
  (unless (eq (car cover-lean--modules) cover-index)
    (setq cover-lean--modules (cons cover-index (make-hash-table :test #'eq))))
  (or (gethash name (cdr cover-lean--modules))
      (puthash name (cover-lean--write-module name) (cdr cover-lean--modules))))

(defun cover-lean--write-module (name)
  "Return the module of NAME, as `cover-lean-module' does."
  (catch 'cover-lean-obstacle
    (let* ((function (cover-lean--shorten (cover-function name)))
           (cover-lean--calls nil)
           (live (cover-live function))
           (blocks (plist-get function :blocks))
           ;; The first block is the body of the function itself.
           (nodes (cons name (mapcar #'car (cdr blocks))))
           (block-of (lambda (node) (if (eq node name) (car blocks)
                                      (assq node blocks))))
           (texts nil))
      (when (string-match-p "[/\\:*?\"<>|]" (symbol-name name))
        (cover-lean--stop "it has no name of its own"))
      (when (plist-get function :captures) (cover-lean--stop "it is a closure"))
      ;; Which nodes a node can reach is known once its text is written.
      (let ((edges (mapcar
                    (lambda (node)
                      (let ((cover-lean--calls nil))
                        (cover-lean--block function (funcall block-of node) live)
                        (cons node
                              (append (cover-successors (funcall block-of node))
                                      (and (memq name cover-lean--calls)
                                           (list name))))))
                    nodes)))
        (dolist (component (cover-components
                            nodes (lambda (n) (cdr (assq n edges)))))
          (let ((recursive (or (cdr component)
                               (memq (car component)
                                     (cdr (assq (car component) edges))))))
            (when (cdr component) (push "mutual\n" texts))
            (dolist (node component)
              (push (cover-lean--definition
                     function (unless (eq node name) (assq node blocks))
                     live recursive)
                    texts))
            (when (cdr component) (push "end\n" texts)))))
      (let ((callees (sort (remq name cover-lean--calls) #'string<)))
        (cons
         (concat
          "-- Generated by lean-cover from the IR of `" (symbol-name name)
          "'; do not edit.\n"
          "-- Source: lisp/" (plist-get function :file) "\n"
          "import Cover.Semantics.Lemmas\n"
          (mapconcat (lambda (callee)
                       (format "import Cover.Generated.%s\n"
                               (cover-lean-name callee)))
                     callees "")
          "\nset_option linter.unusedVariables false\n\n"
          "namespace Cover.Lisp\n\n"
          (string-join (nreverse texts) "\n")
          "\n" (cover-lean--statement function)
          "\nend Cover.Lisp\n")
         callees)))))

(defun cover-lean-closure (names)
  "Return an alist (NAME . TEXT) for NAMES and all they call, sorted.
Return (NAME . REASON) of the first one that cannot be written instead, as a
list with the symbol `obstacle' before it."
  (let ((queue names) done obstacle)
    (while (and queue (not obstacle))
      (let ((name (pop queue)))
        (unless (assq name done)
          (let ((module (cover-lean-module name)))
            (if (stringp module) (setq obstacle (list 'obstacle name module))
              (push (cons name (car module)) done)
              (setq queue (append (cdr module) queue)))))))
    ;; Modules cannot import each other in a circle.
    (or obstacle
        (let* ((calls (lambda (name) (cdr (cover-lean-module name))))
               (circle (seq-find #'cdr (cover-components (mapcar #'car done)
                                                         calls))))
          (if circle
              (list 'obstacle (car circle) "it and another function call each other")
            (sort done (lambda (a b) (string< (car a) (car b)))))))))

(defun cover-lean-obstacle (name)
  "Return why NAME cannot be written as Lean yet, or nil."
  (pcase (cover-lean-closure (list name))
    (`(obstacle ,(pred (eq name)) ,reason) reason)
    (`(obstacle ,other ,reason) (format "it calls `%s': %s" other reason))))

(provide 'cover-lean)
;;; cover-lean.el ends here
