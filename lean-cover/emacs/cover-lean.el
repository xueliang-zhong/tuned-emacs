;;; cover-lean.el --- write a function of the IR as Lean -*- lexical-binding: t; -*-

;; Commentary:
;; Each function gets a module Cover/Generated/NAME.lean: one definition for
;; each block, one for the function, and the statement `NAME.Covered' that a
;; proof has to show.  The module of a function imports those it calls.
;;
;; A function without state has the type `Res Val'.  The others have `Act Val'
;; and take `E', which says what the calls do that nobody knows.  When neither
;; works, `cover-lean-obstacle' says what is in the way.
;;
;; A function with state calls the others in lisp/ as unknown ones, unless its
;; proof module asks for their definitions with a line like
;;   -- model: tuned-foo tuned-bar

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
    (eq "eq" 2) (aref "aref" 2) (substring "substring" (1 . 3))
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

(defconst cover-lean--state
  '((set-buffer "setBuffer E" 1) (current-buffer "currentBuffer" 0)
    (buffer-live-p "bufferLive" 1)
    (record_unwind_current_buffer "saveBuffer" 0)
    (record_unwind_protect_excursion "saveExcursion" 0)
    (helper_save_restriction "saveRestriction" 0)
    (helper_unwind_protect "protect" 1))
  "The functions of `Cover.State' that take values, as (LISP LEAN COUNT).")

(defconst cover-lean--strong-rules
  '(outside yields keeps owned writable computed)
  "The rules of a function that can change variables or buffers, or run code.
A call to one without them is a question, `Emacs.ask': it leaves the variables
and the buffers alone.")

(defvar cover-lean--with-state nil
  "Non-nil while a function with state is written.")
(defvar cover-lean--variables nil
  "The variables that the current function reads.")
(defvar cover-lean--regions nil
  "What `cover-lean--find-regions' found for the current function.")
(defvar cover-lean--region nil
  "The handler that protects the block that is written, or nil.")

(defun cover-lean-file-name (name)
  "Return the name of the module of the function NAME, without a directory."
  (string-replace ":" "=" (string-replace "/" "+" (symbol-name name))))

(defun cover-lean-function-name (file)
  "Return the function whose module is FILE, as `cover-lean-file-name' has it."
  (intern (string-replace "=" ":" (string-replace "+" "/" file))))

(defun cover-lean-import (directory name)
  "Return the line that imports the module of NAME in DIRECTORY."
  (format "import Cover.%s.«%s»\n" directory (cover-lean-file-name name)))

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
        ((eq (car-safe value) 'cover-function)
         (format "(Val.closure %s Val.nil)"
                 (cover-lean--string (symbol-name (cadr value)))))
        ((eq (car-safe value) 'cover-opaque)
         (cover-lean--stop "an object is used as a value"))
        ((and (floatp value) (< (length (prin1-to-string value)) 12))
         ;; Any number will do, if equal floats and no others have the same.
         (format "(Val.object Kind.float 0x%s)"
                 (mapconcat (lambda (c) (format "%02x" c))
                            (prin1-to-string value) "")))
        ((consp value) (format "(Val.cons %s %s)"
                               (cover-lean--literal (car value))
                               (cover-lean--literal (cdr value))))
        (t (cover-lean--stop "the constant %s has a type that is not modelled"
                             (cover-text value)))))

;; ============================================================
;; One function
;; ============================================================
(defvar cover-lean--calls nil "Functions of lisp/ called by the current one.")

(defun cover-lean--captured (n)
  "Return the name of the captured variable N."
  (intern (format "captured%d" n)))

(defun cover-lean--arguments (function)
  "Return the names of all parameters of FUNCTION, or stop.
Those of a closure begin with what it captured."
  (pcase (plist-get function :arity)
    (`(,_ ,_ nil)
     (append (when-let* ((captures (plist-get function :captures)))
               (mapcar #'cover-lean--captured
                       (number-sequence 0 (apply #'max captures))))
             (plist-get function :parameters)))
    ('dynamic (cover-lean--stop "it uses dynamic binding"))
    (_ (cover-lean--stop "it takes a &rest argument"))))

(defun cover-lean--modelled-p (name)
  "Return non-nil when the current function uses the definition of NAME."
  (and (gethash name cover-index)
       (or (not cover-lean--with-state)
           (and (eq name cover-lean--with-state)
                (or (not cover-lean--region)
                    (cover-lean--stop "it calls itself while it handles errors")))
           (cover-lean-pure-p name)
           (memq name (cover-lean--wanted cover-lean--with-state)))))

(defun cover-lean--wanted (name)
  "Return the functions that the proof module of NAME wants the definition of."
  (let ((file (expand-file-name (format "Cover/Proofs/%s.lean"
                                        (cover-lean-file-name name))
                                cover-dir))
        names)
    (when (file-exists-p file)
      (with-temp-buffer
        (insert-file-contents file)
        (while (re-search-forward "^-- model: \\(.*\\)$" nil t)
          (setq names (append names (mapcar #'intern
                                            (split-string (match-string 1))))))))
    names))

(defun cover-lean--variable (operand)
  "Return the name of the variable that OPERAND, a constant, stands for."
  (pcase operand
    (`(const ,(and name (pred symbolp) (pred identity)))
     (if (keywordp name) (cover-lean--stop "it looks at a keyword as a variable")
       name))
    (_ (cover-lean--stop "it computes the name of a variable"))))

(defun cover-lean--changed-variable (operand value)
  "Return the name of the variable OPERAND, which gets VALUE, or stop."
  (let ((name (cover-lean--variable operand)))
    ;; C code looks at its own variables, refuses some values and changes
    ;; others: whatever is not nil becomes t in some.
    (unless (or (not (boundp name)) (gethash name cover-variables)
                (member value '((const t) (const nil))))
      (cover-lean--stop "it sets `%s', which belongs to Emacs" name))
    name))

(defun cover-lean--state-term (name operands atoms)
  "Return the term of a call to NAME that needs state, or nil.
OPERANDS and ATOMS are as in `cover-lean--application'."
  (let ((list (concat "[" (string-join atoms ", ") "]"))
        (count (length atoms)) known)
    (cond
     ((eq name 'symbol-value)
      (let ((variable (cover-lean--variable (car operands))))
        (cl-pushnew variable cover-lean--variables)
        (format "State.get %s" (cover-lean--string (symbol-name variable)))))
     ((and (eq name 'boundp) (eq (car-safe (car operands)) 'const))
      (format "State.boundp %s"
              (cover-lean--string
               (symbol-name (cover-lean--variable (car operands))))))
     ((memq name '(set_internal specbind))
      ;; A `let' puts the old value back, so there has to be one.
      (when (eq name 'specbind)
        (cl-pushnew (cover-lean--variable (car operands)) cover-lean--variables))
      (format "State.%s %s %s" (if (eq name 'specbind) "bind" "set")
              (cover-lean--string
               (symbol-name (cover-lean--changed-variable
                             (car operands) (cadr operands))))
              (cadr atoms)))
     ((eq name 'helper_unbind_n)
      (format "State.unbind E %d" (cadr (car operands))))
     ((and (setq known (assq name cover-lean--state)) (= count (nth 2 known)))
      (string-join (cons (concat "State." (nth 1 known)) atoms) " "))
     ((and (eq name 'signal) (= count 2))
      (format "State.signal %s" (string-join atoms " ")))
     ((and (eq name 'throw) (= count 2))
      (format "State.throwTo %s" (string-join atoms " ")))
     ((memq name '(error user-error))
      (format "State.raise E %s %s" (cover-lean--string (symbol-name name)) list))
     ((and (eq name 'aref) (= count 2))
      (format "State.aref E %s" (string-join atoms " ")))
     ((and (eq name 'aset) (= count 3))
      (format "State.aset E %s" (string-join atoms " ")))
     ((assq name cover-lean--primitives) nil)
     ((and (eq name 'memq) (cover-lean--literal-list-p operands)) nil)
     ((cover-lean--modelled-p name) nil)
     (t
      (let ((rules (cond ((gethash name cover-index) '(outside))
                         ((assq name cover-opcodes) (cover-opcode-rules name))
                         ((memq name '(funcall apply)) '(outside))
                         (t (cover-outside-rules name)))))
        (when (memq 'raises rules)
          (cover-lean--stop "`%s' gets %d arguments" name count))
        (when (and (memq 'owned rules) (not (memq name '(puthash remhash clrhash))))
          (cover-lean--stop "`%s' changes a list" name))
        (format "E.%s %s %s"
                (if (seq-intersection rules cover-lean--strong-rules) "run" "ask")
                (cover-lean--string (symbol-name name)) list))))))

(defun cover-lean--literal-list-p (operands)
  "Return non-nil when `memq' of OPERANDS can compare with `equal'."
  (seq-some
   (lambda (operand)
     (pcase operand
       (`(const ,(and v (or (pred symbolp) (pred fixnump))))
        (ignore v) (eq operand (car operands)))
       (`(const ,(and v (pred consp) (pred proper-list-p)))
        (seq-every-p (lambda (x) (or (symbolp x) (fixnump x))) v))))
   operands))

(defun cover-lean--application (name operands atoms)
  "Return the Lean term of a call to NAME.
OPERANDS are as in the IR and ATOMS are their terms."
  (or (and cover-lean--with-state (cover-lean--state-term name operands atoms))
      (cover-lean--without-state name operands atoms)))

(defun cover-lean--without-state (name operands atoms)
  "Return the Lean term of a call to NAME that needs no state, or stop.
OPERANDS and ATOMS are as in `cover-lean--application'."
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
        ((eq name 'memq)
         ;; Identity is equality for symbols and small integers.
         (unless (cover-lean--literal-list-p operands)
           (cover-lean--stop "`memq' compares values whose identity is not known"))
         (format "Prim.member %s" (string-join atoms " ")))
        ((gethash name cover-index)
         (let* ((callee (gethash name cover-index))
                (all (length (cover-lean--arguments callee))))
           (unless (<= (car (plist-get callee :arity)) count all)
             (cover-lean--stop "`%s' gets %d arguments" name count))
           (cl-pushnew name cover-lean--calls)
           (concat (cover-lean-name name)
                   (if (or (not cover-lean--with-state)
                           (cover-lean-pure-p name))
                       ""
                     " E")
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

;; A handler protects a region: the blocks from `push-handler' to a
;; `pop-handler'.  In Lean the region is a computation of its own, which returns
;; the number of the block where it is left and the values that block needs.
;; `State.handle' runs it, and the block with the `push-handler' goes on from
;; there.

(defun cover-lean--split-pops (function)
  "Return FUNCTION with every `pop-handler' at the start of a block."
  (plist-put
   (copy-sequence function) :blocks
   (mapcan
    (lambda (block)
      (let ((parts nil) (name (car block)) (insns nil) (n 0))
        (dolist (insn (cdr block))
          (when (and (equal insn '(pop-handler)) insns)
            (let ((next (intern (format "%s_pop%s" (car block)
                                        (if (= (cl-incf n) 1) "" n)))))
              (push (cons name (reverse (cons (list 'jump next) insns))) parts)
              (setq name next insns nil)))
          (push insn insns))
        (nreverse (cons (cons name (nreverse insns)) parts))))
    (plist-get function :blocks))))

(defun cover-lean--pop-p (block)
  "Return non-nil when BLOCK, as (NAME . INSNS), leaves a region."
  (equal (cadr block) '(pop-handler)))

(defun cover-lean--find-regions (function)
  "Return (REGION-OF . EXITS) for FUNCTION, or stop.
REGION-OF is an alist from a block to the block whose `push-handler' protects
it, or nil.  EXITS is an alist from such a block to those where its region is
left, in order."
  (let* ((blocks (plist-get function :blocks))
         (region-of nil) (exits nil)
         (queue (list (cons (caar blocks) nil))))
    (while queue
      (pcase-let* ((`(,name . ,region) (pop queue))
                   (block (assq name blocks)))
        (if-let* ((known (assq name region-of)))
            (unless (eq (cdr known) region)
              (cover-lean--stop "a block is inside and outside of a handler"))
          (push (cons name region) region-of)
          (pcase (car (last (cdr block)))
            (`(push-handler ,_ ,_ ,caught ,guarded)
             (push (cons caught region) queue)
             (push (cons guarded name) queue))
            (`(return ,_)
             (when region (cover-lean--stop "it returns from inside a handler")))
            (_
             (dolist (next (cover-successors block))
               (if (not (cover-lean--pop-p (assq next blocks)))
                   (push (cons next region) queue)
                 (unless region (cover-lean--stop "it leaves a handler twice"))
                 (cl-pushnew next (alist-get region exits))
                 (push (cons next (cdr (assq region region-of))) queue))))))))
    (cons region-of
          (mapcar (lambda (e) (cons (car e) (reverse (cdr e)))) exits))))

(defun cover-lean--check-regions (function live)
  "Stop when a region of FUNCTION changes a variable that its handler needs.
The handler would see the new value, and here it would get the old one.
LIVE is what `cover-live' returns."
  (let ((blocks (plist-get function :blocks))
        (region-of (car cover-lean--regions)))
    (dolist (block blocks)
      (let ((region (cdr (assq (car block) region-of))))
        ;; The regions around it count as well.
        (while region
          (pcase-let ((`(push-handler ,_ ,_ ,caught ,_)
                       (car (last (cdr (assq region blocks))))))
            (dolist (insn (cdr block))
              (when (memq (cover-sets insn) (cdr (assq caught live)))
                (cover-lean--stop
                 "it changes a local variable that its handler uses"))))
          (setq region (cdr (assq region region-of))))))))

(defun cover-lean--next (block)
  "Return the blocks whose definition that of BLOCK uses."
  (let ((exits (cdr (assq (car block) (cdr cover-lean--regions)))))
    (append (if cover-lean--region
                (seq-difference (cover-successors block)
                                (cdr (assq cover-lean--region
                                           (cdr cover-lean--regions))))
              (cover-successors block))
            exits)))

(defun cover-lean--caught-p (block)
  "Return non-nil when BLOCK, as (NAME . INSNS), begins with the error."
  (eq (car-safe (cadr block)) 'fetch-handler))

(defun cover-lean--handler (kind condition)
  "Return the Lean term for what a handler of KIND catches.
CONDITION is (TERM OPERAND), the conditions or the tag."
  (pcase (cons kind (cadr condition))
    (`(condition-case . (const ,names))
     (let ((names (ensure-list names)))
       (unless (seq-every-p #'symbolp names)
         (cover-lean--stop "it handles something that is no condition"))
       (format "(State.conditions E [%s])"
               (mapconcat (lambda (n) (cover-lean--string (symbol-name n)))
                          names ", "))))
    (`(catcher . ,_)
     (format "(State.tag E %s)"
             (if (consp (car condition)) (cover-lean--stop "%s" (caar condition))
               (car condition))))
    (_ (cover-lean--stop "it computes the conditions that it handles"))))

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
             (`(function ,f)
              (list (cover-lean--literal (list 'cover-function f)) operand))
             (`(captured ,n)
              (list (cover-lean-name (cover-lean--captured n)) nil))
             (_ (list (list "an object is used as a value") operand))))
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
                 (_ (unless cover-lean--with-state
                      (cover-lean--stop "it calls a function it was given")))))
             (let ((values (mapcar #'value operands)))
               (if (eq function 'make-closure)
                   (pcase (cadr (car values))
                     (`(function ,f)
                      (list (format "(Val.closure %s %s)"
                                    (cover-lean--string (symbol-name f))
                                    (seq-reduce
                                     (lambda (tail x) (format "(Val.cons %s %s)" x tail))
                                     (reverse (mapcar #'text (cdr values)))
                                     "Val.nil"))
                            nil))
                     (_ (cover-lean--stop "it makes a closure of a value")))
                 (bind (cover-lean--application
                        function (mapcar #'cadr values)
                        (mapcar #'text values)))))))
         (bind (term)
           (let ((result (format "t_%d" (cl-incf count))))
             (push (format "let %s ← %s" result term) lines)
             (list result nil)))
         (needs (to)
           (mapcar (lambda (slot) (text (value (list 'slot slot))))
                   (cdr (assq to live))))
         (call-block (to arguments)
           (string-join
            (append (list (cover-lean-name (plist-get function :name)
                                           (symbol-name to)))
                    (and cover-lean--with-state '("E"))
                    arguments)
            " "))
         (go (to)
           (let ((exit (and cover-lean--region
                            (seq-position (cdr (assq cover-lean--region
                                                     (cdr cover-lean--regions)))
                                          to))))
             (if exit (format "pure (%d, [%s])" exit
                              (string-join (needs to) ", "))
               (call-block to (needs to))))))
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
               (setq a (bind (format "Prim.eq %s %s" (text a) (text b)))
                     b (list "Val.t" nil)))
             (push (format "if %s = %s then %s\nelse %s" (text a) (text b)
                           (go then) (go else))
                   lines)))
          (`(return ,v) (push (concat "pure " (text (value v))) lines))
          ('(pop-handler))
          (`(fetch-handler (slot ,n))
           (setf (alist-get n env) (list "the_error" nil)))
          (`(push-handler ,kind ,condition ,caught ,guarded)
           (unless cover-lean--with-state (cover-lean--stop "it handles errors"))
           (push (format "match ← State.handle E %s\n    (%s) with"
                         (cover-lean--handler kind (value condition))
                         (call-block guarded (needs guarded)))
                 lines)
           (push (concat "| .error the_error => "
                         (call-block caught (cons "the_error" (needs caught))))
                 lines)
           ;; What the next block needs comes out of the region.
           (seq-do-indexed
            (lambda (exit i)
              (let ((names (seq-map-indexed (lambda (_ n) (format "u_%d" (1+ n)))
                                            (cdr (assq exit live)))))
                (push (format "| .ok (%d, [%s]) => %s" i (string-join names ", ")
                              (let ((outer (and cover-lean--region
                                                (seq-position
                                                 (cdr (assq cover-lean--region
                                                            (cdr cover-lean--regions)))
                                                 exit))))
                                (when outer (error "Two regions end at once"))
                                (call-block exit names)))
                      lines)))
            (cdr (assq (car block) (cdr cover-lean--regions))))
           (push "| .ok _ => throw .outside" lines))
          (_ (cover-lean--stop "it takes a variable number of arguments")))))
    (nreverse lines)))

(defun cover-lean--definition (function part live recursive)
  "Return the text of PART of FUNCTION, a block or nil for the function itself.
RECURSIVE says that it can reach itself."
  (let* ((name (plist-get function :name))
         (block (or part (car (plist-get function :blocks))))
         (cover-lean--region (cdr (assq (car block) (car cover-lean--regions))))
         (slot-name (cover-slot-names function))
         (arguments (if part (append (and (cover-lean--caught-p part) '(the_error))
                                     (mapcar slot-name (cdr (assq (car part) live))))
                      (cover-lean--arguments function))))
    (concat
     ;; A function with state stays closed in the proofs of its callers, which
     ;; use what was proved about it.
     (unless (or recursive (and cover-lean--with-state (not part))) "@[elisp] ")
     "def " (cover-lean-name name (and part (symbol-name (car part))))
     (when cover-lean--with-state " (E : Emacs)")
     (when arguments
       (format "\n    (%s : Val)" (mapconcat #'cover-lean-name arguments " ")))
     (cond (cover-lean--region " : Act (Nat × List Val) := do\n")
           (cover-lean--with-state " : Act Val := do\n")
           (t " : Res Val := do\n"))
     (mapconcat (lambda (line)
                  (concat "  " (string-replace "\n" "\n  " line) "\n"))
                (cover-lean--block function block live) "")
     (when recursive "partial_fixpoint\n"))))

(defun cover-lean-deferred-p (name)
  "Return non-nil when NAME runs at a time that its maker does not choose.
A closure does, and a function that is given to somebody."
  (memq (cover-root-p name) '(given-away closure)))

(defun cover-lean--statement (function calls)
  "Return the statements about FUNCTION.  CALLS are the functions it uses."
  (let* ((symbol (plist-get function :name)) (name (cover-lean-name symbol))
         (arguments (mapcar #'cover-lean-name (cover-lean--arguments function)))
         (list (mapconcat (lambda (a) (concat " " a)) arguments ""))
         (type (string-join (make-list (length arguments) "Val → ") ""))
         (binder (if arguments (concat " (" (string-trim list) " : Val)") ""))
         (state cover-lean--with-state)
         ;; What is true of the state now may not be when the function runs.
         (now (and state (not (cover-lean-deferred-p symbol))))
         (pre-type (concat type (if now "World → " "") "Prop"))
         (pre (concat "pre" list (if now " w" "")))
         (world (if state (format " (w : World), w.Ok → %s.Loaded w →" name) ","))
         (every (if (or arguments state)
                    (concat "∀" binder (if state world ",") " ") ""))
         (loaded (seq-filter (lambda (v) (cover-variable-loaded-p v (plist-get function :file)))
                             (sort (copy-sequence cover-lean--variables)
                                   #'string<))))
    (concat
     (when state
       (concat
        "/-- What is true once the file is loaded: these variables have a value. -/\n"
        "def " name ".Loaded (w : World) : Prop :=\n  "
        (string-join
         (append (mapcar (lambda (v) (format "w.vars %s ≠ none"
                                             (cover-lean--string (symbol-name v))))
                         loaded)
                 (mapcar (lambda (c) (concat (cover-lean-name c) ".Loaded w"))
                         (seq-remove #'cover-lean-pure-p calls))
                 '("True"))
         " ∧\n  ")
        "\n\n"))
     "/-- What covers the function: for all arguments that satisfy `pre`, it ends,\n"
     "signals nothing and returns a value that satisfies `post`."
     (if state "  `E` is all that\nis not known, and `w` the state it starts in." "")
     (if (and state (not now))
         "  It runs later, at a time\nof its own, so `pre` cannot speak of the state." "")
     " -/\n"
     "def " name ".Covered (pre : " pre-type ")\n"
     "    (post : " type (if state "World → Val → World → Prop" "Val → Prop")
     ") : Prop :=\n  "
     (when state "∀ E : Emacs, ") every pre " →\n    "
     (if state (format "Ends (%s E%s) w (post%s w)" name list list)
       (format "Runs (%s%s) (post%s)" name list list))
     "\n\n"
     "/-- The contract is not empty. -/\n"
     "def " name ".Example (pre : " pre-type ") : Prop :=\n  "
     (if arguments (concat "∃" list ", ") "")
     (if now (format "∃ w : World, w.Ok ∧ %s.Loaded w ∧ " name) "") pre "\n\n"
     "/-- Nothing is asked of a caller. -/\n"
     "def " name ".Total (pre : " pre-type ") : Prop :=\n  "
     (cond (now every) (arguments (concat "∀" list ", ")) (t "")) pre "\n")))

(defvar cover-lean--modules nil
  "A list of the `cover-index' it is for, and hash tables of the modules without
and with state.")

(defun cover-lean--module (name state)
  "Return the module of NAME, with STATE or without, or why there is none.
A module is a plist with :text, :calls and :state."
  (unless (eq (car cover-lean--modules) cover-index)
    (setq cover-lean--modules (list cover-index (make-hash-table :test #'eq)
                                    (make-hash-table :test #'eq))))
  (let ((table (nth (if state 2 1) cover-lean--modules)))
    (or (gethash name table)
        (puthash name
                 (let ((cover-lean--with-state (and state name)))
                   (cover-lean--write-module name))
                 table))))

(defvar cover-lean--open nil "The functions whose purity is being looked at.")

(defun cover-lean--pure-obstacle (name)
  "Return why NAME cannot be written without state, or nil."
  (if (memq name cover-lean--open) "it and another function call each other"
    (let ((module (cover-lean--module name nil))
          (cover-lean--open (cons name cover-lean--open)))
      (if (stringp module) module
        (seq-some (lambda (callee)
                    (when-let* ((why (cover-lean--pure-obstacle callee)))
                      (format "it calls `%s': %s" callee why)))
                  (plist-get module :calls))))))

(defun cover-lean-pure-p (name)
  "Return non-nil when NAME can be written without state."
  (let ((cover-lean--with-state nil))
    (null (cover-lean--pure-obstacle name))))

(defun cover-lean-module (name)
  "Return the module of the function NAME, a plist with :text, :calls, :state.
When the function cannot be written, return the reason, a string."
  (cover-lean--module name (not (cover-lean-pure-p name))))

(defun cover-lean--write-module (name)
  "Return the module of NAME, as `cover-lean--module' does."
  (catch 'cover-lean-obstacle
    (let* ((function (cover-lean--shorten
                      (cover-lean--split-pops (cover-function name))))
           (cover-lean--calls nil) (cover-lean--variables nil)
           (cover-lean--regions (cover-lean--find-regions function))
           (live (cover-live function))
           (blocks (plist-get function :blocks))
           ;; The first block is the body of the function itself.
           (nodes (cons name (mapcar #'car (cdr blocks))))
           (block-of (lambda (node) (if (eq node name) (car blocks)
                                      (assq node blocks))))
           (texts nil))
      (when (string-match-p "[+=\\*?\"<>|]" (symbol-name name))
        (cover-lean--stop "its name cannot be that of a file"))
      ;; Blocks of a closure use what it captured, wherever they are.
      (when-let* ((captures (plist-get function :captures)))
        (setq function (cover-lean--with-captures function)
              blocks (plist-get function :blocks)
              live (cover-live function)))
      (cover-lean--check-regions function live)
      ;; Which nodes a node can reach is known once its text is written.
      (let ((edges (mapcar
                    (lambda (node)
                      (let* ((cover-lean--calls nil) (block (funcall block-of node))
                             (cover-lean--region
                              (cdr (assq (car block) (car cover-lean--regions)))))
                        (cover-lean--block function block live)
                        (cons node
                              (append (cover-lean--next block)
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
        (list
         :state (and cover-lean--with-state t)
         :calls callees
         :text
         (concat
          "-- Generated by lean-cover from the IR of `" (symbol-name name)
          "'; do not edit.\n"
          "-- Source: lisp/" (plist-get function :file) "\n"
          (if cover-lean--with-state "import Cover.Semantics.World\n"
            "import Cover.Semantics.Lemmas\n")
          (mapconcat (lambda (callee) (cover-lean-import "Generated" callee))
                     callees "")
          "\nset_option linter.unusedVariables false\n\n"
          "namespace Cover.Lisp\n\n"
          (string-join (nreverse texts) "\n")
          "\n" (cover-lean--statement function callees)
          "\nend Cover.Lisp\n"))))))

(defun cover-lean--with-captures (function)
  "Return FUNCTION with its captured variables as parameters before the others.
The captured variable N becomes a slot of its own, so that it is passed on
from block to block like any other."
  (let* ((names (cover-lean--arguments function))
         (more (- (length names) (length (plist-get function :parameters))))
         (slot (lambda (n) (list 'slot (+ 1000 n))))
         (blocks
          (mapcar
           (lambda (block)
             (cl-labels ((swap (x)
                           (pcase x
                             (`(captured ,n) (funcall slot n))
                             (`(,(or 'const 'function 'opaque) . ,_) x)
                             ((pred consp) (mapcar #'swap x))
                             (_ x))))
               (cons (car block)
                     (mapcar (lambda (insn)
                               (pcase insn
                                 (`(set-par-to-local ,to ,i)
                                  (list 'set-par-to-local to (+ i more)))
                                 (_ (swap insn))))
                             (cdr block)))))
           (plist-get function :blocks))))
    (setcdr (car blocks)
            (append (mapcar (lambda (n) (list 'set-par-to-local (funcall slot n) n))
                            (number-sequence 0 (1- more)))
                    (cdr (car blocks))))
    (append (list :parameters names :captures nil :captured more :blocks blocks)
            function)))

(defun cover-lean-closure (names)
  "Return an alist (NAME . MODULE) for NAMES and all they use, sorted.
Return (obstacle NAME REASON) for the first that cannot be written instead."
  (let ((queue names) done obstacle)
    (while (and queue (not obstacle))
      (let ((name (pop queue)))
        (unless (assq name done)
          (let ((module (cover-lean-module name)))
            (if (stringp module) (setq obstacle (list 'obstacle name module))
              (push (cons name module) done)
              (setq queue (append (plist-get module :calls) queue)))))))
    ;; Modules cannot import each other in a circle.
    (or obstacle
        (let ((circle (seq-find
                       #'cdr (cover-components
                              (mapcar #'car done)
                              (lambda (name)
                                (plist-get (cdr (assq name done)) :calls))))))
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
