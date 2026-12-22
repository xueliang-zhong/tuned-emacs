;;; cover-ledger.el --- list what every function takes for granted -*- lexical-binding: t; -*-

;; Commentary:
;; Applies the rules of cover-rules.el to the IR.  An entry is
;; (ID RULE BLOCK EXPRESSION).  An expression is written with the values at the
;; start of the block, or of the last block before it where paths meet: vN is
;; what slot N holds there.

;;; Code:

(require 'cover-ir)
(require 'cover-rules)

(defvar cover-entries nil
  "Hash table from the name of a function to its entries.")
(defvar cover-callers nil
  "Hash table from a function to the functions of lisp/ that call it.")
(defvar cover-given-away nil
  "Hash table from a function to those that use it as a value.")

;; ============================================================
;; Expressions
;; ============================================================
(defun cover--size (x)
  "Return the number of atoms in X, at most about 40."
  (cond ((atom x) 1)
        (t (let ((n 0))
             (while (and (consp x) (< n 40))
               (cl-incf n (cover--size (pop x))))
             n))))

(defun cover-text (expression)
  "Return EXPRESSION as text on one line, with long parts left out."
  (cl-labels ((short (x depth)
                (cond ((stringp x)
                       (if (> (length x) 40) (concat (substring x 0 37) "...")
                         x))
                      ((atom x) x)
                      ((and (> depth 0) (> (cover--size x) 24)) '_)
                      ((proper-list-p x)
                       (mapcar (lambda (y) (short y (1+ depth))) x))
                      (t x))))
    (let ((print-escape-newlines t) (print-quoted t) (print-length 40)
          (print-level 12))
      (prin1-to-string (short expression 0)))))

(defun cover--constant (value)
  "Return an expression whose value is the constant VALUE."
  (cond ((or (null value) (eq value t) (keywordp value)
             (numberp value) (stringp value))
         value)
        ((vectorp value) value)
        ((eq (car-safe value) 'cover-function) (list 'function (cadr value)))
        (t (list 'quote value))))

(defun cover--known-identity-p (expression)
  "Return non-nil when `eq' and `equal' agree on the value of EXPRESSION.
They do for a literal symbol and a small integer."
  (or (memq expression '(nil t)) (keywordp expression) (fixnump expression)
      (and (eq (car-safe expression) 'quote) (symbolp (cadr expression)))))

(defun cover--known-elements-p (expression key)
  "Return non-nil when all elements of the literal list EXPRESSION are symbols
or small integers.  With KEY it is about the car of each."
  (let ((value (and (eq (car-safe expression) 'quote) (cadr expression))))
    (and (consp value) (proper-list-p value)
         (seq-every-p (lambda (x)
                        (let ((x (if key (car-safe x) x)))
                          (or (symbolp x) (fixnump x))))
                      value))))

;; ============================================================
;; One function
;; ============================================================
(defvar cover--found nil "The entries found so far, newest first.")
(defvar cover--name nil "The function being read.")

(defun cover--add (rule block expression)
  "Add an entry of RULE in BLOCK about EXPRESSION."
  (cover-rule rule)
  (unless (and (memq rule cover-once-rules)
               (seq-find (lambda (e) (eq (nth 1 e) rule)) cover--found))
    (push (list nil rule block expression) cover--found)))

(defun cover--add-callee (block name count)
  "Add an entry in BLOCK for calling NAME with COUNT arguments, once."
  (let ((expression (list name count)))
    (unless (seq-find (lambda (e) (and (eq (nth 1 e) 'callee)
                                       (equal (nth 3 e) expression)))
                      cover--found)
      (cover--add 'callee block expression))))

(defun cover--note (table key)
  "Add the current function to those of KEY in the hash TABLE."
  (cl-pushnew cover--name (gethash key table)))

(defun cover--named-call (block name arguments)
  "Add the entries of a call in BLOCK by name: NAME with ARGUMENTS."
  (let ((expression (cons name arguments)))
    (cond
     ((and (memq name '(funcall apply)) arguments)
      ;; The function is the first argument; `apply' has a list as the last.
      (let ((function (car arguments)))
        (when (eq name 'apply) (cover--add 'domain block expression))
        (pcase function
          (`(,(or 'quote 'function) ,(and f (pred symbolp) (pred identity)))
           (if (eq name 'funcall) (cover--named-call block f (cdr arguments))
             (cover--called block f expression)))
          (_ (cover--add 'computed block expression)))))
     (t
      (cover--add-callee block name (length arguments))
      (cover--called block name expression)))
    ;; A function given away can be called at any time.  The one that is called
    ;; here is not given away.
    (dolist (argument (if (memq name '(funcall apply)) (cdr arguments)
                        arguments))
      (pcase argument
        (`(,(or 'quote 'function) ,(and f (pred symbolp)))
         (when (gethash f cover-index) (cover--note cover-given-away f)))))))

(defun cover--called (block name expression)
  "Add the entries of EXPRESSION in BLOCK, a call to NAME."
  (if (gethash name cover-index)
      (progn (cover--note cover-callers name)
             (cover--add 'requires block expression))
    (dolist (rule (cover-outside-rules name))
      (cover--add rule block expression))))

(defun cover--opcode (block function arguments)
  "Add the entries of an instruction in BLOCK: FUNCTION on ARGUMENTS."
  (dolist (rule (cover-opcode-rules function))
    (unless (pcase rule
              ;; Some literals settle the matter at once.
              ('identity
               (pcase function
                 ('eq (seq-some #'cover--known-identity-p arguments))
                 (_ (or (cover--known-identity-p (car arguments))
                        (cover--known-elements-p (cadr arguments)
                                                 (eq function 'assq))))))
              ('arith
               (and (cdr arguments)
                    (seq-every-p (lambda (x) (and (integerp x) (/= x 0)))
                                 (cdr arguments)))))
      (cover--add rule block
                  (if arguments (cons function arguments) function)))))

(defun cover--walk (function visit)
  "Call VISIT on each call in FUNCTION with the block, what it is and its parts.
VISIT gets BLOCK, KIND and ARGUMENTS, where KIND is `funcall', the function of
an instruction in a list, or `handler'."
  (let ((blocks (plist-get function :blocks))
        (before (cover-predecessors function))
        (name (cover-slot-names function))
        (after (make-hash-table :test #'eq))
        (max-lisp-eval-depth 100000))
    (cl-labels
        ((value (operand env)
           (pcase operand
             (`(slot ,n) (let ((known (assq n env)))
                           (if known (cdr known) (funcall name n))))
             (`(const ,v) (cover--constant v))
             (`(function ,f) (list 'function f))
             (`(captured ,n) (intern (format "captured%d" n)))
             (`(opaque ,type) (intern (format "<%s>" type)))
             (_ operand)))
         (call (source env block)
           (let* ((function (nth 1 source))
                  (arguments (mapcar (lambda (x) (value x env))
                                     (nthcdr 2 source))))
             (cond ((eq function 'funcall)
                    (funcall visit block 'funcall arguments)
                    (pcase (car arguments)
                      (`(,(or 'quote 'function) ,(and f (pred symbolp)))
                       (cons f (cdr arguments)))
                      (_ (cons 'funcall arguments))))
                   (t (funcall visit block (list function) arguments)
                      (if arguments (cons function arguments)
                        (list function))))))
         (run (block)
           (or (gethash block after)
               (let* ((from (cdr (assq block before)))
                      ;; One way in: the values are those at the end of it.
                      (env (and (= (length from) 1)
                                (not (eq (gethash (car from) after) 'open))
                                (progn (puthash block 'open after)
                                       (let ((e (run (car from))))
                                         (and (listp e) (copy-sequence e)))))))
                 (puthash block 'open after)
                 (dolist (insn (cdr (assq block blocks)))
                   (let ((rules (cover-instruction-rules (car insn))))
                     (when (memq 'handled rules)
                       (funcall visit block 'handler
                                (list (nth 1 insn) (value (nth 2 insn) env)))))
                   (pcase insn
                     (`(set (slot ,n) (,(or 'call 'callref) . ,rest))
                      (setf (alist-get n env)
                            (call (cons 'call rest) env block)))
                     (`(,(or 'set 'setimm) (slot ,n) ,source)
                      (setf (alist-get n env) (value source env)))
                     (`(set-par-to-local (slot ,n) ,_)
                      (setf (alist-get n env) (funcall name n)))
                     (`(,(or 'set-args-to-local 'set-rest-args-to-local)
                        (slot ,n) . ,_)
                      (setf (alist-get n env) (funcall name n)))
                     (`(fetch-handler (slot ,n))
                      (setf (alist-get n env) 'the-error))
                     (`(,(or 'call 'callref) . ,_) (call insn env block))
                     (`(set . ,_) (error "Cannot read %S" insn))))
                 (puthash block (or env '((nothing))) after)))))
      (dolist (block blocks) (run (car block))))))

(defun cover--id (rule expression count)
  "Return the id of the COUNTth entry of RULE about EXPRESSION.
It depends on the content only, so an edit elsewhere does not change it."
  (concat (symbol-name rule) "-"
          (substring (secure-hash 'sha256 (format "%s %s %S %d" cover--name rule
                                                  expression count))
                     0 6)))

(defun cover--read-function (function)
  "Return the entries of FUNCTION, without ids."
  (let ((cover--found nil)
        (cover--name (plist-get function :name)))
    (cover--walk function
                 (lambda (block kind arguments)
                   (pcase kind
                     ('handler (cover--add 'handled block
                                           (cons (car arguments)
                                                 (cdr arguments))))
                     ('funcall (cover--named-call block 'funcall arguments))
                     (`(,opcode) (cover--opcode block opcode arguments)))))
    (dolist (loop (cover-loops function))
      (cover--add 'ends (car loop) (list 'loop (car loop))))
    (when (plist-get function :predicted)
      (cover--add 'predicted 'return (plist-get function :predicted)))
    (when (eq (plist-get function :interactive) 'code)
      (cover--add 'unread 'interactive '(interactive _)))
    (nreverse cover--found)))

(defun cover--name-entries (name entries)
  "Give the ENTRIES of the function NAME their ids."
  (let ((cover--name name) (seen (make-hash-table :test #'equal)))
    (dolist (entry entries entries)
      (setcar entry
              (let ((key (cdr entry)))
                (setq key (list (nth 0 key) (nth 2 key)))
                (cover--id (nth 1 entry) (nth 3 entry)
                           (cl-incf (gethash key seen 0))))))))

(defun cover--quiet-form-p (form)
  "Return non-nil when running the top-level FORM takes nothing for granted."
  (or (memq (car-safe form) '(provide require make-variable-buffer-local))
      (and (memq (car-safe form) '(defvar defconst))
           (let ((value (nth 2 form)))
             (or (atom value) (eq (car value) 'quote))))))

(defun cover-ledger ()
  "Read the IR and set `cover-entries', `cover-callers', `cover-given-away'."
  (cover-load)
  (setq cover-entries (make-hash-table :test #'eq)
        cover-callers (make-hash-table :test #'eq)
        cover-given-away (make-hash-table :test #'eq))
  (dolist (function cover-functions)
    (puthash (plist-get function :name) (cover--read-function function)
             cover-entries))
  ;; Functions that can call themselves, directly or through each other.
  (let ((calls (make-hash-table :test #'eq)))
    (maphash (lambda (callee callers)
               (dolist (caller callers) (push callee (gethash caller calls))))
             cover-callers)
    (dolist (component (cover-components
                        (mapcar (lambda (f) (plist-get f :name)) cover-functions)
                        (lambda (f) (gethash f calls))))
      (dolist (cover--name component)
        (let ((new nil))
          (dolist (entry (gethash cover--name cover-entries))
            (when (and (eq (nth 1 entry) 'requires)
                       (memq (cover--callee (nth 3 entry)) component)
                       (or (cdr component)
                           (eq (cover--callee (nth 3 entry)) cover--name)))
              (push (list nil 'ends (nth 2 entry) (nth 3 entry)) new)))
          (when new
            (puthash cover--name (append (gethash cover--name cover-entries)
                                         (nreverse new))
                     cover-entries))))))
  ;; What runs when a file is loaded is byte code that nobody read.
  (dolist (file cover-files)
    (let ((name (intern (concat "toplevel:"
                                (file-name-base (plist-get file :file))))))
      (puthash name
               (mapcar (lambda (form) (list nil 'unread 'toplevel
                                            (list (car-safe form) '_
                                                  (secure-hash
                                                   'md5 (prin1-to-string form)))))
                       (seq-remove #'cover--quiet-form-p
                                   (plist-get file :toplevel)))
               cover-entries)))
  (maphash #'cover--name-entries cover-entries)
  (dolist (table (list cover-callers cover-given-away))
    (maphash (lambda (key names)
               (puthash key (sort (copy-sequence names) #'string<) table))
             table)))

(defun cover--callee (expression)
  "Return the function that EXPRESSION, the subject of `requires', calls."
  (if (eq (car expression) 'apply) (cadr (cadr expression)) (car expression)))

(defun cover-root-p (name)
  "Return why nobody in lisp/ answers for the arguments of NAME, or nil."
  (let ((function (gethash name cover-index)))
    (cond ((plist-get function :interactive) 'command)
          ((gethash name cover-given-away) 'given-away)
          ((string-match-p "/[0-9]+\\'" (symbol-name name)) 'closure)
          ((null (remq name (gethash name cover-callers))) 'no-caller))))

(defun cover-facts (function)
  "Return hints for a proof about FUNCTION: its loops and what they change."
  (let ((live (cover-live function)) (name (cover-slot-names function)))
    (mapcar
     (lambda (loop)
       (let ((slots (cdr (assq (car loop) live))) changed)
         (dolist (block (plist-get function :blocks))
           (when (memq (car block) (cdr loop))
             (dolist (insn (cdr block))
               (when (memq (cover-sets insn) slots)
                 (cl-pushnew (cover-sets insn) changed)))))
         (list 'loop (car loop) :blocks (cdr loop)
               :changes (mapcar name (sort changed #'<)))))
     (cover-loops function))))

(provide 'cover-ledger)
;;; cover-ledger.el ends here
