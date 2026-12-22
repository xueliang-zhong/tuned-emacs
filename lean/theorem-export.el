;;; theorem-export.el --- translate theorems and their functions to Lean -*- lexical-binding: t; -*-

;; Every theorem of lisp/ with a `:by' becomes a proposition in
;; Tuned/Generated/, together with the functions it calls, translated from
;; their source.  The files are committed; CI exports again and compares.
;;
;; Write: emacs -Q --batch -L lisp -l lean/theorem-export.el \
;;          -f tuned-theorem-export
;; Check: the same with -f tuned-theorem-export-check
;;
;; An expression becomes a term of the type `Res Val' of Tuned/Elisp/Val.lean.
;; Only what the model covers is translated.  Anything else stops the export
;; with the file, the definition, the form and the reason: a guess here would
;; make Lean prove something about another program.

;;; Code:

(require 'cl-lib)
(require 'seq)
(require 'subr-x)
(require 'tuned-theorem)

(defconst tuned-theorem-export--lean-dir
  (file-name-directory (or load-file-name buffer-file-name))
  "The directory of the Lean project.")

(defconst tuned-theorem-export--primitives
  '((null "null" 1) (not "not" 1) (consp "consp" 1) (atom "atom" 1)
    (listp "listp" 1) (integerp "integerp" 1) (stringp "stringp" 1)
    (symbolp "symbolp" 1) (equal "equal" 2) (eq "eq" 2)
    (cons "cons" 2) (car "car" 1) (cdr "cdr" 1) (nth "nth" 2)
    (nthcdr "nthcdr" 2) (length "length" 1) (reverse "reverse" 1)
    (member "member" 2) (assoc "assoc" 2)
    (mod "mod" 2) (% "rem" 2) (1+ "succ" 1) (1- "pred" 1)
    (cadr "cadr" 1) (cddr "cddr" 1) (car-safe "carSafe" 1)
    (cdr-safe "cdrSafe" 1)
    (aref "aref" 2) (substring "substring" (1 . 3))
    (string-prefix-p "stringPrefix" 2) (string-suffix-p "stringSuffix" 2)
    (string= "stringEq" 2) (string-equal "stringEq" 2)
    (string-empty-p "stringEmpty" 1) (make-string "makeString" 2)
    (concat nil many 0 "concat")
    (list nil many 0 "list")
    (append "append" many 0 "appendN")
    (+ "add" many 0 "addN") (- "sub" many 0 "subN") (* "mul" many 0 "mulN")
    (/ "div" many 1 "divN")
    (< "lt" many 1 "ltN") (<= "le" many 1 "leN") (> "gt" many 1 "gtN")
    (>= "ge" many 1 "geN") (= "numEq" many 1 "numEqN")
    (min "min" many 1 "minN") (max "max" many 1 "maxN"))
  "The Lisp functions of the model with their names in `Tuned.Elisp.Prim'.
An entry is (FUNCTION NAME ARITY), where ARITY is a number or (LEAST . MOST),
the arguments left out being nil.  It is (FUNCTION NAME many LEAST LIST-NAME)
for one that takes LEAST or more: NAME is used for two of them and LIST-NAME,
on a list, otherwise.")

(defconst tuned-theorem-export--mappers
  '((mapcar . "mapcar") (seq-filter . "seqFilter") (seq-find . "seqFind")
    (seq-some . "seqSome"))
  "The functions of a function and a sequence, with their names in the model.")

;; ============================================================
;; Errors
;; ============================================================
(defvar tuned-theorem-export--where nil
  "The definition being translated, as (FILE . NAME).")

(defun tuned-theorem-export--fail (form reason &rest arguments)
  "Stop the export: FORM cannot be translated because of REASON.
REASON is a format string for ARGUMENTS."
  (error "%s: %s: %s: %S"
         (file-name-nondirectory (or (car tuned-theorem-export--where) "?"))
         (cdr tuned-theorem-export--where)
         (apply #'format reason arguments)
         form))

;; ============================================================
;; The definitions of lisp/
;; ============================================================
(defvar tuned-theorem-export--functions nil
  "A table from the name of a function to (FILE PARAMETERS BODY).")

(defvar tuned-theorem-export--constants nil
  "A table from the name of a `defconst' to its value form.")

(defvar tuned-theorem-export--specials nil
  "A table of the variables that lisp/ defines; binding one is dynamic.")

(defun tuned-theorem-export--index (directory)
  "Read the definitions of the tuned-*.el files in DIRECTORY."
  (setq tuned-theorem-export--functions (make-hash-table :test #'eq)
        tuned-theorem-export--constants (make-hash-table :test #'eq)
        tuned-theorem-export--specials (make-hash-table :test #'eq))
  (dolist (file (directory-files directory t "\\`tuned-.*\\.el\\'"))
    (with-temp-buffer
      (insert-file-contents file)
      (condition-case nil
          (while t
            (let* ((form (read (current-buffer)))
                   (name (car-safe (cdr-safe form))))
              (pcase (car-safe form)
                ((or 'defun 'defsubst)
                 ;; Two definitions: which one runs is not known here.  It
                 ;; only matters when a theorem calls the function.
                 (puthash name
                          (if (gethash name tuned-theorem-export--functions)
                              'twice
                            (cons file (nthcdr 2 form)))
                          tuned-theorem-export--functions))
                ((or 'defvar 'defcustom 'defvar-local)
                 (puthash name t tuned-theorem-export--specials))
                ('defconst
                 (puthash name t tuned-theorem-export--specials)
                 (puthash name (nth 2 form)
                          tuned-theorem-export--constants)))))
        (end-of-file nil)))))

(defun tuned-theorem-export--body (body)
  "Return BODY of a function without its docstring and declarations."
  (when (and (stringp (car body)) (cdr body))
    (setq body (cdr body)))
  (while (eq (car-safe (car body)) 'declare)
    (setq body (cdr body)))
  body)

(defun tuned-theorem-export--parameters (parameters)
  "Return (REQUIRED . OPTIONAL), two lists of names, for PARAMETERS."
  (let ((required nil) (optional nil) (more nil))
    (dolist (parameter parameters)
      (pcase parameter
        ('&optional (setq more t))
        ('&rest (tuned-theorem-export--fail parameters
                                            "&rest is not in the subset"))
        ((guard more) (push parameter optional))
        (_ (push parameter required))))
    (cons (nreverse required) (nreverse optional))))

;; ============================================================
;; Text
;; ============================================================
(defun tuned-theorem-export--indent (text columns)
  "Return TEXT with every line but the first moved right by COLUMNS."
  (string-replace "\n" (concat "\n" (make-string columns ?\s)) text))

(defun tuned-theorem-export--name (symbol)
  "Return SYMBOL quoted for Lean.
A quote mark is refused because the names made up here end in one."
  (let ((name (symbol-name symbol)))
    (when (or (string-match-p "[«»'\n]" name) (equal name "")
              (not (eq symbol (intern-soft name))))
      (tuned-theorem-export--fail symbol "a name Lean cannot have"))
    (concat "«" name "»")))

(defun tuned-theorem-export--string (string)
  "Return STRING as a Lean literal."
  (concat
   "\""
   (mapconcat
    (lambda (character)
      (cond ((memq character '(?\" ?\\)) (string ?\\ character))
            ((eq character ?\n) "\\n")
            ((or (< character 32) (= character 127))
             (format "\\x%02x" character))
            ((or (<= #xd800 character #xdfff) (> character #x10ffff))
             (tuned-theorem-export--fail
              string "a character that is not in Unicode"))
            (t (string character))))
    string "")
   "\""))

(defun tuned-theorem-export--literal (value)
  "Return the Lisp VALUE as a Lean term of the type `Val'."
  (cond ((null value) "Val.nil")
        ((eq value t) "Val.t")
        ((integerp value)
         (format (if (< value 0) "(Val.int (%d))" "(Val.int %d)") value))
        ((stringp value)
         (format "(Val.str %s)" (tuned-theorem-export--string value)))
        ((and (symbolp value) (eq value (intern-soft (symbol-name value))))
         (format "(Val.sym %s)"
                 (tuned-theorem-export--string (symbol-name value))))
        ((consp value)
         (format "(Val.cons %s %s)"
                 (tuned-theorem-export--literal (car value))
                 (tuned-theorem-export--literal (cdr value))))
        (t (tuned-theorem-export--fail value "a value that is not modelled"))))

;; A translation is (value . TEXT), a term of the type `Val' that is safe as an
;; argument, or (res . TEXT), one of the type `Res Val' that is not.  A variable
;; or a literal has no effect, so it needs no step of its own.

(defun tuned-theorem-export--res (term)
  "Return the text of TERM as a computation."
  (if (eq (car term) 'value) (concat "pure " (cdr term)) (cdr term)))

(defun tuned-theorem-export--argument (term)
  "Return the text of TERM as an argument inside a `do'."
  (cond ((eq (car term) 'value) (cdr term))
        ((string-match-p "\\`\\(?:do\\|if\\)\\_>" (cdr term))
         (format "(← (%s))" (tuned-theorem-export--indent (cdr term) 4)))
        (t (format "(← %s)" (tuned-theorem-export--indent (cdr term) 3)))))

(defun tuned-theorem-export--branch (term)
  "Return the text of TERM for a branch or the end of a block.
A block gets parentheses and so a `do' of its own: Lean runs `(← ...)' in the
nearest one, and Lisp evaluates a branch only when it is taken."
  (let ((text (tuned-theorem-export--res term)))
    (if (string-match-p "\\`\\(?:do\\|if\\)\\_>" text)
        (format "(%s)" (tuned-theorem-export--indent text 1))
      text)))

(defun tuned-theorem-export--tail (term)
  "Return the text of TERM as the last item of a block.
A block at the end of a block goes on with it."
  (let ((text (tuned-theorem-export--res term)))
    (cond ((string-prefix-p "do\n  " text)
           (string-replace "\n  " "\n" (substring text 5)))
          ((string-prefix-p "do " text) (substring text 3))
          (t text))))

(defun tuned-theorem-export--do (&rest items)
  "Return the block of ITEMS, on one line when it is short."
  (let ((line (concat "do " (string-join items "; "))))
    (cons 'res
          (if (and (< (string-width line) 70) (not (string-search "\n" line)))
              line
            (concat "do\n  "
                    (mapconcat (lambda (item)
                                 (tuned-theorem-export--indent item 2))
                               items "\n  "))))))

(defun tuned-theorem-export--bind (name term)
  "Return the item of a block that binds the Lean NAME to TERM."
  (if (eq (car term) 'value)
      (format "let %s := %s" name (cdr term))
    (format "let %s ← %s" name
            (tuned-theorem-export--indent
             (tuned-theorem-export--branch term) 2))))

(defun tuned-theorem-export--if (condition then else)
  "Return a conditional on the text CONDITION between the terms THEN and ELSE."
  (let* ((then (tuned-theorem-export--branch then))
         (else (tuned-theorem-export--branch else))
         (line (format "if truthy %s then %s else %s" condition then else)))
    (if (and (< (string-width line) 70) (not (string-search "\n" line)))
        line
      (format "if truthy %s then\n  %s\nelse\n  %s"
              (tuned-theorem-export--indent condition 10)
              (tuned-theorem-export--indent then 2)
              (tuned-theorem-export--indent else 2)))))

(defun tuned-theorem-export--call (function arguments &optional list)
  "Return the call of the Lean FUNCTION with the terms ARGUMENTS.
With LIST non-nil they are the elements of its only argument."
  (let* ((texts (mapcar #'tuned-theorem-export--argument arguments))
         (line (if list
                   (format "%s [%s]" function (string-join texts ", "))
                 (string-join (cons function texts) " ")))
         (text (if (and (< (string-width line) 76)
                        (not (string-search "\n" line)))
                   line
                 (if list
                     (format "%s [\n    %s]" function
                             (mapconcat (lambda (text)
                                          (tuned-theorem-export--indent text 4))
                                        texts ",\n    "))
                   (concat function "\n    "
                           (mapconcat (lambda (text)
                                        (tuned-theorem-export--indent text 4))
                                      texts "\n    "))))))
    (if (seq-every-p (lambda (term) (eq (car term) 'value)) arguments)
        (cons 'res text)
      (tuned-theorem-export--do text))))

;; ============================================================
;; Expressions
;; ============================================================
(defvar tuned-theorem-export--called nil
  "The functions of lisp/ called by what is being translated.")

(defvar tuned-theorem-export--pushed nil
  "The variables whose list may be given to `nreverse'.
See `tuned-theorem-export--only-pushed-p'.")

(defconst tuned-theorem-export--nil '(value . "Val.nil")
  "The translation of nil.")

(defun tuned-theorem-export--variable (symbol)
  "Return the Lean name of SYMBOL, a variable that is being bound."
  (cond ((or (memq symbol '(nil t)) (keywordp symbol) (not (symbolp symbol)))
         (tuned-theorem-export--fail symbol "not a variable"))
        ((or (special-variable-p symbol)
             (gethash symbol tuned-theorem-export--specials))
         (tuned-theorem-export--fail
          symbol "a dynamic binding, which is not in the subset"))
        (t (tuned-theorem-export--name symbol))))

(defun tuned-theorem-export--atom (form variables)
  "Translate FORM, which is not a cons, where VARIABLES are bound."
  (cond ((memq form variables)
         (cons 'value (tuned-theorem-export--name form)))
        ((or (not (symbolp form)) (memq form '(nil t)) (keywordp form))
         (cons 'value (tuned-theorem-export--literal form)))
        (t
         (let ((value (gethash form tuned-theorem-export--constants 'none)))
           (cond ((eq value 'none)
                  (tuned-theorem-export--fail
                   form "a free variable that is not a constant"))
                 ((eq (car-safe value) 'quote)
                  (cons 'value (tuned-theorem-export--literal (cadr value))))
                 ((or (consp value)
                      (and (symbolp value) (not (memq value '(nil t)))
                           (not (keywordp value))))
                  (tuned-theorem-export--fail
                   form "a constant whose value is computed"))
                 (t (cons 'value (tuned-theorem-export--literal value))))))))

(defun tuned-theorem-export--progn (forms variables &optional live)
  "Translate FORMS, evaluated in order, where VARIABLES are bound.
See `tuned-theorem-export--live' for LIVE."
  (if (null (cdr forms))
      (tuned-theorem-export--live (car forms) variables live)
    ;; The value is dropped, but the form may assign, signal or not end.
    (let ((items (tuned-theorem-export--step (car forms) variables "_"))
          (rest (tuned-theorem-export--progn (cdr forms) variables live)))
      (if items
          (apply #'tuned-theorem-export--do
                 (append items (list (tuned-theorem-export--tail rest))))
        rest))))

(defun tuned-theorem-export--conditional (condition then else)
  "Return the translation of (if CONDITION THEN ELSE), three terms."
  (let ((text (tuned-theorem-export--if
               (tuned-theorem-export--argument condition) then else)))
    (if (eq (car condition) 'value)
        (cons 'res text)
      (tuned-theorem-export--do text))))

(defun tuned-theorem-export--either (first rest)
  "Return FIRST when it is not nil and REST otherwise, as `or' does.
Both are terms."
  (if (eq (car first) 'value)
      (tuned-theorem-export--conditional first first rest)
    ;; No Lisp name has a quote mark, and REST binds its own if it needs one.
    (tuned-theorem-export--do
     (tuned-theorem-export--bind "«or'»" first)
     (tuned-theorem-export--if "«or'»" '(value . "«or'»") rest))))

(defun tuned-theorem-export--cond (clauses variables)
  "Translate the CLAUSES of a `cond' where VARIABLES are bound."
  (if (null clauses)
      tuned-theorem-export--nil
    (let* ((clause (car clauses))
           (condition (tuned-theorem-export--expression
                       (if (consp clause) (car clause)
                         (tuned-theorem-export--fail clause "not a clause"))
                       variables)))
      (cond ((and (eq (car clause) t) (cdr clause))
             (tuned-theorem-export--progn (cdr clause) variables))
            ((null (cdr clause))
             (tuned-theorem-export--either
              condition (tuned-theorem-export--cond (cdr clauses) variables)))
            (t
             (tuned-theorem-export--conditional
              condition
              (tuned-theorem-export--progn (cdr clause) variables)
              (tuned-theorem-export--cond (cdr clauses) variables)))))))

(defun tuned-theorem-export--binding (binding)
  "Return the BINDING of a `let' as (VARIABLE FORM)."
  (pcase binding
    ((and (pred symbolp) variable) (list variable nil))
    (`(,variable) (list variable nil))
    (`(,variable ,form) (list variable form))
    (_ (tuned-theorem-export--fail binding "not a binding"))))

(defun tuned-theorem-export--let (bindings body variables &optional live)
  "Translate a `let' of BINDINGS around BODY where VARIABLES are bound.
See `tuned-theorem-export--live' for LIVE."
  (let* ((bindings (mapcar #'tuned-theorem-export--binding bindings))
         (symbols (mapcar #'car bindings))
         (names (mapcar #'tuned-theorem-export--variable symbols))
         ;; Every value is computed outside the new bindings.  Lean binds one
         ;; after the other: when a value assigns, or uses a name bound before
         ;; it, all go through fresh names.
         (step (lambda (binding name)
                 (tuned-theorem-export--step (cadr binding) variables name)))
         (steps (seq-mapn step bindings names))
         (clash (or (seq-some (lambda (binding)
                                (tuned-theorem-export--assigned
                                 (cadr binding) variables))
                              bindings)
                    (seq-some
                     (lambda (i)
                       (seq-some
                        (lambda (name)
                          (string-search name (string-join (nth i steps) " ")))
                        (take i names)))
                     (number-sequence 0 (1- (length names))))))
         (fresh (mapcar (lambda (name) (concat (substring name 0 -1) "'»"))
                        names))
         (inner (let ((tuned-theorem-export--pushed
                       (append
                        (mapcar #'car
                                (seq-filter
                                 (lambda (binding)
                                   (and (null (cadr binding))
                                        (tuned-theorem-export--only-pushed-p
                                         (car binding) body)))
                                 bindings))
                        (seq-difference tuned-theorem-export--pushed
                                        symbols))))
                  (tuned-theorem-export--progn
                   body (append symbols variables) live))))
    (unless (= (length names) (length (delete-dups (copy-sequence names))))
      (tuned-theorem-export--fail bindings "a variable bound twice"))
    (when (seq-intersection symbols live)
      (tuned-theorem-export--fail
       bindings "a variable that hides one that is assigned"))
    (if (null bindings)
        inner
      (when clash
        (setq steps (append (seq-mapn step bindings fresh)
                            (seq-mapn (lambda (name fresh)
                                        (list (format "let %s := %s"
                                                      name fresh)))
                                      names fresh))))
      (apply #'tuned-theorem-export--do
             (append (apply #'append steps)
                     (list (tuned-theorem-export--tail inner)))))))

(defun tuned-theorem-export--identity-p (form)
  "Return non-nil when FORM is a literal that `eq' compares like `equal'.
That is a symbol, or an integer small enough for every Emacs, so also a
character."
  (or (memq form '(nil t)) (keywordp form)
      (and (integerp form) (< (abs form) (ash 1 28)))
      (and (eq (car-safe form) 'quote) (symbolp (cadr form)))))

(defun tuned-theorem-export--primitive (entry form arguments)
  "Return the call FORM of the primitive ENTRY with the terms ARGUMENTS."
  (pcase-let* ((`(,function ,name ,arity ,least ,list-name) entry)
               (count (length (cdr form))))
    (unless (pcase arity
              ('many (>= count least))
              (`(,least . ,most) (<= least count most))
              (_ (= count arity)))
      (tuned-theorem-export--fail form "wrong number of arguments"))
    (when (consp arity)
      (setq arguments (append arguments
                              (make-list (- (cdr arity) count)
                                         tuned-theorem-export--nil))))
    (when (and (eq function 'eq)
               (not (seq-some #'tuned-theorem-export--identity-p
                              (cdr form))))
      (tuned-theorem-export--fail
       form "`eq' needs a literal symbol or character on one side; use `equal'"))
    (if (or (not (eq arity 'many)) (and name (= count 2)))
        (tuned-theorem-export--call (concat "Prim." name) arguments)
      (tuned-theorem-export--call (concat "Prim." list-name) arguments t))))

(defun tuned-theorem-export--application (form arguments)
  "Return the call FORM of a function of lisp/ with the terms ARGUMENTS."
  (let ((definition (gethash (car form) tuned-theorem-export--functions)))
    (when (eq definition 'twice)
      (tuned-theorem-export--fail form "a function defined twice in lisp/"))
    (pcase-let* ((`(,required . ,optional)
                  (tuned-theorem-export--parameters (cadr definition)))
                 (count (length (cdr form)))
                 (most (+ (length required) (length optional))))
      (unless (<= (length required) count most)
        (tuned-theorem-export--fail form "wrong number of arguments"))
      (unless (memq (car form) tuned-theorem-export--called)
        (push (car form) tuned-theorem-export--called))
      (tuned-theorem-export--call
       (tuned-theorem-export--name (car form))
       (append arguments
               (make-list (- most count) tuned-theorem-export--nil))))))

(defun tuned-theorem-export--repeated (translate)
  "Return what TRANSLATE does, for code inside a loop or a callback.
It cannot call the function that is being defined, and the lists it can reach
from outside are read more than once."
  (let ((called tuned-theorem-export--called)
        (tuned-theorem-export--pushed nil))
    (setq tuned-theorem-export--called nil)
    (prog1 (funcall translate)
      (when (memq (cdr tuned-theorem-export--where)
                  tuned-theorem-export--called)
        (tuned-theorem-export--fail
         (cdr tuned-theorem-export--where)
         "a function that calls itself inside a loop"))
      (setq tuned-theorem-export--called
            (seq-union called tuned-theorem-export--called)))))

(defun tuned-theorem-export--callback (function variables)
  "Translate FUNCTION, the first argument of a mapper, to a Lean function.
VARIABLES are bound around it.  It is a literal: a `lambda' of one argument or
the quoted name of a function."
  (pcase function
    ((or `(function (lambda ,parameters . ,body))
         `(lambda ,parameters . ,body))
     (unless (and (= (length parameters) 1)
                  (not (memq (car parameters) '(&optional &rest))))
       (tuned-theorem-export--fail
        function "a function that does not take one argument"))
     (when (tuned-theorem-export--assigned
            `(let ((,(car parameters) nil)) ,@body) variables)
       (tuned-theorem-export--fail
        function "a function that assigns a variable outside of it"))
     (format "(fun %s =>\n  %s)"
             (tuned-theorem-export--variable (car parameters))
             (tuned-theorem-export--indent
              (tuned-theorem-export--branch
               (tuned-theorem-export--repeated
                (lambda ()
                  (tuned-theorem-export--progn
                   (tuned-theorem-export--body body)
                   (cons (car parameters) variables)))))
              2)))
    (`(,(or 'function 'quote) ,(and name (pred symbolp)))
     (tuned-theorem-export--callback `(lambda (x) (,name x)) variables))
    (_ (tuned-theorem-export--fail
        function "a function that is not written out here"))))

(defun tuned-theorem-export--mapper (form arguments variables)
  "Return FORM, a call of a mapper, with its sequence the term in ARGUMENTS.
VARIABLES are bound around it."
  (unless (= (length form) 3)
    (tuned-theorem-export--fail form "wrong number of arguments"))
  (tuned-theorem-export--call
   (concat "Prim." (cdr (assq (car form) tuned-theorem-export--mappers)))
   (list (cons 'value
               (tuned-theorem-export--callback (nth 1 form) variables))
         (car arguments))))

(defun tuned-theorem-export--function-call (form arguments)
  "Return the call FORM with the terms ARGUMENTS, or nil for no known function."
  (let ((primitive (assq (car form) tuned-theorem-export--primitives)))
    (cond (primitive
           (tuned-theorem-export--primitive primitive form arguments))
          ((and (symbolp (car form))
                (gethash (car form) tuned-theorem-export--functions))
           (tuned-theorem-export--application form arguments)))))

(defun tuned-theorem-export--expandable-p (form)
  "Return non-nil when FORM is a call of a macro."
  (and (symbolp (car form)) (macrop (car form))
       (not (special-form-p (car form)))))

;; ============================================================
;; Assignments
;; ============================================================
;; Lean has no variables that change.  A form that assigns local variables
;; returns, beside its value, what they are now, and the rest goes on with new
;; bindings of the same names.  What a form is asked to return in this way is
;; called LIVE below: a list of variables, sorted by name.

(defvar tuned-theorem-export--loops nil
  "The Lean definitions of the loops found so far, the last one first.")

(defvar tuned-theorem-export--loop-count 0
  "How many loops the definition has so far.")

(defvar tuned-theorem-export--definition nil
  "The Lean name of the definition being translated.")

(defun tuned-theorem-export--only-pushed-p (variable body)
  "Return non-nil when VARIABLE, nil at first, is only built up in BODY.
That is by `push', and it is read once, by an `nreverse' outside of any loop.
Then nothing else has the conses that `nreverse' changes, and nothing looks at
VARIABLE afterwards, so it does what `reverse' does."
  (let ((count 0))
    (letrec
        ((every (lambda (forms loop)
                  (let ((ok t))
                    (while (and ok (consp forms))
                      (setq ok (funcall walk (pop forms) loop)))
                    (and ok (not (and forms (eq forms variable)))))))
         (walk (lambda (form loop)
                 (pcase form
                   ((pred atom) (or (null form) (not (eq form variable))))
                   (`(quote . ,_) t)
                   (`(push ,item ,(pred (eq variable)))
                    (funcall walk item loop))
                   (`(nreverse ,(pred (eq variable)))
                    (and (not loop) (= 1 (setq count (1+ count)))))
                   (`(,(or 'dolist 'dotimes) ,spec . ,forms)
                    (and (funcall every spec loop) (funcall every forms t)))
                   (`(,(or 'while 'lambda 'function) . ,forms)
                    (funcall every forms t))
                   (_ (funcall every form loop))))))
      (and (funcall every body nil) (= count 1)))))

(defun tuned-theorem-export--assigned (form variables)
  "Return those of VARIABLES that FORM assigns, sorted by name."
  (let (found)
    (letrec
        ((every (lambda (forms hidden)
                  (dolist (form forms) (funcall walk form hidden))))
         (walk
          (lambda (form hidden)
            (pcase form
              ((or (pred atom) `(quote . ,_)) nil)
              (`(setq . ,pairs)
               (while pairs
                 (let ((variable (pop pairs)))
                   (unless (or (memq variable hidden)
                               (not (memq variable variables)))
                     (cl-pushnew variable found)))
                 (funcall walk (pop pairs) hidden)))
              (`(let ,bindings . ,body)
               (dolist (binding bindings)
                 (funcall walk (car-safe (cdr-safe binding)) hidden))
               (funcall every body
                        (append (mapcar (lambda (binding)
                                          (or (car-safe binding) binding))
                                        bindings)
                                hidden)))
              (`(let* ,bindings . ,body)
               (dolist (binding bindings)
                 (funcall walk (car-safe (cdr-safe binding)) hidden)
                 (push (or (car-safe binding) binding) hidden))
               (funcall every body hidden))
              (`(cond . ,clauses)
               (dolist (clause clauses)
                 (when (proper-list-p clause) (funcall every clause hidden))))
              (`(function (lambda ,parameters . ,body))
               (funcall every body (append parameters hidden)))
              (`(function . ,_) nil)
              (`(dolist (,variable ,list . ,result) . ,body)
               (funcall walk list hidden)
               (funcall every result hidden)
               (funcall every body (cons variable hidden)))
              (`(dotimes (,variable ,count . ,result) . ,body)
               (funcall walk count hidden)
               (funcall every result (cons variable hidden))
               (funcall every body (cons variable hidden)))
              ((guard (and (not (tuned-theorem-export--known-p form))
                           (tuned-theorem-export--expandable-p form)))
               (funcall walk (macroexpand-1 form) hidden))
              ((pred proper-list-p) (funcall every (cdr form) hidden))))))
      (funcall walk form nil))
    (sort found #'string<)))

(defun tuned-theorem-export--known-p (form)
  "Return non-nil when FORM calls a function of the model or of lisp/."
  (and (symbolp (car form))
       (or (assq (car form) tuned-theorem-export--primitives)
           (assq (car form) tuned-theorem-export--mappers)
           (gethash (car form) tuned-theorem-export--functions))))

(defun tuned-theorem-export--threaded-p (form variables)
  "Return non-nil when `tuned-theorem-export--threaded' is for FORM.
It assigns some of VARIABLES, or it is a loop or a `prog1'."
  (or (memq (car-safe form) '(setq while dolist dotimes prog1))
      (tuned-theorem-export--assigned form variables)))

(defun tuned-theorem-export--tuple (value live)
  "Return the Lean text of VALUE together with the variables LIVE."
  (if live
      (format "(%s)" (string-join
                      (cons value (mapcar #'tuned-theorem-export--name live))
                      ", "))
    value))

(defun tuned-theorem-export--return (value live)
  "Return the term that yields the text VALUE and the variables LIVE."
  (if live
      (cons 'res (concat "pure " (tuned-theorem-export--tuple value live)))
    (cons 'value value)))

(defun tuned-theorem-export--live (form variables live)
  "Translate FORM where VARIABLES are bound, to return LIVE as well.
LIVE lists variables: the term yields a tuple of the value of FORM and of what
these are after it.  When LIVE is nil it yields the value alone."
  (cond ((null live) (tuned-theorem-export--expression form variables))
        ((tuned-theorem-export--threaded-p form variables)
         (tuned-theorem-export--threaded form variables live))
        (t
         (let ((term (tuned-theorem-export--expression form variables)))
           (if (eq (car term) 'value)
               (tuned-theorem-export--return (cdr term) live)
             (tuned-theorem-export--do
              (tuned-theorem-export--bind "«value'»" term)
              (tuned-theorem-export--res
               (tuned-theorem-export--return "«value'»" live))))))))

(defun tuned-theorem-export--step (form variables name)
  "Return the items of a block that bind the Lean NAME to the value of FORM.
They bind again those of VARIABLES that FORM assigns.  NAME is \"_\" for a
value that is not used."
  (let ((assigned (tuned-theorem-export--assigned form variables)))
    (pcase form
      (`(pop ,(and variable (pred (lambda (v) (memq v variables)))))
       (let ((list (tuned-theorem-export--name variable)))
         (append (unless (equal name "_")
                   (list (format "let %s ← Prim.carSafe %s" name list)))
                 (list (format "let %s ← Prim.cdr %s" list list)))))
      (`(setq ,variable ,value)
       (unless (memq variable variables)
         (tuned-theorem-export--fail
          form "an assignment to a variable that is not local"))
       (let ((target (tuned-theorem-export--name variable)))
         (append
          (if (memq variable (tuned-theorem-export--assigned value variables))
              (append (tuned-theorem-export--step value variables "«value'»")
                      (list (format "let %s := «value'»" target)))
            (tuned-theorem-export--step value variables target))
          (unless (equal name "_")
            (list (format "let %s := %s" name target))))))
      (`(setq ,variable ,value . ,(and more (pred consp)))
       (append (tuned-theorem-export--step `(setq ,variable ,value)
                                           variables "_")
               (tuned-theorem-export--step `(setq ,@more) variables name)))
      ((and (guard (equal name "_"))
            (or `(while . ,_) `(,(or 'dolist 'dotimes) (,_ ,_) . ,_)))
       (tuned-theorem-export--loop-items form variables))
      ((guard assigned)
       (list (tuned-theorem-export--bind
              (tuned-theorem-export--tuple name assigned)
              (tuned-theorem-export--threaded form variables assigned))))
      (_
       (let ((term (tuned-theorem-export--expression form variables)))
         (unless (and (eq (car term) 'value) (equal name "_"))
           (list (tuned-theorem-export--bind name term))))))))

(defun tuned-theorem-export--steps (forms variables)
  "Return the items of a block that evaluate FORMS for what they assign."
  (mapcan (lambda (form)
            (tuned-theorem-export--step form variables "_"))
          forms))

(defun tuned-theorem-export--threaded (form variables live)
  "Translate FORM, which assigns some of VARIABLES or is a loop.
See `tuned-theorem-export--live' for LIVE."
  (let ((again (lambda (form)
                 (tuned-theorem-export--live form variables live)))
        (finish (lambda (items term)
                  (apply #'tuned-theorem-export--do
                         (append items
                                 (list (tuned-theorem-export--tail term)))))))
    (pcase form
      ('(setq) (funcall again nil))
      (`(setq . ,_)
       (funcall finish (tuned-theorem-export--step form variables "«value'»")
                (tuned-theorem-export--return "«value'»" live)))
      (`(progn . ,forms) (tuned-theorem-export--progn forms variables live))
      (`(prog1 ,first . ,rest)
       (funcall finish
                (append (tuned-theorem-export--step first variables "«value'»")
                        (tuned-theorem-export--steps rest variables))
                (tuned-theorem-export--return "«value'»" live)))
      (`(if ,condition ,then . ,else)
       (let ((then (funcall again then))
             (else (tuned-theorem-export--progn else variables live)))
         (if (tuned-theorem-export--assigned condition variables)
             (funcall finish
                      (tuned-theorem-export--step condition variables
                                                  "«test'»")
                      (tuned-theorem-export--conditional
                       '(value . "«test'»") then else))
           (tuned-theorem-export--conditional
            (tuned-theorem-export--expression condition variables)
            then else))))
      (`(when ,condition . ,then)
       (funcall again `(if ,condition (progn ,@then))))
      (`(unless ,condition . ,else)
       (funcall again `(if ,condition nil ,@else)))
      ('(cond) (funcall again nil))
      (`(cond (,condition) . ,clauses)
       (funcall again `(or ,condition (cond ,@clauses))))
      (`(cond (t . ,body) . ,_) (funcall again `(progn ,@body)))
      (`(cond (,condition . ,body) . ,clauses)
       (funcall again `(if ,condition (progn ,@body) (cond ,@clauses))))
      ((or '(and) '(or)) (funcall again (eq (car form) 'and)))
      (`(,(or 'and 'or) ,last) (funcall again last))
      (`(and ,first . ,rest) (funcall again `(if ,first (and ,@rest))))
      (`(or ,first . ,rest)
       (funcall finish (tuned-theorem-export--step first variables "«or'»")
                (tuned-theorem-export--conditional
                 '(value . "«or'»")
                 (tuned-theorem-export--return "«or'»" live)
                 (funcall again `(or ,@rest)))))
      (`(let ,bindings . ,body)
       (tuned-theorem-export--let bindings body variables live))
      (`(let* () . ,body) (tuned-theorem-export--progn body variables live))
      (`(let* (,first . ,rest) . ,body)
       (tuned-theorem-export--let
        (list first) (if rest `((let* ,rest ,@body)) body) variables live))
      (`(while . ,_)
       (funcall finish (tuned-theorem-export--loop-items form variables)
                (tuned-theorem-export--return "Val.nil" live)))
      (`(dolist (,_ ,_ . ,result) . ,_)
       (funcall finish (tuned-theorem-export--loop-items form variables)
                (tuned-theorem-export--progn result variables live)))
      (`(dotimes (,variable ,_ . ,result) . ,_)
       (funcall finish (tuned-theorem-export--loop-items form variables)
                (if (null result)
                    (tuned-theorem-export--return "Val.nil" live)
                  (when (memq variable live)
                    (tuned-theorem-export--fail
                     form "a variable that hides one that is assigned"))
                  ;; The variable ends as the number of rounds.
                  (tuned-theorem-export--do
                   (format "let %s := Val.int (max 0 «count'»)"
                           (tuned-theorem-export--variable variable))
                   (tuned-theorem-export--tail
                    (tuned-theorem-export--progn
                     result (cons variable variables) live))))))
      ((guard (tuned-theorem-export--known-p form))
       ;; The arguments in order, each as it is when its turn comes.
       (let* ((mapper (assq (car form) tuned-theorem-export--mappers))
              (items nil)
              (index 0)
              (terms
               (mapcar
                (lambda (argument)
                  (if (and (atom argument) (not (memq argument variables)))
                      (tuned-theorem-export--expression argument variables)
                    (let ((name (format "«%d'»" (setq index (1+ index)))))
                      (setq items
                            (append items (tuned-theorem-export--step
                                           argument variables name)))
                      (cons 'value name))))
                (nthcdr (if mapper 2 1) form)))
              (call (if mapper
                        (tuned-theorem-export--mapper form terms variables)
                      (tuned-theorem-export--function-call form terms))))
         (if (null live)
             (funcall finish items call)
           (funcall finish
                    (append items
                            (list (tuned-theorem-export--bind "«value'»" call)))
                    (tuned-theorem-export--return "«value'»" live)))))
      ((guard (tuned-theorem-export--expandable-p form))
       (funcall again (macroexpand-1 form)))
      (_ (tuned-theorem-export--fail
          form "an assignment where the subset has none")))))

;; ============================================================
;; Loops
;; ============================================================
;; A loop becomes a definition of its own, a function of the variables that it
;; reads and of those that it assigns.  It returns nil and the latter.

(defun tuned-theorem-export--loop (variables assigned translate)
  "Define a loop and return the items that run it.
ASSIGNED are those of VARIABLES that it assigns.  TRANSLATE is called with the
Lean text that calls the loop, up to the variables it assigns, and returns a
list (TEXT ENDING ARGUMENTS): the definition after its type, what follows it,
and the arguments of the first call that are not variables."
  (setq tuned-theorem-export--loop-count (1+ tuned-theorem-export--loop-count))
  (let* ((name (format "%s.loop%d" tuned-theorem-export--definition
                       tuned-theorem-export--loop-count))
         (mark "\0")                     ; for the variables that it reads
         (parts (tuned-theorem-export--repeated
                 (lambda () (funcall translate (concat name mark)))))
         (names (mapcar #'tuned-theorem-export--name assigned))
         (free (seq-filter (lambda (variable)
                             (string-search variable (car parts)))
                           (seq-difference
                            (mapcar #'tuned-theorem-export--name
                                    (delete-dups (copy-sequence variables)))
                            names)))
         (words (mapconcat (lambda (variable) (concat " " variable)) free "")))
    (push (concat "def " name
                  (and free (format "\n    (%s : Val)" (string-join free " ")))
                  " :\n    "
                  (string-replace mark words (car parts))
                  (nth 1 parts) "\n")
          tuned-theorem-export--loops)
    (list (format "let %s ← %s%s%s%s"
                  (tuned-theorem-export--tuple "_" assigned)
                  name words (nth 2 parts)
                  (mapconcat (lambda (name) (concat " " name)) names "")))))

(defun tuned-theorem-export--loop-type (assigned)
  "Return the Lean type of the result of a loop that assigns ASSIGNED."
  (if assigned
      (format "Res (Val%s)" (mapconcat (lambda (_) " × Val") assigned ""))
    "Res Val"))

(defun tuned-theorem-export--arrows (assigned)
  "Return the Lean types of the variables ASSIGNED, as arguments."
  (mapconcat (lambda (_) "Val → ") assigned ""))

(defun tuned-theorem-export--body-assigned (variable body variables)
  "Return those of VARIABLES that BODY assigns, but for VARIABLE.
VARIABLE is the one that the loop binds for BODY."
  (tuned-theorem-export--assigned `(let ((,variable nil)) ,@body) variables))

(defun tuned-theorem-export--loop-items (form variables)
  "Return the items of a block that run the loop FORM, but for its result.
VARIABLES are bound around it."
  (pcase form
    (`(while ,condition . ,body)
     (tuned-theorem-export--while condition body variables))
    (`(dolist (,variable ,list . ,_) . ,body)
     (append (tuned-theorem-export--step list variables "«list'»")
             (tuned-theorem-export--dolist variable body variables)))
    (`(dotimes (,variable ,count . ,_) . ,body)
     (append (tuned-theorem-export--step count variables "«count'»")
             (list "let «count'» ← Prim.toInt «count'»")
             (tuned-theorem-export--dotimes variable body variables)))))

(defun tuned-theorem-export--while (condition body variables)
  "Return the items that run a `while' of CONDITION and BODY.
VARIABLES are bound around the loop.  Whether it ends is for a proof to say."
  (let* ((assigned (tuned-theorem-export--assigned `(progn ,condition ,@body)
                                                   variables))
         (names (mapconcat (lambda (variable)
                             (concat " " (tuned-theorem-export--name variable)))
                           assigned "")))
    (tuned-theorem-export--loop
     variables assigned
     (lambda (call)
       (let* ((tests (and (tuned-theorem-export--assigned condition variables)
                          (tuned-theorem-export--step condition variables
                                                      "«test'»")))
              (round (apply #'tuned-theorem-export--do
                            (append (tuned-theorem-export--steps body variables)
                                    (list (concat call names)))))
              (block
               (apply #'tuned-theorem-export--do
                      (append
                       tests
                       (list
                        (tuned-theorem-export--tail
                         (tuned-theorem-export--conditional
                          (if tests '(value . "«test'»")
                            (tuned-theorem-export--expression
                             condition variables))
                          round
                          (tuned-theorem-export--return
                           "Val.nil" assigned))))))))
         (list (concat (and assigned
                            (format "(%s : Val) → " (string-trim-left names)))
                       (tuned-theorem-export--loop-type assigned)
                       " := fun" names " =>\n  "
                       (tuned-theorem-export--indent (cdr block) 2))
               "\npartial_fixpoint"
               ""))))))

(defun tuned-theorem-export--dolist (variable body variables)
  "Return the items that run BODY for each VARIABLE of the list «list'».
VARIABLES are bound around the loop.  It goes down the list, so Lean sees that
it ends."
  (let* ((assigned (tuned-theorem-export--body-assigned
                    variable body variables))
         (names (mapcar #'tuned-theorem-export--name assigned))
         (hole (mapconcat (lambda (_) ", _") names "")))
    (tuned-theorem-export--loop
     variables assigned
     (lambda (call)
       (list (format "Val → %s%s
  | .cons %s «tail'»%s =>
      %s
  | .nil%s => pure %s
  | «tail'»%s => wrong \"listp\" «tail'»"
                     (tuned-theorem-export--arrows assigned)
                     (tuned-theorem-export--loop-type assigned)
                     (tuned-theorem-export--variable variable)
                     (mapconcat (lambda (name) (concat ", " name)) names "")
                     (tuned-theorem-export--indent
                      (cdr (apply #'tuned-theorem-export--do
                                  (append
                                   (tuned-theorem-export--steps
                                    body (cons variable variables))
                                   (list (string-join
                                          (cons (concat call " «tail'»") names)
                                          " ")))))
                      6)
                     (mapconcat (lambda (name) (concat ", " name)) names "")
                     (tuned-theorem-export--tuple "Val.nil" assigned)
                     hole)
             "" " «list'»")))))

(defun tuned-theorem-export--dotimes (variable body variables)
  "Return the items that run BODY with VARIABLE from 0 below «count'».
VARIABLES are bound around the loop."
  (let* ((assigned (tuned-theorem-export--body-assigned
                    variable body variables))
         (names (mapcar #'tuned-theorem-export--name assigned))
         (comma (mapconcat (lambda (name) (concat ", " name)) names "")))
    (tuned-theorem-export--loop
     variables assigned
     (lambda (call)
       (list (format "Nat → Int → %s%s
  | 0, _%s => pure %s
  | «left'» + 1, «index'»%s =>
      %s"
                     (tuned-theorem-export--arrows assigned)
                     (tuned-theorem-export--loop-type assigned)
                     comma
                     (tuned-theorem-export--tuple "Val.nil" assigned)
                     comma
                     (tuned-theorem-export--indent
                      (cdr (apply #'tuned-theorem-export--do
                                  (format "let %s := Val.int «index'»"
                                          (tuned-theorem-export--variable
                                           variable))
                                  (append
                                   (tuned-theorem-export--steps
                                    body (cons variable variables))
                                   (list (string-join
                                          (cons (concat
                                                 call " «left'» («index'» + 1)")
                                                names)
                                          " ")))))
                      6))
             "" " «count'».toNat 0")))))

;; ============================================================
;; The dispatch
;; ============================================================

(defun tuned-theorem-export--expression (form variables)
  "Return the translation of FORM where VARIABLES are bound."
  (if (not (consp form))
      (tuned-theorem-export--atom form variables)
    (unless (proper-list-p form)
      (tuned-theorem-export--fail form "not a proper form"))
    (let ((translate (lambda (form)
                       (tuned-theorem-export--expression form variables)))
          (body (lambda (forms)
                  (tuned-theorem-export--progn forms variables))))
      (pcase form
        ((guard (tuned-theorem-export--threaded-p form variables))
         (tuned-theorem-export--threaded form variables nil))
        (`(nreverse ,(and list (pred symbolp)))
         (unless (memq list tuned-theorem-export--pushed)
           (tuned-theorem-export--fail
            form "`nreverse' of a list that is not just built here by `push'"))
         (cons 'res (concat "Prim.reverse "
                            (tuned-theorem-export--name list))))
        (`(quote ,value)
         (cons 'value (tuned-theorem-export--literal value)))
        (`(if ,condition ,then . ,else)
         (tuned-theorem-export--conditional
          (funcall translate condition) (funcall translate then)
          (funcall body else)))
        (`(when ,condition . ,then)
         (tuned-theorem-export--conditional
          (funcall translate condition) (funcall body then)
          tuned-theorem-export--nil))
        (`(unless ,condition . ,else)
         (tuned-theorem-export--conditional
          (funcall translate condition) tuned-theorem-export--nil
          (funcall body else)))
        (`(cond . ,clauses) (tuned-theorem-export--cond clauses variables))
        ('(and) '(value . "Val.t"))
        (`(and ,last) (funcall translate last))
        (`(and ,first . ,rest)
         (tuned-theorem-export--conditional
          (funcall translate first)
          (funcall translate (cons 'and rest))
          tuned-theorem-export--nil))
        ('(or) tuned-theorem-export--nil)
        (`(or ,last) (funcall translate last))
        (`(or ,first . ,rest)
         (tuned-theorem-export--either (funcall translate first)
                                       (funcall translate (cons 'or rest))))
        (`(progn . ,forms) (funcall body forms))
        (`(let ,bindings . ,forms)
         (tuned-theorem-export--let bindings forms variables))
        (`(let* () . ,forms) (funcall body forms))
        (`(let* (,first . ,rest) . ,forms)
         (tuned-theorem-export--let
          (list first) (if rest `((let* ,rest ,@forms)) forms) variables))
        ((guard (assq (car form) tuned-theorem-export--mappers))
         (tuned-theorem-export--mapper
          form (mapcar translate (nthcdr 2 form)) variables))
        ((guard (tuned-theorem-export--known-p form))
         (tuned-theorem-export--function-call
          form (mapcar translate (cdr form))))
        ;; One step at a time, not `macroexpand-all': that also applies the
        ;; compiler macros, which turn functions of the subset into others.
        ((guard (tuned-theorem-export--expandable-p form))
         (funcall translate (macroexpand-1 form)))
        (_ (tuned-theorem-export--fail form "not in the subset"))))))

;; ============================================================
;; Definitions
;; ============================================================
(defun tuned-theorem-export--define (name variables body &optional function)
  "Translate BODY, a list of forms over VARIABLES, to the Lean definition NAME.
Return (TEXT . CALLED), with the definitions of its loops before it and the
functions of lisp/ that it calls.  It joins the simp set, unless it is the
FUNCTION that it calls: then it is a `partial_fixpoint', which needs no
termination proof and promises none."
  (let* ((names (mapcar #'tuned-theorem-export--variable variables))
         (tuned-theorem-export--called nil)
         (tuned-theorem-export--pushed nil)
         (tuned-theorem-export--loops nil)
         (tuned-theorem-export--loop-count 0)
         (tuned-theorem-export--definition name)
         (text (tuned-theorem-export--res
                (tuned-theorem-export--progn body variables)))
         (recursive (and function
                         (memq function tuned-theorem-export--called))))
    (cons
     (concat (mapconcat (lambda (loop) (concat loop "\n"))
                        (reverse tuned-theorem-export--loops) "")
             (if recursive "" "@[elisp] ")
             "def " name
             (and names (format "\n    (%s : Val)" (string-join names " ")))
             " : Res Val :=\n  "
             (tuned-theorem-export--indent text 2)
             (if recursive "\npartial_fixpoint\n" "\n"))
     (reverse tuned-theorem-export--called))))

(defun tuned-theorem-export--function (name)
  "Return the Lean definition of the function NAME and what it calls.
The value is (TEXT . CALLED)."
  (pcase-let* ((`(,file ,parameters . ,body)
                (gethash name tuned-theorem-export--functions))
               (tuned-theorem-export--where (cons file name))
               (`(,required . ,optional)
                (tuned-theorem-export--parameters parameters)))
    (when (or (assq name tuned-theorem-export--primitives)
              (special-form-p name))
      (tuned-theorem-export--fail name "a primitive that lisp/ redefines"))
    (tuned-theorem-export--define
     (tuned-theorem-export--name name) (append required optional)
     (tuned-theorem-export--body body) name)))

(defun tuned-theorem-export--sort (sort)
  "Return (TYPE . FORMAT) of SORT: its Lean type and the term for its value."
  (pcase sort
    ('int '("Int" . "(Val.int %s)"))
    ('nat '("Nat" . "(Val.int ↑%s)"))
    ('bool '("Bool" . "(ofBool %s)"))
    ('string '("String" . "(Val.str %s)"))
    ('val '("Val" . "%s"))
    (`(list val) '("List Val" . "(ofList %s)"))
    (`(list ,element)
     (pcase-let ((`(,type . ,format) (tuned-theorem-export--sort element)))
       (cons (format "List %s" (if (string-search " " type)
                                   (format "(%s)" type)
                                 type))
             (format "(ofList (%%s.map fun (x : %s) => %s))"
                     type (format format "x")))))))

(defun tuned-theorem-export--theorem (theorem)
  "Return the Lean definitions of THEOREM and what they call.
The value is (TEXT . CALLED)."
  (let* ((tuned-theorem-export--where
          (cons (plist-get theorem :file) (plist-get theorem :name)))
         (name (tuned-theorem-export--name (plist-get theorem :name)))
         (variables (plist-get theorem :variables))
         (names (mapcar #'car variables))
         (given (plist-get theorem :given))
         (condition (unless (eq given t)
                      (tuned-theorem-export--define
                       (concat name ".given") names (list given))))
         (claim (tuned-theorem-export--define
                 (concat name ".claim") names
                 (list (plist-get theorem :claim))))
         (terms (mapconcat
                 (lambda (variable)
                   (concat " "
                           (format (cdr (tuned-theorem-export--sort
                                         (cadr variable)))
                                   (tuned-theorem-export--name
                                    (car variable)))))
                 variables "")))
    (cons
     (concat
      (format "/-! `%s` -/\n\n" (plist-get theorem :name))
      (and condition (concat (car condition) "\n"))
      (car claim)
      (format "\n@[elisp] def %s.Statement : Prop :=\n" name)
      (and variables
           (format "  ∀ %s,\n"
                   (mapconcat
                    (lambda (variable)
                      (format "(%s : %s)"
                              (tuned-theorem-export--name (car variable))
                              (car (tuned-theorem-export--sort
                                    (cadr variable)))))
                    variables " ")))
      (unless (eq given t)
        (format "    Assumed (%s.given%s) →\n" name terms))
      (format "    Holds (%s.claim%s)\n" name terms))
     (seq-union (cdr condition) (cdr claim)))))

;; ============================================================
;; Files
;; ============================================================
(defconst tuned-theorem-export--header
  "-- Generated by lean/theorem-export.el from lisp/; do not edit.\n"
  "The first line of every generated file.")

(defun tuned-theorem-export--module (file)
  "Return the name of the generated module of the Lisp FILE."
  (mapconcat #'capitalize
             (split-string (string-remove-prefix "tuned-" (file-name-base file))
                           "-" t)
             ""))

(defun tuned-theorem-export--entry (name arity)
  "Return the line of the table for the Lean function NAME of ARITY values."
  (let ((variables (mapconcat (lambda (i) (format "x%d" i))
                              (number-sequence 1 arity) ", ")))
    (format "  (%s, fun\n    | [%s] => some (%s%s)\n    | _ => none)"
            (tuned-theorem-export--string (string-replace
                                           "«" "" (string-replace "»" "" name)))
            variables name
            (if (= arity 0) ""
              (concat " " (string-replace "," "" variables))))))

(defun tuned-theorem-export--files (directory)
  "Return the generated files for the Lisp files in DIRECTORY.
The value is an alist of (NAME . CONTENTS)."
  (tuned-theorem-export--index directory)
  (let ((theorems (seq-filter (lambda (theorem) (plist-get theorem :by))
                              (tuned-theorem-read-directory directory)))
        (visited (make-hash-table :test #'eq))
        ;; Alists from the name of a module.
        modules imports entries)
    (letrec
        ((add (lambda (file text called)
                "Add TEXT, which uses the functions CALLED, for FILE."
                (let ((module (tuned-theorem-export--module file)))
                  (dolist (function called)
                    (let ((other (tuned-theorem-export--module
                                  (car (gethash
                                        function
                                        tuned-theorem-export--functions)))))
                      (unless (equal other module)
                        (cl-pushnew other (alist-get module imports nil nil
                                                     #'equal)
                                    :test #'equal))))
                  (push text (alist-get module modules nil nil #'equal)))))
         (visit
          (lambda (name path)
            "Define the function NAME, reached through PATH, after its callees."
            (cond ((memq name (cdr path))
                   (error "Functions that call each other are not in the \
subset: %S" (reverse (cons name path))))
                  ((or (eq name (car path)) (gethash name visited)))
                  (t
                   (pcase-let* ((`(,text . ,called)
                                 (tuned-theorem-export--function name))
                                (`(,file ,parameters . ,_)
                                 (gethash name
                                          tuned-theorem-export--functions)))
                     (dolist (function called)
                       (funcall visit function (cons name path)))
                     (puthash name t visited)
                     (funcall add file text called)
                     (push (tuned-theorem-export--entry
                            (tuned-theorem-export--name name)
                            (length (remq '&optional parameters)))
                           entries)))))))
      (dolist (theorem theorems)
        (pcase-let ((`(,text . ,called)
                     (tuned-theorem-export--theorem theorem))
                    (name (tuned-theorem-export--name
                           (plist-get theorem :name)))
                    (arity (length (plist-get theorem :variables))))
          (dolist (function called)
            (funcall visit function nil))
          (when (eq (plist-get theorem :by) 'auto)
            (setq text (format "%s\ntheorem _root_.Tuned.Theorems.%s :
    %s.Statement := by
  elisp_auto\n" text name name)))
          (funcall add (plist-get theorem :file) text called)
          (unless (eq (plist-get theorem :given) t)
            (push (tuned-theorem-export--entry (concat name ".given") arity)
                  entries))
          (push (tuned-theorem-export--entry (concat name ".claim") arity)
                entries))))
    (setq modules (sort modules (lambda (a b) (string< (car a) (car b)))))
    (append
     (mapcar
      (lambda (module)
        (cons (concat (car module) ".lean")
              (concat tuned-theorem-export--header
                      "import Tuned.Elisp.Lemmas\n"
                      (mapconcat (lambda (name)
                                   (format "import Tuned.Generated.%s\n" name))
                                 (sort (alist-get (car module) imports nil nil
                                                  #'equal)
                                       #'string<)
                                 "")
                      "\nset_option linter.unusedVariables false\n"
                      "\nnamespace Tuned.Generated\n\nopen Tuned.Elisp\n\n"
                      (string-join (reverse (cdr module)) "\n")
                      "\nend Tuned.Generated\n")))
      modules)
     (let ((all (mapconcat (lambda (module)
                             (format "import Tuned.Generated.%s\n"
                                     (car module)))
                           modules "")))
       (list
        (cons "Table.lean"
              (concat tuned-theorem-export--header
                      "import Tuned.Elisp.Prim\n" all "
/-! The generated definitions by name, for the test that runs them and the
Lisp on the same arguments. -/

namespace Tuned.Generated

open Tuned.Elisp

def table : List (String × (List Val → Option (Res Val))) := [
" (string-join (reverse entries) ",\n") "]

end Tuned.Generated\n"))
        (cons "Check.lean"
              (concat tuned-theorem-export--header all
                      (mapconcat
                       (lambda (module) (format "import %s\n" module))
                       (sort (delete-dups
                              (delq nil
                                    (mapcar (lambda (theorem)
                                              (car-safe
                                               (cdr-safe
                                                (plist-get theorem :by))))
                                            theorems)))
                             #'string<)
                       "")
                      "
/-! Every theorem of lisp/ that names a proof has one, of its own statement. -/
"
                      (mapconcat
                       (lambda (theorem)
                         (let ((name (tuned-theorem-export--name
                                      (plist-get theorem :name))))
                           (format "
example : Tuned.Generated.%s.Statement :=
  Tuned.Theorems.%s\n" name name)))
                       theorems "")))
        ;; For verify-axioms.sh.
        (cons "theorems.txt"
              (mapconcat (lambda (theorem)
                           (format "Tuned.Theorems.%s\n"
                                   (tuned-theorem-export--name
                                    (plist-get theorem :name))))
                         theorems "")))))))

;; ============================================================
;; Commands
;; ============================================================
(defun tuned-theorem-export--lisp-dir ()
  "Return the directory of the Lisp that is exported."
  (file-name-directory (locate-library "tuned-theorem.el" t)))

(defun tuned-theorem-export--generated-dir ()
  "Return the directory of the generated files."
  (expand-file-name "Tuned/Generated/" tuned-theorem-export--lean-dir))

(defun tuned-theorem-export--stale (files directory)
  "Return the names of what differs between FILES and DIRECTORY."
  (append
   (seq-keep (lambda (file)
               (let ((name (expand-file-name (car file) directory)))
                 (unless (and (file-exists-p name)
                              (equal (cdr file)
                                     (with-temp-buffer
                                       (let ((coding-system-for-read 'utf-8))
                                         (insert-file-contents name))
                                       (buffer-string))))
                   (car file))))
             files)
   (and (file-directory-p directory)
        (seq-remove (lambda (name) (assoc name files))
                    (directory-files directory nil "\\`[^.#]")))))

(defun tuned-theorem-export ()
  "Write the generated Lean files, only those that changed."
  (let* ((directory (tuned-theorem-export--generated-dir))
         (files (tuned-theorem-export--files (tuned-theorem-export--lisp-dir)))
         (stale (tuned-theorem-export--stale files directory))
         (coding-system-for-write 'utf-8-unix))
    (make-directory directory t)
    (dolist (name stale)
      (let ((path (expand-file-name name directory))
            (contents (cdr (assoc name files))))
        (if contents
            (write-region contents nil path nil 'silent)
          (delete-file path))
        (message "%s %s" (if contents "wrote" "deleted") name)))
    (unless stale
      (message "nothing to export"))))

(defun tuned-theorem-export-check ()
  "Fail when the generated files are not what the Lisp exports to."
  (let ((stale (tuned-theorem-export--stale
                (tuned-theorem-export--files (tuned-theorem-export--lisp-dir))
                (tuned-theorem-export--generated-dir))))
    (when stale
      (error "Stale in lean/Tuned/Generated: %s.  Run: emacs -Q --batch \
-L lisp -l lean/theorem-export.el -f tuned-theorem-export"
             (string-join stale ", ")))
    (message "generated files ok")))

;; ============================================================
;; Report
;; ============================================================
(defconst tuned-theorem-export--axioms
  '("propext" "Classical.choice" "Quot.sound")
  "The axioms of Lean a proof may use, as in verify-axioms.sh.")

(defun tuned-theorem-export--run-lake (&rest arguments)
  "Run lake with ARGUMENTS and return (STATUS . OUTPUT)."
  (let ((default-directory tuned-theorem-export--lean-dir)
        (coding-system-for-read 'utf-8))
    (with-temp-buffer
      (cons (apply #'call-process "lake" nil t nil arguments)
            (buffer-string)))))

(defun tuned-theorem-export--proof-module (theorem)
  "Return the Lean module with the proof of THEOREM."
  (pcase (plist-get theorem :by)
    (`(lean ,module) module)
    (_ (concat "Tuned.Generated."
               (tuned-theorem-export--module (plist-get theorem :file))))))

(defun tuned-theorem-export--proved-p (theorem)
  "Ask Lean whether THEOREM is proved, by the whitelisted axioms only."
  (let* ((module (tuned-theorem-export--proof-module theorem))
         (generated (tuned-theorem-export--module (plist-get theorem :file)))
         (name (tuned-theorem-export--name (plist-get theorem :name)))
         (file (make-temp-file "tuned-theorem-" nil ".lean"))
         (coding-system-for-write 'utf-8-unix))
    (unwind-protect
        (and (eq 0 (car (tuned-theorem-export--run-lake "build" module)))
             (progn
               (with-temp-file file
                 (insert (format "import Tuned.Generated.%s
import %s
set_option format.width 10000
example : Tuned.Generated.%s.Statement := Tuned.Theorems.%s
#print axioms Tuned.Theorems.%s\n" generated module name name name)))
               (pcase-let ((`(,status . ,output)
                            (tuned-theorem-export--run-lake
                             "env" "lean" file)))
                 (and (eq status 0)
                      (or (string-search "does not depend on any axioms"
                                         output)
                          (and (string-match "depends on axioms: \\[\\(.*\\)\\]"
                                             output)
                               (null (seq-difference
                                      (split-string (match-string 1 output)
                                                    ", " t)
                                      tuned-theorem-export--axioms))))))))
      (delete-file file))))

(defun tuned-theorem-report ()
  "Print a line for each theorem of lisp/: proved, tested or unproved.
Only what Lean has just checked is called proved.  Fail when a theorem names
a proof and is not proved, or when the generated files are stale: then Lean
would speak of other Lisp than this."
  (tuned-theorem-export-check)
  (let ((failed nil))
    (dolist (theorem (tuned-theorem-read-directory
                      (tuned-theorem-export--lisp-dir)))
      (let ((status (cond ((null (plist-get theorem :by)) "tested")
                          ((tuned-theorem-export--proved-p theorem) "proved")
                          (t (setq failed t) "unproved"))))
        (princ (format "%-8s  %-50s  lisp/%s:%d\n" status
                       (plist-get theorem :name)
                       (file-name-nondirectory (plist-get theorem :file))
                       (plist-get theorem :line)))))
    (when failed
      (kill-emacs 1))))

(provide 'theorem-export)
;;; theorem-export.el ends here
