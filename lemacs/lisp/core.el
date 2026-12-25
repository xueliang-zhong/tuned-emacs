;;; core.el --- What is needed to expand and evaluate forms  -*- lexical-binding: t; no-byte-compile: t -*-

;; Loaded at every start, before there are macros: only special forms and functions here.
;; Everything else is in lib.el, where a definition is compiled when it is first used.

;;; Code:

(fset 'defalias #'(lambda (symbol definition &optional docstring) (if (get symbol '%advice) (%defalias-advised symbol definition) (fset symbol definition)) symbol))

(fset '%defalias-value
      ;; NEW is another name of the variable OLD from here on; a value it had goes to OLD.
      #'(lambda (new old)
          (if (eq new old) (signal 'cyclic-variable-indirection (list old)))
          (if (if (boundp new) (not (boundp old)) nil) (set old (symbol-value new)))
          (%special old) (%alias new old) old))

;; `setq' makes S local to the buffer: the machine asks `%set-auto' because of the mark.
(defalias '%mark-auto #'(lambda (s) (%auto-flag s) (put s '%auto t)))

(defalias '%special-value #'(lambda (s v) (%special s) (if (boundp s) nil (set s v)) s))
(%special-value 'macroexpand-all-environment nil)
(%special-value 'case-fold-search t)
(%special-value 'load-in-progress nil)
(%special-value 'load-file-name nil)
(%special-value 'lexical-binding t)
(%special-value '%lib nil)
(%special-value '%lib-end 0)
(%special-value '%locals nil)
;; What files need to be compiled, by file: ((FILE FORM ...) ...), and the file whose code is
;; expanded now, or nil for the library.
(%special-value '%needs nil)
(%special-value '%needs-for nil)
(%special-value '%emacs-lisp nil)
;; Whether functions keep their source: nil in the library, `load' in a file, whose forms
;; are expanded before they run, and t in what `eval' gets.
(%special-value '%source nil)

;; Quoted lambdas, autoloads and definitions of lib.el that nobody used yet.
(defalias '%odd-call
  #'(lambda (f args)
      (let ((def (indirect-function f)))
        (cond ((eq (car-safe def) '%lazy) (if (symbolp f) (progn (%force f) (apply f args)) (apply (%lazy-function def) args)))
              ((eq (car-safe def) 'autoload) (load (nth 1 def) nil t)
               (if (eq def (indirect-function f)) (signal 'error (list (format "Autoloading file %s failed to define function %s" (nth 1 def) f))))
               (apply f args))
              ((eq (car-safe def) 'lambda) (apply (eval (list 'function def) t) args))
              ((eq (car-safe def) 'closure)
               (apply (eval (list 'function (cons 'lambda (cdr (cdr def)))) (nth 1 def)) args))
              (def (signal 'invalid-function (list f)))
              ;; Perhaps a file of Emacs has it.
              ((if %emacs-lisp (%missing f) nil) (apply f args))
              (t (signal 'void-function (list f)))))))

(defalias 'symbol-function
  #'(lambda (s)
      ;; What waits to be compiled is nothing for others to see.
      (if (eq (car-safe (%symbol-function s)) '%lazy) (%force s) nil)
      (%symbol-function s)))

(defalias '%force
  #'(lambda (f)
      (while (if (symbolp (%symbol-function f)) (%symbol-function f) nil) (setq f (%symbol-function f)))
      (let ((def (%symbol-function f)))
        (if (stringp (nth 1 def)) (%borrow f (nth 1 def) nil)
          (fset f (%lazy-function def))))))

;; What the definition (%lazy PLACE MACRO FILE) stands for.  PLACE is where a form begins in the text
;; of the library, or the form itself, from FILE.  The form gives its name a function; that name keeps
;; what it has now, because DEF may be the definition of another name.
(defalias '%lazy-function
  #'(lambda (def)
      (let ((form (if (consp (nth 1 def)) (nth 1 def) (car (%read %lib (nth 1 def))))) (data (match-data))
            (macroexpand-all-environment nil) (%locals nil) (case-fold-search t) (%needs-for (nth 3 def)))
        (let ((name (car (cdr form))) (old nil) (new nil))
          ;; In a compiled file it is (defalias 'NAME #[...]), still as the reader has it.
          (if (consp name) (progn (setq name (car (cdr name))) (setq form (car (%functions-read (list form))))))
          (setq old (%symbol-function name))
          (if (consp (nth 1 def)) (let ((load-file-name (nth 3 def))) (%eval-now form t 'load))
            (let ((%source nil)) (funcall (%compile (%mx form) t))))
          (setq new (%symbol-function name))
          (fset name old)
          (if (stringp (nth 3 def)) (put name '%file (nth 3 def)) nil)
          (set-match-data data)
          new))))

(defalias '%macro
  #'(lambda (s)
      ;; The function of the macro S, or nil.
      (if (symbolp s)
          (let ((env (assq s macroexpand-all-environment)))
            (if env (cdr env)
              (let ((def (indirect-function s)))
                (if (eq (car-safe def) '%lazy)
                    (if (nth 2 def) (progn (%force s) (%macro s)) nil)
                  (if (eq (car-safe def) 'autoload)
                      (if (nth 4 def) (progn (load (nth 1 def) nil t) (%macro s)) nil)
                    (if (eq (car-safe def) 'macro) (cdr def) nil)))))))))

(defalias 'macroexpand-1
  #'(lambda (form &optional env)
      (if (consp form)
          (let ((macroexpand-all-environment (if env (append env macroexpand-all-environment)
                                               macroexpand-all-environment)))
            (let ((m (%macro (car form))))
              (if m (apply m (cdr form)) form)))
        form)))

(defalias 'macroexpand
  #'(lambda (form &optional env)
      (let ((new (macroexpand-1 form env)))
        (while (not (eq new form)) (setq form new) (setq new (macroexpand-1 form env)))
        new)))

(defalias '%mx-list
  #'(lambda (l)
      (let ((r nil))
        (while (consp l) (setq r (cons (%mx (car l)) r)) (setq l (cdr l)))
        (nreverse r))))

(defalias '%mx-bindings
  #'(lambda (l)
      (let ((r nil))
        (while (consp l)
          (setq r (cons (if (consp (car l)) (cons (car (car l)) (%mx-list (cdr (car l)))) (car l)) r))
          (setq l (cdr l)))
        (nreverse r))))

(defalias '%mx-clauses
  #'(lambda (l keep)
      (let ((r nil))
        (while (consp l)
          (setq r (cons (if keep (if (consp (car l)) (cons (car (car l)) (%mx-list (cdr (car l)))) (car l))
                          (%mx-list (car l)))
                        r))
          (setq l (cdr l)))
        (nreverse r))))

(defalias '%mx-lambda
  #'(lambda (f)
      (let ((b (cdr (cdr f))) (doc nil) (inter nil) (e nil))
        (if (eq (car-safe (car b)) '%src) f
          ;; Keep a documentation string apart, and `interactive' as it is.
          (if (if (stringp (car b)) (cdr b) nil) (progn (setq doc (list (car b))) (setq b (cdr b))))
          (if (eq (car-safe (car b)) 'interactive) (progn (setq inter (list (car b))) (setq b (cdr b))))
          (setq e (%mx-list b))
          (cons 'lambda
                (cons (car (cdr f))
                      (append
                       ;; For the compiler: (%src BODY DOC INTERACTIVE EXPANDED-BODY).
                       (if %source
                           (list (list '%src (if (eq %source t) (if b b '(nil)) t) (car doc) (car inter) (if e e '(nil))))
                         nil)
                       doc inter e)))))))

(%special-value '%let-autos nil)

(defalias '%mx-let
  #'(lambda (f)
      ;; Note a binding of a variable that `setq' would make local to the buffer:
      ;; within it, `setq' changes the binding.
      (let ((l (car (cdr f))) (autos nil))
        (while (consp l)
          (let ((s (if (consp (car l)) (car (car l)) (car l)))) (if %needs-for (if %needs (if (special-variable-p s) nil (%need s t)) nil) nil) (setq s (%real s)) (if (get s '%auto) (setq autos (cons s autos))))
          (setq l (cdr l)))
        (cons (car f)
              (cons (append (%mx-bindings (car (cdr f)))
                            (if autos (list (list '%let-autos (list '%note-autos (list 'quote autos)))) nil))
                    (%mx-list (cdr (cdr f))))))))

(%special-value '%cm-table
                (list 'quote #'(lambda (f) f)
                      'function #'(lambda (f)
                                    (if (eq (car-safe (car (cdr f))) 'lambda)
                                        (list 'function (%mx-lambda (car (cdr f))))
                                      (if (assq (car (cdr f)) %locals) (cdr (assq (car (cdr f)) %locals)) f)))
                      'lambda #'(lambda (f) (list 'function (%mx-lambda f)))
                      'let '%mx-let
                      'let* '%mx-let
                      'cond #'(lambda (f) (cons 'cond (%mx-clauses (cdr f) nil)))
                      'condition-case
                      #'(lambda (f)
                          (cons 'condition-case
                                (cons (nth 1 f) (cons (%mx (nth 2 f)) (%mx-clauses (nthcdr 3 f) t)))))
                      'interactive #'(lambda (f) f)
                      'declare #'(lambda (f) f)))

(defalias '%mx
  #'(lambda (form)
      (if (consp form)
          (let ((h (car form)))
            (if (symbolp h)
                (let ((s (%plist-get %cm-table h)))
                  (if s (funcall s form)
                    (let ((m (%macro h)))
                      (if m
                          (let ((new (apply m (cdr form))))
                            (if (eq new form) (cons h (%mx-list (cdr form))) (%mx new)))
                        (if (if %needs-for (if %needs (if (%symbol-function h) nil (%need h nil)) nil) nil) (%mx form)
                          (cons h (%mx-list (cdr form))))))))
              (if (eq (car-safe h) 'lambda)
                  (cons (%mx-lambda h) (%mx-list (cdr form)))
                (%mx-list form))))
        form)))

(defalias 'macroexpand-all
  #'(lambda (form &optional env)
      (let ((macroexpand-all-environment (append env macroexpand-all-environment)) (%source nil)) (%mx form))))

(defalias 'eval
  #'(lambda (form &optional lexical)
      (cond ((symbolp form)
             (if (if (consp lexical) (assq form lexical) nil) (cdr (assq form lexical)) (symbol-value form)))
            ((not (consp form)) form)
            ((consp lexical)
             (let ((bs nil) (l lexical))
               (while l
                 (if (consp (car l))
                     (setq bs (cons (list (car (car l)) (list 'quote (cdr (car l)))) bs)))
                 (setq l (cdr l)))
               (funcall (let ((%source t)) (%compile (%mx (list 'let* bs form)) t)))))
            (t (%eval-top form lexical t)))))

;; Forms at top level: a `progn' is evaluated piece by piece, so that a macro defined in it
;; can be used by what follows.
(defalias '%eval-top
  #'(lambda (form lexical &optional source)
      (if (if (eq source 'load) (if lexical (if (%later form) t (%need-later form)) nil) nil) (car (cdr form)) (%eval-now form lexical source))))

;; A function in a file is only noted when the file is loaded, and compiled when it is first wanted:
;; most never are.  Whether FORM is one that can wait, which is then done.
(defalias '%later
  #'(lambda (form)
      (if (if (memq (car-safe form) '(defun defmacro defsubst cl-defun cl-defsubst cl-defmacro define-inline)) (symbolp (car (cdr form))) nil)
          (let ((name (car (cdr form))) (d (nthcdr 3 form)))
            (setq d (car-safe (if (stringp (car-safe d)) (cdr d) d)))
            (setq d (if (eq (car-safe d) 'declare) (cdr d) nil))
            (if (if (get name '%generic) t (if (get name '%advice) t (if (consp d) (if (assq 'gv-setter d) t (if (assq 'gv-expander d) t (assq 'compiler-macro d))) nil))) nil
              (if d (%declared name d) nil)
              (fset name (list '%lazy form (if (memq (car form) '(defmacro cl-defmacro)) t nil) load-file-name))
              t))
        nil)))

;; (eval-when-compile (require 'LIBRARY)) is for macros and variables, and compiled files do not even do
;; it.  Here it waits until the file calls a macro or binds a variable that LIBRARY defines.
(defalias '%need-later
  #'(lambda (form)
      (if (if (eq (car-safe form) 'eval-when-compile) (if load-file-name (cdr form) nil) nil)
          (let ((l (cdr form)) (ok t))
            (while l
              (if (if (eq (car-safe (car l)) 'require) (eq (car-safe (car (cdr (car l)))) 'quote) nil) nil (setq ok nil))
              (setq l (cdr l)))
            (if ok
                (let ((e (assoc load-file-name %needs)))
                  (if e (setcdr e (append (cdr e) (cdr form))) (setq %needs (cons (cons load-file-name (cdr form)) %needs)))
                  t)
              nil))
        nil)))

;; Whether FORM calls a function with constants only, as most forms of autoloads and compiled files do.
(defalias '%plain-call
  #'(lambda (form)
      (if (if (consp form) (if (symbolp (car form)) (if (car form) (functionp (car form)) nil) nil) nil)
          (let ((l (cdr form)))
            (while (if (consp l)
                       (let ((x (car l))) (if (consp x) (if (eq (car x) 'quote) (consp (cdr x)) nil) (if (symbolp x) (if (memq x '(nil t)) t (keywordp x)) t)))
                     nil)
              (setq l (cdr l)))
            (null l))
        nil)))
(defalias '%eval-now
  #'(lambda (form lexical &optional source)
      (if (%plain-call form)
          (let ((l (cdr form)) (r nil))
            (while l (setq r (cons (if (consp (car l)) (car (cdr (car l))) (car l)) r)) (setq l (cdr l)))
            (apply (car form) (nreverse r)))
      (let ((form (if (if (consp form) (symbolp (car form)) nil) (macroexpand form) form)))
        (if (eq (car-safe form) 'progn)
            (let ((l (cdr form)) (v nil))
              (while l (setq v (%eval-top (car l) lexical source)) (setq l (cdr l)))
              v)
          (if (consp form) (funcall (let ((%source source)) (%compile (%mx form) lexical))) (eval form lexical)))))))

;;; Backquote

(defalias '%bq-const
  #'(lambda (x)
      (if (if (consp x) (eq (car x) 'quote) nil) t
        (if (consp x) nil (if (symbolp x) (if (memq x '(nil t)) t (keywordp x)) t)))))
(defalias '%bq-value #'(lambda (x) (if (consp x) (car (cdr x)) x)))
(defalias '%bq-quote
  #'(lambda (x) (if (if (consp x) t (if (symbolp x) (if (memq x '(nil t)) nil (not (keywordp x))) nil)) (list 'quote x) x)))

(defalias '%bq
  #'(lambda (x depth)
      (cond
       ((vectorp x)
        (let ((l (%bq (append x nil) depth)))
          (if (%bq-const l) (vconcat (%bq-value l)) (list 'vconcat l))))
       ((not (consp x)) (%bq-quote x))
       ((if (%holds x '\, '\,@) nil (not (%holds x '\` '\`))) (list 'quote x))
       ((eq (car x) '\,)
        (if (= depth 1) (car (cdr x))
          (let ((e (%bq (cdr x) (- depth 1)))) (%bq-cons (list 'quote '\,) e))))
       ((eq (car x) '\`) (%bq-cons (list 'quote '\`) (%bq (cdr x) (+ depth 1))))
       ((if (eq (car-safe (car x)) '\,@) (= depth 1) nil)
        (let ((rest (%bq (cdr x) depth)) (e (car (cdr (car x)))))
          (if (null rest) e
            (if (eq (car-safe rest) 'append) (cons 'append (cons e (cdr rest))) (list 'append e rest)))))
       ((eq (car-safe (car x)) '\,@)
        (%bq-cons (%bq-cons (list 'quote '\,@) (%bq (cdr (car x)) (- depth 1))) (%bq (cdr x) depth)))
       (t (%bq-cons (%bq (car x) depth) (%bq (cdr x) depth))))))

(defalias '%bq-cons
  #'(lambda (a d)
      (cond ((if (%bq-const a) (%bq-const d) nil) (%bq-quote (cons (%bq-value a) (%bq-value d))))
            ((null d) (list 'list a))
            ((eq (car-safe d) 'list) (cons 'list (cons a (cdr d))))
            (t (list 'cons a d)))))

(fset '\` (cons 'macro #'(lambda (x) (%bq x 1))))

;;; Defining

(fset 'defmacro
      (cons 'macro
            #'(lambda (name args &rest body)
                (let ((def (list 'defalias (list 'quote name)
                                 (list 'cons ''macro (list 'function (cons 'lambda (cons args body))))))
                      (d (if (stringp (car body)) (car (cdr body)) (car body))))
                  (if (if (eq (car-safe d) 'declare) (cdr d) nil)
                      (list 'prog1 def (list '%declared (list 'quote name) (list 'quote (cdr d))))
                    def)))))

(fset 'defun
      (cons 'macro
            #'(lambda (name args &rest body)
                (let ((def (list 'defalias (list 'quote name) (list 'function (cons 'lambda (cons args body)))))
                      (d (if (stringp (car body)) (car (cdr body)) (car body))))
                  (if (if (eq (car-safe d) 'declare) (assq 'gv-setter (cdr d)) nil)
                      (list 'progn def (%gv-declare name args (car (cdr (assq 'gv-setter (cdr d))))) (list '%declared (list 'quote name) (list 'quote (cdr d))) (list 'quote name))
                    (if (if (eq (car-safe d) 'declare) (cdr d) nil)
                        (list 'prog1 def (list '%declared (list 'quote name) (list 'quote (cdr d))))
                      def))))))

(defalias '%start
  #'(lambda (args)
      (setq %lib (car args) %lib-end (car (cdr args)))
      (%index 0 %lib-end)
      (%startup (cdr (cdr args)))))

;; The value of the variable S of LIB, which nobody wanted before.
(defalias '%late-value
  #'(lambda (s)
      (let ((place (or (get s '%place) (if %emacs-lisp (%preloaded-file s t)))))
        (if (if place nil (%struct-tags s)) (symbol-value s)
        (if place nil (signal 'void-variable (list s)))
        (if (stringp place) (%borrow s place t)
        (let ((form (car (%read %lib place))) (data (match-data)) (%source nil) (case-fold-search t))
          (put s '%place nil)
          (let ((v (funcall (%compile (%mx (car (cdr (cdr form)))) t))))
            (set-match-data data)
            (set s v))))))))

;; Note where each definition of LIB is.  A definition starts in the first column.
(defalias '%index
  #'(lambda (from to)
      (let* ((lib %lib) (l (%definitions lib from to)) (case-fold-search nil))
        (while l
          (if (car (car l)) (fset (car (car l)) (cdr (car l)))
            (let ((form (car (%read lib (cdr (car l))))))
              (let ((v (car (cdr (cdr form)))) (name (car (cdr form))))
                ;; Most variables start with a constant, for which there is nothing to compile.
                (cond ((null (cdr (cdr form))) (%special name))
                      ((eq (car form) 'defalias) (fset (car (cdr name)) (car (cdr v))))
                      ((if (eq (car form) 'defvar-local) (not (consp v)) nil)
                       (%special-value name v) (%mark-auto name))
                      ((not (eq (car form) 'defvar)) (%eval-top form t))
                      ;; What has to be computed waits until somebody wants it: see `%late-value'.
                      ((if (consp v) (not (eq (car v) 'quote)) nil)
                       (if (boundp name) nil (%late name) (put name '%place (cdr (car l)))))
                      ((eq (car-safe v) 'quote) (%special-value name (car (cdr v))))
                      ((if (consp v) t (if (symbolp v) (not (memq v '(nil t))) nil)) (%eval-top form t))
                      (t (%special-value name v))))))
          (setq l (cdr l))))))

;;; core.el ends here
