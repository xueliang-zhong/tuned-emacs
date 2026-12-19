;;; lean-elc-oracle.el --- Emacs side of the lean-elc differential oracle -*- lexical-binding: t; -*-

;;; Commentary:
;; Reconstructs byte-code functions and input values from .elcj graph files,
;; runs them in real Emacs, and prints one canonical JSON outcome per line.
;;
;; Usage:
;;   emacs --batch -l emacs/lean-elc-oracle.el -- run PROGRAM.elcj CASES.json
;;
;; Cases file format:
;;   {"format":"lean-elc-cases","version":1,"objects":[...],
;;    "cases":[{"function":"foo","args":[<val>...]}, ...]}

;;; Code:

(require 'cl-lib)

(defvar lean-elc-inhibit-export-main t)
(let ((dir (file-name-directory (or load-file-name buffer-file-name default-directory))))
  (add-to-list 'load-path dir))
(require 'lean-elc-export)

(defun lean-elc-oracle--hex-bytes (hex)
  (let* ((n (/ (length hex) 2))
         (bytes nil))
    (cl-loop for i below n do
             (push (string-to-number (substring hex (* 2 i) (+ 2 (* 2 i))) 16) bytes))
    (nreverse bytes)))

(defun lean-elc-oracle--unibyte-string (bytes)
  (apply #'unibyte-string bytes))

(defun lean-elc-oracle--decode-string (hex multibyte)
  (let* ((bytes (lean-elc-oracle--hex-bytes hex))
         (s (lean-elc-oracle--unibyte-string bytes)))
    (if multibyte
        (decode-coding-string s 'utf-8)
      s)))

(defun lean-elc-oracle--val-ref (vals v)
  (let ((tag (nth 0 v)))
    (cond
     ((equal tag "s") (intern (nth 1 v)))
     ((equal tag "i") (string-to-number (nth 1 v)))
     ((equal tag "f") (string-to-number (nth 1 v)))
     ((equal tag "r") (aref vals (nth 1 v)))
     (t (error "bad value in cases: %S" v)))))

(defun lean-elc-oracle--make-objects (objs-json)
  "Allocate placeholders for OBJS-JSON and return (VALS . FILLERS)."
  (let* ((n (length objs-json))
         (objs (vconcat objs-json))
         (vals (make-vector n nil))
         (fillers nil))
    ;; pass 1: allocate placeholders
    (dotimes (i n)
      (let* ((obj (aref objs i))
             (kind (nth 0 obj)))
        (cond
         ((equal kind "cons")
          (aset vals i (cons nil nil)))
         ((equal kind "str")
          (aset vals i (lean-elc-oracle--decode-string
                        (nth 1 obj) (eq (nth 2 obj) t))))
         ((equal kind "vec")
          (aset vals i (make-vector (length (nth 1 obj)) nil)))
         ((equal kind "record")
          (aset vals i (make-record 'record (length (nth 1 obj)) nil)))
         ((equal kind "hash")
          (aset vals i (make-hash-table :test (intern (nth 1 obj)))))
         ((equal kind "bcfn")
          (let* ((args (nth 1 obj))
                 (bytes (lean-elc-oracle--unibyte-string
                         (lean-elc-oracle--hex-bytes (nth 2 obj))))
                 (consts-json (nth 3 obj))
                 (depth (nth 4 obj))
                 (cvec (make-vector (length consts-json) nil))
                 (fn (make-byte-code args bytes cvec depth)))
            (aset vals i fn)
            (push (list i cvec consts-json) fillers)))
         ((equal kind "opaque")
          (aset vals i (intern (format "#<opaque:%s>" (nth 1 obj)))))
         (t (error "bad object kind %S" kind)))))
    (setq fillers (nreverse fillers))
    ;; pass 2: fill children
    (dotimes (i n)
      (let* ((obj (aref objs i))
             (kind (nth 0 obj)))
        (cond
         ((equal kind "cons")
          (setcar (aref vals i) (lean-elc-oracle--val-ref vals (nth 1 obj)))
          (setcdr (aref vals i) (lean-elc-oracle--val-ref vals (nth 2 obj))))
         ((equal kind "vec")
          (let* ((elems (nth 1 obj))
                 (vec (aref vals i)))
            (cl-loop for e in elems for j from 0 do
                     (aset vec j (lean-elc-oracle--val-ref vals e)))))
         ((equal kind "record")
          (let* ((elems (nth 1 obj))
                 (vec (aref vals i)))
            (cl-loop for e in elems for j from 0 do
                     (aset vec j (lean-elc-oracle--val-ref vals e)))))
         ((equal kind "hash")
          (let ((ht (aref vals i)))
            (dolist (pair (nth 2 obj))
              (puthash (lean-elc-oracle--val-ref vals (nth 0 pair))
                       (lean-elc-oracle--val-ref vals (nth 1 pair))
                       ht))))
         (t nil))))
    ;; pass 3: fill byte-code constant vectors
    (dolist (f fillers)
      (let* ((i (nth 0 f))
             (cvec (nth 1 f))
             (consts-json (nth 2 f)))
        (cl-loop for c in consts-json for j from 0 do
                 (aset cvec j (lean-elc-oracle--val-ref vals c)))))
    vals))

(defun lean-elc-oracle--reconstruct-program (root)
  "Return hash-table mapping function name to reconstructed function."
  (let* ((objs-json (gethash "objects" root))
         (vals (lean-elc-oracle--make-objects objs-json))
         (table (make-hash-table :test 'equal)))
    (dolist (f (gethash "functions" root))
      (let* ((name (gethash "name" f))
             (args (gethash "args" f))
             (bytes (lean-elc-oracle--unibyte-string
                     (lean-elc-oracle--hex-bytes (gethash "bytes" f))))
             (consts-json (gethash "consts" f))
             (depth (gethash "maxdepth" f))
             (cvec (make-vector (length consts-json) nil)))
        (cl-loop for c in consts-json for j from 0 do
                 (aset cvec j (lean-elc-oracle--val-ref vals c)))
        (let ((fn (make-byte-code args bytes cvec depth)))
          (puthash name fn table)
          (fset (intern name) fn))))
    table))

(defun lean-elc-oracle--cases-values (root)
  "Return list of (FUNCTION-NAME . ARGS-LIST) for a cases document."
  (let* ((vals (lean-elc-oracle--make-objects (gethash "objects" root)))
         (cases nil))
    (dolist (c (gethash "cases" root))
      (let* ((fname (gethash "function" c))
             (args-json (gethash "args" c))
             (args (mapcar (lambda (v) (lean-elc-oracle--val-ref vals v))
                           args-json)))
        (push (cons fname args) cases)))
    (nreverse cases)))

(defun lean-elc-oracle--outcome-json (kind roots)
  "Serialize an outcome of KIND with ROOTS as JSON using graph sharing."
  (lean-elc--reset-graph)
  (let ((encoded (mapcar #'lean-elc--encode-val roots))
        (objs (lean-elc--objects-json)))
    (cl-case (intern kind)
      (ret
       (format "{\"kind\":\"ret\",\"value\":%s,\"objects\":%s}"
               (car encoded) objs))
      (signal
       (format "{\"kind\":\"signal\",\"sym\":%s,\"data\":%s,\"objects\":%s}"
               (nth 0 encoded) (nth 1 encoded) objs))
      (throw
       (format "{\"kind\":\"throw\",\"tag\":%s,\"val\":%s,\"objects\":%s}"
               (nth 0 encoded) (nth 1 encoded) objs)))))

(defun lean-elc-oracle--run-one (fn args)
  (condition-case err
      (let ((v (apply fn args)))
        (lean-elc-oracle--outcome-json "ret" (list v)))
    (error
     (if (and (eq (car err) 'no-catch) (= (length err) 3))
         (lean-elc-oracle--outcome-json "throw" (list (nth 1 err) (nth 2 err)))
       (lean-elc-oracle--outcome-json "signal" (list (car err) (cdr err)))))))

(defun lean-elc-oracle-run-file (program-elcj cases-file &optional output)
  "Run all cases in CASES-FILE against PROGRAM-ELCJ, write JSON lines."
  (let* ((prog-root (lean-elc--parse-elcj-file program-elcj))
         (funcs (lean-elc-oracle--reconstruct-program prog-root))
         (cases-root (lean-elc--parse-elcj-file cases-file))
         (cases (lean-elc-oracle--cases-values cases-root))
         (lines nil))
    (dolist (c cases)
      (let* ((fname (car c))
             (args (cdr c))
             (fn (gethash fname funcs)))
        (unless fn (error "No such exported function: %s" fname))
        (push (lean-elc-oracle--run-one fn args) lines)))
    (let ((text (concat (mapconcat #'identity (nreverse lines) "\n") "\n")))
      (if output
          (with-temp-file output
            (set-buffer-multibyte nil)
            (insert text))
        (princ text)))))

(defun lean-elc-oracle-main ()
  (let* ((args (cdr (member "--" command-line-args))))
    (unless (and (equal (car args) "run") (= (length args) 4))
      (error "Usage: lean-elc-oracle.el -- run PROGRAM.elcj CASES.json [OUTPUT]"))
    (lean-elc-oracle-run-file (nth 1 args) (nth 2 args) (nth 3 args))))

(when (and noninteractive (member "--" command-line-args))
  (lean-elc-oracle-main))

(provide 'lean-elc-oracle)
;;; lean-elc-oracle.el ends here
