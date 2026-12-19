;;; lean-elc-export.el --- export Emacs bytecode to canonical .elcj -*- lexical-binding: t; -*-

;;; Commentary:
;; Usage:
;;   emacs --batch -l emacs/lean-elc-export.el -- foo.el [-o out.elcj]
;;   emacs --batch -l emacs/lean-elc-export.el -- foo.elc -o out.elcj
;;   (lean-elc-export-file INPUT OUTPUT &optional SYMBOLS)
;;
;; The JSON format is a normalized graph:
;;   values: ["i", "int"] ["f", "float"] ["s", "symbol"] ["r", object-id]
;;   objects: ["cons", car, cdr] ["str", hex, multibyte]
;;            ["vec", [elems]] ["record", [elems]]
;;            ["hash", "eq"|"eql"|"equal", [[k v] ...]]
;;            ["bcfn", args-bits, hex, [consts], maxdepth]
;;            ["opaque", tag]
;; Object ids are shared by `eq` identity.  Symbols are preserved by name.

;;; Code:

(require 'cl-lib)
(require 'bytecomp)

(defvar lean-elc--obj-ids nil)
(defvar lean-elc--descrs nil)

(defun lean-elc--jstr (s)
  "Encode string S as a JSON string literal."
  (let ((out (list "\"")))
    (dotimes (i (length s))
      (let ((c (aref s i)))
        (push
         (cond
          ((eq c ?\") "\\\"")
          ((eq c ?\\) "\\\\")
          ((eq c ?\n) "\\n")
          ((eq c ?\r) "\\r")
          ((eq c ?\t) "\\t")
          ((< c 32) (format "\\u%04x" c))
          (t (char-to-string c)))
         out)))
    (push "\"" out)
    (apply #'concat (nreverse out))))

(defun lean-elc--hex (bytes)
  (mapconcat (lambda (b) (format "%02x" b)) bytes ""))

(defun lean-elc--string-bytes (s)
  "Return raw bytes of string S (UTF-8 for multibyte strings)."
  (if (multibyte-string-p s)
      (string-to-list (encode-coding-string s 'utf-8))
    (string-to-list s)))

(defun lean-elc--argdesc-bits (args)
  "Encode ARGSLOT (integer descriptor or list arglist) into descriptor bits."
  (if (integerp args)
      args
    (let ((mandatory 0)
          (nonrest 0)
          (rest 0)
          (rest-args args))
      (while (and rest-args (not (memq (car rest-args) '(&optional &rest))))
        (setq mandatory (1+ mandatory))
        (setq rest-args (cdr rest-args)))
      (setq nonrest mandatory)
      (when (eq (car rest-args) '&optional)
        (setq rest-args (cdr rest-args))
        (while (and rest-args (not (eq (car rest-args) '&rest)))
          (setq nonrest (1+ nonrest))
          (setq rest-args (cdr rest-args))))
      (when rest-args (setq rest 1))
      (logior mandatory (ash rest 7) (ash nonrest 8)))))

(defun lean-elc--obj-id (obj)
  "Assign/return object id for OBJ using an `eq' comparison alist."
  (let ((found (assq obj lean-elc--obj-ids)))
    (if found
        (cdr found)
      (let ((id (length lean-elc--obj-ids)))
        (push (cons obj id) lean-elc--obj-ids)
        id))))

(defun lean-elc--set-desc (id desc)
  (push (cons id desc) lean-elc--descrs))

(defun lean-elc--encode-val (v)
  (cond
   ((symbolp v)
    (format "[\"s\",%s]" (lean-elc--jstr (symbol-name v))))
   ((integerp v)
    (format "[\"i\",\"%s\"]" (number-to-string v)))
   ((floatp v)
    (format "[\"f\",%s]" (lean-elc--jstr (number-to-string v))))
   ((null v) "[\"s\",\"nil\"]")
   (t
    (let* ((id (lean-elc--obj-id v))
           (known (assq id lean-elc--descrs)))
      (unless known
        (let ((desc (lean-elc--encode-object v id)))
          ;; For cycles the descriptor is written after children; the id
          ;; reference remains valid because ids are assigned before recursion.
          (lean-elc--set-desc id desc)))
      (format "[\"r\",%d]" id)))))

(defun lean-elc--encode-obj-vals (seq)
  (mapconcat #'lean-elc--encode-val (append seq nil) ","))

(defun lean-elc--encode-object (obj id)
  (cond
   ((consp obj)
    (let ((carj (lean-elc--encode-val (car obj)))
          (cdrj (lean-elc--encode-val (cdr obj))))
      (format "[\"cons\",%s,%s]" carj cdrj)))
   ((stringp obj)
    (let ((bytes (lean-elc--string-bytes obj))
          (multi (if (multibyte-string-p obj) "true" "false")))
      (format "[\"str\",\"%s\",%s]" (lean-elc--hex bytes) multi)))
   ((and (fboundp 'recordp) (recordp obj))
    (format "[\"record\",[%s]]" (lean-elc--encode-obj-vals obj)))
   ((vectorp obj)
    (format "[\"vec\",[%s]]" (lean-elc--encode-obj-vals obj)))
   ((byte-code-function-p obj)
    (let* ((args (lean-elc--argdesc-bits (aref obj 0)))
           (bytes (lean-elc--hex (string-to-list (aref obj 1))))
           (consts (lean-elc--encode-obj-vals (aref obj 2)))
           (depth (aref obj 3)))
      (format "[\"bcfn\",%d,\"%s\",[%s],%d]" args bytes consts depth)))
   ((hash-table-p obj)
    (let ((test (symbol-name (hash-table-test obj)))
          (entries nil))
      (maphash (lambda (k v) (push (cons k v) entries)) obj)
      (setq entries (nreverse entries))
      (let ((es (mapconcat
                 (lambda (e)
                   (format "[%s,%s]"
                           (lean-elc--encode-val (car e))
                           (lean-elc--encode-val (cdr e))))
                 entries ",")))
        (format "[\"hash\",%s,[%s]]" (lean-elc--jstr test) es))))
   (t
    (format "[\"opaque\",%s]"
            (lean-elc--jstr (symbol-name (type-of obj)))))))

(defun lean-elc--reset-graph ()
  (setq lean-elc--obj-ids nil
        lean-elc--descrs nil))

(defun lean-elc--objects-json ()
  (let* ((count (length lean-elc--obj-ids))
         (arr (make-vector count "[\"opaque\",\"missing\"]")))
    (dolist (e lean-elc--descrs)
      (aset arr (car e) (cdr e)))
    (format "[%s]" (mapconcat #'identity (append arr nil) ","))))

(defun lean-elc--function-json (name f source-hash)
  (let* ((args (lean-elc--argdesc-bits (aref f 0)))
         (bytes (lean-elc--hex (string-to-list (aref f 1))))
         (consts (lean-elc--encode-obj-vals (aref f 2)))
         (depth (aref f 3)))
    (format "{\"name\":%s,\"args\":%d,\"bytes\":\"%s\",\"consts\":[%s],\"maxdepth\":%d,\"source_hash\":%s}"
            (lean-elc--jstr name)
            args
            bytes
            consts
            depth
            (if source-hash (lean-elc--jstr source-hash) "null"))))

(defun lean-elc--file-hash (path)
  (when (and path (file-exists-p path))
    (with-temp-buffer
      (set-buffer-multibyte nil)
      (insert-file-contents-literally path)
      (secure-hash 'sha256 (current-buffer)))))

(defun lean-elc--collect-symbols (elc-path)
  "Return byte-code function symbols defined in ELC-PATH, sorted by name."
  (let (syms)
    (mapatoms
     (lambda (sym)
       (when (and (fboundp sym)
                  (let ((f (symbol-function sym)))
                    (and (byte-code-function-p f)
                         (equal (file-truename (or (symbol-file sym 'defun) ""))
                                (file-truename elc-path)))))
         (push (symbol-name sym) syms))))
    (sort syms #'string<)))

(defun lean-elc-export-file (input output &optional symbols)
  "Compile/load INPUT and write its bytecode functions to OUTPUT as .elcj.
SYMBOLS, when non-nil, is a list of symbol names to export instead of
collecting every byte-code function defined by INPUT."
  (let* ((abs-input (expand-file-name input))
         (ext (file-name-extension abs-input))
         (source-hash (lean-elc--file-hash abs-input))
         (elc-path abs-input)
         (temp-elc nil)
         (funcs nil))
    (when (or (equal ext "el") (not (equal ext "elc")))
      (setq temp-elc (make-temp-file "lean-elc-" nil ".elc"))
      (let ((byte-compile-dest-file-function (lambda (_) temp-elc))
            (byte-compile-verbose nil)
            (byte-compile-warnings nil))
        (unless (byte-compile-file abs-input)
          (delete-file temp-elc)
          (error "Byte compilation failed for %s" abs-input)))
      (setq elc-path temp-elc))
    (load elc-path nil t)
    (let* ((names (or symbols (lean-elc--collect-symbols elc-path))))
      (lean-elc--reset-graph)
      (dolist (name names)
        (let* ((sym (intern name))
               (f (and (fboundp sym) (symbol-function sym))))
          (when (byte-code-function-p f)
            (push (cons name f) funcs))))
      (setq funcs (nreverse funcs))
      (let* ((fn-jsons
              (mapcar (lambda (nf)
                        (lean-elc--function-json (car nf) (cdr nf) source-hash))
                      funcs))
             (json (format "{\"format\":\"lean-elc\",\"version\":1,\"emacs_version\":%s,\"objects\":%s,\"functions\":[%s]}\n"
                           (lean-elc--jstr emacs-version)
                           (lean-elc--objects-json)
                           (mapconcat #'identity fn-jsons ","))))
        (make-directory (file-name-directory (expand-file-name output)) t)
        (with-temp-file output
          (set-buffer-multibyte nil)
          (insert json))
        (delete-file temp-elc)
        (list :output output :functions (mapcar #'car funcs))))))

(defun lean-elc--parse-elcj-file (path)
  (with-temp-buffer
    (set-buffer-multibyte nil)
    (insert-file-contents-literally path)
    (json-parse-string (buffer-string)
                       :object-type 'hash-table
                       :array-type 'list
                       :false-object :false
                       :null-object :null)))

(defun lean-elc--canonical-elcj (root)
  "Return a canonical representation of an .elcj graph, preserving sharing."
  (let* ((objs (vconcat (gethash "objects" root)))
         (seen (make-hash-table :test 'eql))
         (descs (make-hash-table :test 'eql))
         (next 0)
         (canon-val nil))
    (cl-labels
        ((enc-val (v)
           (let ((tag (car v)))
             (cond
              ((equal tag "s") (list "s" (cadr v)))
              ((equal tag "i") (list "i" (cadr v)))
              ((equal tag "f") (list "f" (cadr v)))
              ((equal tag "r")
               (let ((id (cadr v)))
                 (if (gethash id seen)
                     (list "r" (gethash id seen))
                   (let ((cid next))
                     (puthash id cid seen)
                     (setq next (1+ next))
                     (puthash cid (enc-obj (aref objs id)) descs)
                     (list "r" cid)))))
              (t (error "bad value in elcj: %S" v)))))
         (enc-obj (obj)
           (let ((kind (car obj)))
             (cond
              ((equal kind "cons")
               (list "cons" (enc-val (nth 1 obj)) (enc-val (nth 2 obj))))
              ((equal kind "str")
               (list "str" (nth 1 obj) (eq (nth 2 obj) t)))
              ((equal kind "vec")
               (cons "vec" (mapcar #'enc-val (nth 1 obj))))
              ((equal kind "record")
               (cons "record" (mapcar #'enc-val (nth 1 obj))))
              ((equal kind "hash")
               (cons "hash"
                     (cons (nth 1 obj)
                           (mapcar (lambda (e)
                                     (list (enc-val (car e)) (enc-val (cadr e))))
                                   (nth 2 obj)))))
              ((equal kind "bcfn")
               (let ((consts (mapcar #'enc-val (nth 3 obj))))
                 (list "bcfn" (nth 1 obj) (nth 2 obj) consts (nth 4 obj))))
              ((equal kind "opaque")
               (list "opaque" (nth 1 obj)))
              (t (error "bad object in elcj: %S" obj))))))
      (let* ((funcs (gethash "functions" root))
             (cfuns
              (mapcar
               (lambda (f)
                 (list (gethash "name" f)
                       (gethash "args" f)
                       (gethash "bytes" f)
                       (mapcar #'enc-val (mapcar (lambda (v) v) (gethash "consts" f)))
                       (gethash "maxdepth" f)
                       (gethash "source_hash" f)))
               funcs))
             (cobjs (mapcar (lambda (i) (gethash i descs))
                            (number-sequence 0 (1- next)))))
        (list cfuns cobjs)))))

(defun lean-elc-verify-elcj-files (orig lean)
  "Check that LEAN .elcj is graph-isomorphic to ORIG .elcj."
  (let* ((r1 (lean-elc--parse-elcj-file orig))
         (r2 (lean-elc--parse-elcj-file lean))
         (c1 (lean-elc--canonical-elcj r1))
         (c2 (lean-elc--canonical-elcj r2)))
    (unless (equal c1 c2)
      (error "round-trip mismatch\noriginal: %S\nlean: %S" c1 c2))
    t))

(defun lean-elc-export-main ()
  (let* ((args (cdr (member "--" command-line-args))))
    (cond
     ((equal (car args) "--verify")
      (unless (equal (length args) 3)
        (error "Usage: lean-elc-export.el -- --verify ORIG.elcj LEAN.elcj"))
      (lean-elc-verify-elcj-files (nth 1 args) (nth 2 args))
      (princ "round-trip ok\n"))
     (t
      (let ((input nil)
            (output nil)
            (symbols nil))
        (while args
          (let ((a (pop args)))
            (cond
             ((equal a "-o") (setq output (pop args)))
             ((equal a "--symbols")
              (setq symbols (split-string (pop args) "," t)))
             ((null input) (setq input a))
             (t (error "Unexpected argument %s" a)))))
        (unless input (error "Usage: lean-elc-export.el -- INPUT [-o OUTPUT]"))
        (let* ((base (file-name-nondirectory input))
               (stem (file-name-sans-extension base)))
          (unless output
            (setq output (expand-file-name
                          (concat "build/elcj/" stem ".elcj")
                          default-directory)))
          (let ((res (lean-elc-export-file input output symbols)))
            (princ (format "exported %d functions to %s\n"
                           (length (plist-get res :functions)) output)))))))))

(when (and noninteractive (member "--" command-line-args)
           (not (bound-and-true-p lean-elc-inhibit-export-main)))
  (lean-elc-export-main))

(provide 'lean-elc-export)
;;; lean-elc-export.el ends here
