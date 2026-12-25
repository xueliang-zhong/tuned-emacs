;;; preloaded.el --- Write tables/preloaded.txt  -*- lexical-binding: t -*-
;; emacs -Q --batch -l tests/preloaded.el >tables/preloaded.txt
;; What a bare Emacs has from its own Lisp files: for each file its functions, macros and variables.
;; The private ones, with two hyphens, stand after a bar.  Left out are files about windowing systems, and names with a value that Emacs computes at build time.
(defvar preloaded--seen nil)
;; Autoloads add to these: their values are in the table.
(defvar preloaded--grown '(auto-mode-alist interpreter-mode-alist))
(defvar preloaded--commands nil)
(defvar preloaded--variables nil)
(defun names (l)
  (let ((private (lambda (s) (string-search "--" (symbol-name s)))) (join (lambda (l) (mapconcat (lambda (s) (concat " " (symbol-name s))) l ""))))
    (setq l (seq-remove (lambda (s) (string-search " " (symbol-name s))) (nreverse l)))
    (concat (funcall join (seq-remove private l)) " |" (funcall join (seq-filter private l)))))
(let ((skip "\\`\\(?:term/\\(?:ns\\|common\\|x-\\|w32\\|pgtk\\)\\|language/\\|international/\\(?:characters\\|charprop\\|cp51932\\|eucjp\\|fontset\\|charscript\\|emoji\\)\\|image\\|composite\\|fringe\\|tool-bar\\|touch-screen\\|dnd\\|scroll-bar\\|leim/\\|loaddefs\\|ldefs\\|cus-load\\|finder-inf\\|theme-loaddefs\\|disp-table\\|startup\\|cus-start\\|tooltip\\|jka-cmpr-hook\\|epa-hook\\|international/\\(?:ucs-normalize\\|iso-transl\\)\\|emacs-lisp/\\(?:debug-early\\|byte-run\\|backquote\\|cl-preloaded\\|oclosure\\|cl-generic\\|nadvice\\|cconv\\)\\)"))
  (dolist (e (reverse load-history))
    (let ((f (car e)) (fs nil) (ms nil) (vs nil))
      (when (and (stringp f) (string-match "/lisp/\\(.*?\\)\\.el" f)
                 (progn (setq f (match-string 1 f)) (not (string-match-p skip f)))
                 (not (string-suffix-p "/preloaded" f)))
        (dolist (x (cdr e))
          (cond ((and (eq (car-safe x) 'defun) (symbolp (cdr x)) (fboundp (cdr x))) (if (macrop (cdr x)) (push (cdr x) ms) (push (cdr x) fs)))
                ((and (symbolp x) (boundp x) (not (memq x preloaded--grown))) (push x vs) (push x preloaded--variables))))
        (when (or fs ms vs)
          (push f preloaded--seen)
          (let ((cs (seq-filter (lambda (s) (and (commandp s) (not (string-match-p "[ ]\\|--" (symbol-name s))))) fs))) (if cs (push (cons f (reverse cs)) preloaded--commands)))
          (princ (format "%s\nF%s\nM%s\nV%s\n" f (names fs) (names ms) (names vs))))))))
;; Libraries that lemacs has in its own way, marked by +: a public name that it lacks is taken from Emacs.
(let ((bare (make-hash-table)))
  (mapatoms (lambda (s) (if (and (fboundp s) (not (autoloadp (symbol-function s)))) (puthash s t bare))))
  (dolist (lib '((cl-lib "emacs-lisp/cl-lib") (cl-seq "emacs-lisp/cl-seq") (cl-extra "emacs-lisp/cl-extra") (cl-macs "emacs-lisp/cl-macs") (subr-x "emacs-lisp/subr-x") (gv "emacs-lisp/gv") (easy-mmode "emacs-lisp/easy-mmode") (eieio "emacs-lisp/eieio")))
    (require (car lib) nil t) (push (nth 1 lib) preloaded--seen)
    (let ((fs nil) (ms nil) (vs nil))
      (dolist (e load-history)
        (when (and (stringp (car e)) (string-match-p (concat "/lisp/" (nth 1 lib) "\\.el") (car e)))
          (dolist (x (cdr e))
            (let ((s (if (consp x) (cdr x) x)))
              (cond ((or (not (symbolp s)) (gethash s bare) (string-match-p "--anon\\|--cmacro\\|--inliner\\|\\`class-parent\\'" (symbol-name s))))
                    ((and (eq (car-safe x) 'defun) (fboundp s)) (if (macrop s) (push s ms) (push s fs)))
                    ((and (symbolp x) x (boundp x)) (push x vs)))))))
      (when (or fs ms vs) (princ (format "+%s\nF%s\nM%s\nV%s\n" (nth 1 lib) (names fs) (names ms) (names vs)))))))
;; What Emacs loads when it is called.  Only macros have to be known before, in a file called loaddefs;
;; at the end of the table all have a line `:NAME (FILE INTERACTIVE TYPE)\='.
(defvar preloaded--autoloads nil)
(let ((ms nil))
  (mapatoms (lambda (s) (let ((d (symbol-function s)))
                          ;; The files of autoloads also give functions other names.
                          (when (and d (symbolp d) (not (string-match-p "--\\| \\|\\`\\(?:ns-\\|x-\\|w32\\)" (symbol-name s))) (let ((f (symbol-file s 'defun))) (or (null f) (string-search "loaddefs" f))))
                            (push (list s 'alias d (and (commandp s) t)) preloaded--autoloads))
                          (when (and (autoloadp d) (not (string-match-p "\\`\\(?:ns-\\|x-\\|w32\\)" (symbol-name s))))
                            (push (list s (nth 1 d) (and (nth 3 d) t) (nth 4 d)) preloaded--autoloads)
                            (if (memq (nth 4 d) '(t macro)) (push s ms))))))
  (setq preloaded--autoloads (sort preloaded--autoloads (lambda (a b) (string< (car a) (car b)))))
  ;; Some functions stand in loaddefs.el itself.
  (dolist (e load-history) (if (and (stringp (car e)) (string-match-p "/loaddefs\\.el" (car e))) (dolist (x (cdr e)) (if (and (eq (car-safe x) 'defun) (functionp (cdr x)) (not (autoloadp (symbol-function (cdr x)))) (not (symbolp (symbol-function (cdr x)))) (not (string-match-p "--\\| " (symbol-name (cdr x))))) (push (list (cdr x) 'body nil nil) preloaded--autoloads)))))
  (princ (format "loaddefs\nF%s |\nM%s |\nV |\n" (mapconcat (lambda (x) (if (and (not (eq (nth 1 x) 'alias)) (memq (nth 3 x) '(t macro))) "" (concat " " (symbol-name (car x))))) preloaded--autoloads "") (mapconcat (lambda (s) (concat " " (symbol-name s))) (sort ms #'string<) ""))))
;; Variables of the C part, in a file called C: names here, and after a line with = their values, where
;; those are plain and do not depend on the computer.
(let ((lisp (make-hash-table)) (all nil))
  ;; Variables of files that are left out above count too.
  (dolist (e load-history) (when (and (stringp (car e)) (member (file-name-sans-extension (file-relative-name (car e) lisp-directory)) preloaded--seen)) (dolist (x (cdr e)) (if (symbolp x) (puthash x t lisp)))))
  (mapatoms
   (lambda (s)
     (when (and (boundp s) (special-variable-p s) (not (keywordp s)) (not (gethash s lisp))
                (not (string-match-p "\\`\\(?:ns-\\|x-\\|w32\\|mac-\\|font\\|image\\|scroll-bar\\|tool-bar\\|treesit\\|xwidget\\|sqlite\\|cairo\\|profiler\\|dbus\\|haiku\\|comp-\\|native-comp\\|face-font\\|gc-\\|internal-\\|num\\|system-\\|user-\\|emacs-\\|load-\\|current-\\|build\\|print-\\|composition\\|charset\\)\\|--\\|-directory\\|-path\\|consed\\|copyright\\|suffixes\\|program-name\\|values\\'\\|help-\\(?:xref\\|back\\|clean\\|mode\\|forward\\)\\|eieio-\\|this-\\|last-\\|\\(?:after\\|before\\)-init-time\\|real-" (symbol-name s))))
       (let* ((v (default-value s)) (text (prin1-to-string v)))
         (if (and (or (atom v) (listp v)) (not (vectorp v)) (< (length text) 2000) (not (string-match-p "/var/\\|/Users\\|[#\n[:nonascii:]]\\|\"[~/][A-Za-z]" text))) (push (cons s text) all))))))
  (dolist (s preloaded--grown) (setq all (cons (cons s (let ((print-escape-newlines t)) (prin1-to-string (mapcar (lambda (e) (cons (substring-no-properties (car e)) (cdr e))) (symbol-value s))))) (assq-delete-all s all))))
  (setq all (sort all (lambda (a b) (string< (car a) (car b)))))
  (princ (format "C\nF |\nM |\nV%s |\n=\n" (mapconcat (lambda (x) (concat " " (symbol-name (car x)))) all "")))
  ;; Variables of the files above with plain values too: reading a definition takes longer.  Options have
  ;; their standard value and no function of their own that sets them.
  (dolist (s preloaded--variables)
    (let* ((standard (get s 'standard-value)) (v (default-value s)) (text (let ((print-escape-newlines t)) (prin1-to-string v))))
      (when (and (not (assq s all)) (memq (get s 'custom-set) '(nil set-default custom-set-minor-mode))
                 (if standard (condition-case nil (equal v (eval (car standard) t)) (error nil)) (or (null v) (not (string-match-p "-hook\\'\\|-functions\\'\\|-alist\\'\\|-list\\'" (symbol-name s)))))
                 (or (atom v) (listp v)) (not (vectorp v)) (< (length text) 400)
                 (not (string-match-p "-directory\\|-path\\|-file\\'\\|-prefix\\'\\|-transforms\\|-program\\|--" (symbol-name s)))
                 (not (string-match-p "[#[:nonascii:]]\\|\"[~/][A-Za-z]\\|/var/\\|/tmp\\|/Users\\|Applications" text)))
        (push (cons s text) all))))
  (dolist (x all) (princ (format "%s %s\n" (car x) (cdr x)))))
(dolist (x (seq-remove (lambda (x) (eq (nth 1 x) 'body)) preloaded--autoloads)) (princ (format ":%s %S\n" (car x) (cdr x))))
;; For M-x: which of the functions above are commands, a line `!FILE NAME...' for each file.
(dolist (e (nreverse preloaded--commands)) (princ (format "!%s%s\n" (car e) (mapconcat (lambda (s) (concat " " (symbol-name s))) (cdr e) ""))))
;; Which values of a variable in a file are safe, and which variables are never: a line `~NAME (PREDICATE RISKY)\='.
(let ((l nil))
  (mapatoms (lambda (s) (let* ((f (get s 'safe-local-variable)) (risky (and (get s 'risky-local-variable) t)) (text (and f (let ((print-escape-newlines t)) (prin1-to-string f)))))
                          (when (or risky (and f (not (string-match-p "#<\\|\n\\|[[:nonascii:]]" text)))) (push (format "~%s (%s %S)\n" s text risky) l)))))
  (dolist (x (delete-dups (sort l #'string<))) (princ x)))
;; How to indent the arguments of a function or macro: a line `>NAME INDENT\='.
(let ((l nil))
  (mapatoms (lambda (s) (let ((v (or (get s 'lisp-indent-function) (condition-case nil (function-get s 'lisp-indent-function 'macro) (error nil))))) (if (and v (or (integerp v) (symbolp v)) (not (string-search " " (symbol-name s)))) (push (format ">%s %S\n" s v) l)))))
  (dolist (x (delete-dups (sort l #'string<))) (princ x)))
;; Options among the variables of the C part: a line `*NAME (STANDARD TYPE)\='.
(let ((l nil))
  (mapatoms (lambda (s)
              (let ((standard (get s 'standard-value)) (type (get s 'custom-type)))
                (when (and standard type (not (symbol-file s 'defvar)) (not (string-match-p "\\`\\(?:ns-\\|x-\\|w32\\|mac-\\|haiku\\|pgtk\\)" (symbol-name s))))
                  (let ((text (let ((print-escape-newlines t)) (prin1-to-string (list (car standard) type)))))
                    (unless (string-match-p "#<\\|#\\[\\|[[:nonascii:]]\\|/Users\\|/var/" text) (push (format "*%s %s\n" s text) l)))))))
  (dolist (x (sort l #'string<)) (princ x)))
