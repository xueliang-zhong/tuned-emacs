;;; preloaded.el --- Write tables/preloaded.txt  -*- lexical-binding: t -*-
;; emacs -Q --batch -l tests/preloaded.el >tables/preloaded.txt
;; What a bare Emacs has from its own Lisp files: for each file its functions, macros and variables.
;; The private ones, with two hyphens, stand after a bar.  Left out are files about windowing systems, and names with a value that Emacs computes at build time.
(defvar preloaded--seen nil)
(defvar preloaded--commands nil)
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
                ((and (symbolp x) (boundp x)) (push x vs))))
        (when (or fs ms vs)
          (push f preloaded--seen)
          (let ((cs (seq-filter (lambda (s) (and (commandp s) (not (string-match-p "[ ]\\|--" (symbol-name s))))) fs))) (if cs (push (cons f (reverse cs)) preloaded--commands)))
          (princ (format "%s\nF%s\nM%s\nV%s\n" f (names fs) (names ms) (names vs))))))))
;; What Emacs loads when it is called.  Only macros have to be known before, in a file called loaddefs;
;; at the end of the table all have a line `:NAME (FILE INTERACTIVE TYPE)\='.
(defvar preloaded--autoloads nil)
(let ((ms nil))
  (mapatoms (lambda (s) (let ((d (symbol-function s)))
                          (when (and (autoloadp d) (not (string-match-p "\\`\\(?:ns-\\|x-\\|w32\\)" (symbol-name s))))
                            (push (list s (nth 1 d) (and (nth 3 d) t) (nth 4 d)) preloaded--autoloads)
                            (if (memq (nth 4 d) '(t macro)) (push s ms))))))
  (setq preloaded--autoloads (sort preloaded--autoloads (lambda (a b) (string< (car a) (car b)))))
  (princ (format "loaddefs\nF |\nM%s |\nV |\n" (mapconcat (lambda (s) (concat " " (symbol-name s))) (sort ms #'string<) ""))))
;; Variables of the C part, in a file called C: names here, and after a line with = their values, where
;; those are plain and do not depend on the computer.
(let ((lisp (make-hash-table)) (all nil))
  ;; Variables of files that are left out above count too.
  (dolist (e load-history) (when (and (stringp (car e)) (member (file-name-sans-extension (file-relative-name (car e) lisp-directory)) preloaded--seen)) (dolist (x (cdr e)) (if (symbolp x) (puthash x t lisp)))))
  (mapatoms
   (lambda (s)
     (when (and (boundp s) (special-variable-p s) (not (keywordp s)) (not (gethash s lisp))
                (not (string-match-p "\\`\\(?:ns-\\|x-\\|w32\\|mac-\\|font\\|image\\|scroll-bar\\|tool-bar\\|treesit\\|xwidget\\|sqlite\\|cairo\\|profiler\\|dbus\\|haiku\\|comp-\\|native-comp\\|face-font\\|gc-\\|internal-\\|num\\|system-\\|user-\\|emacs-\\|load-\\|current-\\|build\\|print-\\|composition\\|charset\\)\\|--\\|-directory\\|-path\\|consed\\|copyright\\|suffixes\\|program-name\\|values\\'\\|this-\\|last-\\|real-" (symbol-name s))))
       (let* ((v (default-value s)) (text (prin1-to-string v)))
         (if (and (or (atom v) (listp v)) (not (vectorp v)) (< (length text) 2000) (not (string-match-p "[#\n[:nonascii:]]\\|\"[~/][A-Za-z]" text))) (push (cons s text) all))))))
  (setq all (sort all (lambda (a b) (string< (car a) (car b)))))
  (princ (format "C\nF |\nM |\nV%s |\n=\n" (mapconcat (lambda (x) (concat " " (symbol-name (car x)))) all "")))
  (dolist (x all) (princ (format "%s %s\n" (car x) (cdr x)))))
(dolist (x preloaded--autoloads) (princ (format ":%s %S\n" (car x) (cdr x))))
;; For M-x: which of the functions above are commands, a line `!FILE NAME...' for each file.
(dolist (e (nreverse preloaded--commands)) (princ (format "!%s%s\n" (car e) (mapconcat (lambda (s) (concat " " (symbol-name s))) (cdr e) ""))))
