;;; tuned-elisp-doc.el --- a note on the Emacs Lisp symbol under the cursor -*- lexical-binding: t; -*-

;; Author: Xueliang Zhong
;; Version: 0.1.0
;; Package-Requires: ((emacs "30.1") (tuned-lean-doc "0.1.0") (tuned-lookup "0.1.0"))
;; Keywords: help, lisp

;;; Commentary:

;; What Lean buffers have, for Emacs Lisp.  When the cursor rests on a
;; symbol, a small note says what it is, shows the arguments of a function
;; and the first line of its documentation, and says that `K' shows the
;; rest.  `K' opens `describe-symbol' on that symbol.
;;
;; The documentation, the argument list and the help page are Emacs's own.
;; The note is the one of Lean files (`tuned-lean-doc-hover-mode'), so the
;; two look and behave alike: one line in the echo area.  ElDoc shows the
;; arguments of the enclosing call there too, and the note, which comes
;; after a rest, replaces them.
;;
;; `tuned-elisp-doc--kind' and `tuned-elisp-doc--cut' carry their own proofs
;; of which documentation a symbol's place allows and how the line is cut;
;; lean/Tuned/LeanDocHover.lean models when the popup comes and goes.

;;; Code:

(eval-when-compile (require 'tuned-tel))

(require 'seq)
(require 'subr-x)
(require 'thingatpt)
(require 'tuned-lookup)

(defvar evil-lookup-func)
(defvar tuned-lean-doc-hover-limit)
(defvar tuned-lean-doc-hover-at-function)
(defvar tuned-lean-doc-hover-body-function)
(defvar tuned-lean-doc-hover-echo)
(declare-function tuned-lean-doc-hover-mode "tuned-lean-doc" (&optional arg))
(declare-function tuned-lean-doc--hover-leave "tuned-lean-doc" ())
(declare-function elisp-get-fnsym-args-string "elisp-mode" (sym &optional index))

(defcustom tuned-elisp-doc-hover t
  "Whether Emacs Lisp buffers show a note on the symbol the cursor rests on."
  :type 'boolean
  :group 'help)

;; ============================================================
;; What the note is about
;; ============================================================

(tel-type elisp-kind (member function variable face))
(tel-type elisp-place (member function call quoted plain))

(defun tuned-elisp-doc--kind (place have)
  "Return what the note of a symbol standing at PLACE is about, or nil.
HAVE lists the kinds, `function', `variable' and `face', the symbol has
documentation of."
  (seq-find (lambda (kind) (memq kind have))
            (pcase place
              ('function '(function))
              ('call '(function variable))
              ('quoted '(function variable face))
              ('plain '(variable face)))))

(tel-declare tuned-elisp-doc--kind
  ((place elisp-place) (have (list elisp-kind))) :returns (or null elisp-kind))

(tel-theorem elisp-doc-choose-sound
    ((place elisp-place) (have (list elisp-kind)) (kind elisp-kind))
  :prop (implies (equal (tuned-elisp-doc--kind place have) kind)
                 :then (and (member kind have)
                            (member kind (pcase place
                                           ('function '(function))
                                           ('call '(function variable))
                                           ('quoted '(function variable face))
                                           ('plain '(variable face))))))
  :by ((intro h)
       (cases place
         (function (simp-all tuned-elisp-doc--kind) (grind))
         (call (simp-all tuned-elisp-doc--kind) (grind))
         (quoted (simp-all tuned-elisp-doc--kind) (grind))
         (plain (simp-all tuned-elisp-doc--kind) (grind)))))

(tel-theorem elisp-doc-plain-never-function ((have (list elisp-kind)))
  :prop (not (equal (tuned-elisp-doc--kind 'plain have) 'function))
  :by (simp-all tuned-elisp-doc--kind))

(tel-theorem elisp-doc-function-first
    ((place elisp-place) (have (list elisp-kind)))
  :prop (implies (and (not (equal place 'plain))
                      (member 'function have))
                 :then (equal (tuned-elisp-doc--kind place have) 'function))
  :by ((intro h)
       (cases place
         (function (simp-all tuned-elisp-doc--kind))
         (call (simp-all tuned-elisp-doc--kind))
         (quoted (simp-all tuned-elisp-doc--kind))
         (plain (grind)))))

(tel-theorem elisp-doc-choose-none-iff
    ((place elisp-place) (have (list elisp-kind)))
  :prop (iff (equal (tuned-elisp-doc--kind place have) nil)
             (forall ((kind elisp-kind))
               (implies (member kind (pcase place
                                       ('function '(function))
                                       ('call '(function variable))
                                       ('quoted '(function variable face))
                                       ('plain '(variable face))))
                        :then (not (member kind have)))))
  :by ((cases place
         (function (simp-all tuned-elisp-doc--kind))
         (call (simp-all tuned-elisp-doc--kind))
         (quoted (simp-all tuned-elisp-doc--kind))
         (plain (simp-all tuned-elisp-doc--kind)))))

(tel-theorem seq-position-bound ((text string))
  :prop (implies (seq-position (string-to-list text) ?\n)
                 :then (< (seq-position (string-to-list text) ?\n)
                          (length text)))
  :by ((intro h)
       (cases (seq-position (string-to-list text) ?\n) :as hl
         (nil (exfalso) (exact (h hl)))
         ((some k)
          (obtain (hlt hget hbefore)
            (apply-fact List.idxOf?_eq_some_iff.mp hl))
          (simp)
          (simp :at hlt)
          (rw (<- (apply-fact String.length_toList)))
          (exact hlt)))))

(tel-theorem seq-position-first ((text string))
  :prop (implies (seq-position (string-to-list text) ?\n)
                 :then (not (member ?\n
                                    (seq-take (string-to-list text)
                                              (seq-position (string-to-list text) ?\n)))))
  :by ((intro h)
       (cases (seq-position (string-to-list text) ?\n) :as hl
         (nil (exfalso) (exact (h hl)))
         ((some k)
          (obtain (hlt hget hbefore)
            (apply-fact List.idxOf?_eq_some_iff.mp hl))
          (simp)
          (intro hm)
          (obtain ((j nat) hj hje)
            (apply-fact List.mem_take_iff_getElem.mp hm))
          (have hjlt (< j k) :by (omega))
          (exact (apply-fact hbefore j hjlt hje))))))

(tel-theorem seq-position-none ((text string))
  :prop (implies (not (seq-position (string-to-list text) ?\n))
                 :then (not (member ?\n (string-to-list text))))
  :by ((intro h hm)
       (exact (apply-fact List.idxOf?_eq_none_iff.mp h hm))))

(defun tuned-elisp-doc--first-line (text)
  "Return TEXT up to its first newline."
  (let ((end (seq-position (string-to-list text) ?\n)))
    (if end (substring text 0 end) text)))

(tel-declare tuned-elisp-doc--first-line ((text string)) :returns string
  :using ((seq-position-bound text)))

(tel-theorem first-line-no-newline ((text string))
  :prop (not (member ?\n (string-to-list (tuned-elisp-doc--first-line text))))
  :by ((unfold tuned-elisp-doc--first-line)
       (cases (seq-position (string-to-list text) ?\n) :as hl
         (nil (simp)
              (intro x hx h10)
              (have hmem (member ?\n (string-to-list text))
                :by ((simp-only (apply-fact List.mem_map))
                     (exists x)
                     (constructor)
                     (exact hx)
                     (exact h10)))
              (exact (apply-fact List.idxOf?_eq_none_iff.mp hl hmem)))
         ((some k)
          (simp)
          (have hpos (not (equal (seq-position (string-to-list text) ?\n) nil))
            :by ((rw hl) (simp)))
          (have hk (equal k (or (seq-position (string-to-list text) ?\n) 0))
            :by ((rw hl) (simp)))
          (rw hk)
          (exact (seq-position-first text hpos))))))

(tel-theorem first-line-length ((text string))
  :prop (<= (length (tuned-elisp-doc--first-line text)) (length text))
  :by ((unfold tuned-elisp-doc--first-line)
       (cases (seq-position (string-to-list text) ?\n) :as hl
         (nil (simp))
         ((some k)
          (simp)
          (rw (<- (apply-fact String.length_toList)))
          (omega)))))

(defun tuned-elisp-doc--cut (limit text)
  "Return the first line of TEXT, at most LIMIT characters.
A longer line is cut and ends with an ellipsis."
  (let ((line (tuned-elisp-doc--first-line text)))
    (if (<= (length line) limit)
        line
      (concat (substring line 0 limit) "…"))))

(tel-declare tuned-elisp-doc--cut
  ((limit nat) (text string)) :returns string)

(tel-theorem elisp-doc-cut-one-line ((limit nat) (text string))
  :prop (not (member ?\n (string-to-list (tuned-elisp-doc--cut limit text))))
  :by ((unfold tuned-elisp-doc--cut)
       (by-cases hle (<= (length (tuned-elisp-doc--first-line text)) limit)
         (t (rw (if-pos hle))
            (exact (first-line-no-newline text)))
         (nil (rw (if-neg hle))
              (intro hm)
              (simp :at hm)
              (have hmem (member ?\n
                                 (string-to-list (tuned-elisp-doc--first-line text)))
                :by (exact (apply-fact List.mem_of_mem_take hm)))
              (apply (first-line-no-newline text))
              (exact hmem)))))

(tel-theorem elisp-doc-cut-short ((limit nat) (text string))
  :prop (<= (length (tuned-elisp-doc--cut limit text)) (+ limit 1))
  :by ((unfold tuned-elisp-doc--cut)
       (by-cases hle (<= (length (tuned-elisp-doc--first-line text)) limit)
         (t (rw (if-pos hle))
            (omega))
         (nil (rw (if-neg hle))
              (simp (literal-length "…"))
              (omega)))))

(tel-theorem elisp-doc-cut-fits ((limit nat) (text string))
  :prop (implies (<= (length (tuned-elisp-doc--first-line text)) limit)
                 :then (equal (tuned-elisp-doc--cut limit text)
                              (tuned-elisp-doc--first-line text)))
  :by ((intro h) (unfold tuned-elisp-doc--cut) (simp-all)))

(tel-theorem elisp-doc-cut-long ((limit nat) (text string))
  :prop (implies (< limit (length (tuned-elisp-doc--first-line text)))
                 :then (equal (tuned-elisp-doc--cut limit text)
                              (concat (substring (tuned-elisp-doc--first-line text)
                                                 0 limit)
                                      "…")))
  :by ((intro h)
       (unfold tuned-elisp-doc--cut)
       (by-cases hle (<= (length (tuned-elisp-doc--first-line text)) limit)
         (t (rw (if-pos hle))
            (omega))
         (nil (rw (if-neg hle))))))

(tel-theorem elisp-doc-cut-example-fit ()
  :prop (equal (tuned-elisp-doc--cut 80 "Return X.\nMore.") "Return X.")
  :by (decide))

(tel-theorem elisp-doc-cut-example-long ()
  :prop (equal (tuned-elisp-doc--cut 3 "abcdef") "abc…")
  :by (decide))

(defun tuned-elisp-doc--place (start)
  "Return where the symbol starting at START stands."
  (save-excursion
    (save-match-data
      (let ((in-text (nth 8 (syntax-ppss start))))
        (goto-char start)
        (cond
         (in-text 'quoted)
         ((looking-back "#'" (- start 2)) 'function)
         ((looking-back "['`]" (1- start)) 'quoted)
         ((looking-back "(" (1- start)) 'call)
         ((looking-back
           "(\\(?:cl-\\)?def\\(?:un\\|macro\\|subst\\|alias\\|generic\\|method\\)\\*?[ \t]+"
           (line-beginning-position))
          'function)
         (t 'plain))))))

(defun tuned-elisp-doc--symbol ()
  "Return (SYMBOL START END) for the known symbol at point, or nil.
A period that ends a sentence in a comment is not part of the name."
  (when-let* ((bounds (bounds-of-thing-at-point 'symbol)))
    (let ((start (car bounds))
          (end (cdr bounds)))
      (while (and (> end start) (eq (char-before end) ?.))
        (setq end (1- end)))
      (when-let* ((symbol (intern-soft
                           (buffer-substring-no-properties start end))))
        (list symbol start end)))))

(defun tuned-elisp-doc--documentation (symbol kind)
  "Return the documentation of SYMBOL as a KIND, or nil."
  (let ((doc (ignore-errors
               (pcase kind
                 ('function (tuned-lookup--function-doc symbol))
                 ('variable (documentation-property
                             symbol 'variable-documentation t))
                 ('face (documentation-property symbol 'face-documentation t))))))
    (and (stringp doc) (not (string-blank-p doc)) doc)))

(defun tuned-elisp-doc--label (symbol kind)
  "Return the words that say what SYMBOL is, as a KIND."
  (pcase kind
    ('function (cond ((special-form-p symbol) "special form")
                     ((macrop symbol) "macro")
                     ((commandp symbol) "command")
                     (t "function")))
    ('variable (if (custom-variable-p symbol) "user option" "variable"))
    ('face "face")))

;; ============================================================
;; The popup, shared with Lean files
;; ============================================================

(defvar tuned-elisp-doc-at-functions nil
  "Functions that may have a note about point before Emacs Lisp has one.
Each returns (SPAN NAME NOTE), NOTE the text to show, or nil.")

(defun tuned-elisp-doc--at ()
  "Return (SPAN NAME NOTE) for the documented symbol at point, or nil.
SPAN is the symbol's (START . END).  NOTE is (LABEL ARGUMENTS LINE),
ARGUMENTS nil for what is not a function, or the text to show, from
`tuned-elisp-doc-at-functions'."
  (or
   (run-hook-with-args-until-success 'tuned-elisp-doc-at-functions)
   (pcase (tuned-elisp-doc--symbol)
    (`(,symbol ,start ,end)
     (when (and (<= start (point)) (< (point) end))
       (let* ((have (seq-filter
                     (lambda (kind)
                       (tuned-elisp-doc--documentation symbol kind))
                     '(function variable face)))
              (kind (tuned-elisp-doc--kind
                     (tuned-elisp-doc--place start) have)))
         (when kind
           (list
            (cons start end)
            (symbol-name symbol)
            (list
             (tuned-elisp-doc--label symbol kind)
             (and (eq kind 'function)
                  (ignore-errors (elisp-get-fnsym-args-string symbol)))
             (tuned-elisp-doc--cut
              tuned-lean-doc-hover-limit
              (substitute-command-keys
               (tuned-elisp-doc--documentation symbol kind))))))))))))

(defun tuned-elisp-doc--body (name note)
  "Return the popup of the symbol NAME with NOTE, as `--at' gives it."
  (if (stringp note)
      note
   (pcase-let ((`(,label ,arguments ,line) note))
    (with-temp-buffer
      (let ((fill-column 60)
            (part (lambda (text)
                    (let ((start (point)))
                      (insert text "\n")
                      (fill-region start (point))))))
        (insert (propertize name 'face 'bold) "  "
                (propertize label 'face 'shadow) "\n")
        (when arguments
          (funcall part (tuned-elisp-doc--cut
                         tuned-lean-doc-hover-limit arguments)))
        (funcall part line)
        (insert (propertize "K: the full documentation" 'face 'shadow))
        (buffer-string))))))

;;;###autoload
(define-minor-mode tuned-elisp-doc-hover-mode
  "Show a short note on the Emacs Lisp symbol the cursor rests on."
  :lighter nil
  (if tuned-elisp-doc-hover-mode
      (progn
        (require 'tuned-lean-doc)
        ;; The note shows where it does in Lean files, in the echo area; see
        ;; `tuned-lean-doc-hover-display'.
        (setq-local tuned-lean-doc-hover-at-function #'tuned-elisp-doc--at
                    tuned-lean-doc-hover-body-function #'tuned-elisp-doc--body)
        (tuned-lean-doc-hover-mode 1))
    (when (fboundp 'tuned-lean-doc-hover-mode)
      (tuned-lean-doc-hover-mode -1))
    (kill-local-variable 'tuned-lean-doc-hover-at-function)
    (kill-local-variable 'tuned-lean-doc-hover-body-function)
    (kill-local-variable 'tuned-lean-doc-hover-echo)))

;; ============================================================
;; K, and turning the two on
;; ============================================================

;;;###autoload
(defun tuned-elisp-doc-lookup (&optional force-man)
  "Describe the symbol at point, as Emacs knows it.
Without a known symbol there, with an active region, or with FORCE-MAN, a
prefix argument, this is `tuned-lookup'."
  (interactive "P")
  (let ((symbol (and (not force-man)
                     (not (use-region-p))
                     (car (tuned-elisp-doc--symbol)))))
    (if (and symbol (or (fboundp symbol) (boundp symbol) (facep symbol)))
        (progn
          (when (fboundp 'tuned-lean-doc--hover-leave)
            (tuned-lean-doc--hover-leave))
          ;; The page takes the focus, as a Lean page does, so the note does
          ;; not come back over the code behind it.
          (let ((display-buffer-overriding-action tuned-lookup--window-action)
                (help-window-select t))
            (describe-symbol symbol)))
      (tuned-lookup force-man))))

(defun tuned-elisp-doc--enable (buffer)
  "Turn the note on in BUFFER, if it is still an Emacs Lisp buffer."
  (when (buffer-live-p buffer)
    (with-current-buffer buffer
      (when (derived-mode-p 'emacs-lisp-mode)
        (tuned-elisp-doc-hover-mode 1)))))

;;;###autoload
(defun tuned-elisp-doc-setup ()
  "Give an Emacs Lisp buffer its `K' and its note.
The note's code loads once Emacs is idle, not while a buffer opens.  A
hidden buffer, made for some program's own use, gets no note."
  (setq-local evil-lookup-func #'tuned-elisp-doc-lookup)
  (when (and tuned-elisp-doc-hover
             (not noninteractive)
             (not (string-prefix-p " " (buffer-name))))
    (run-with-idle-timer 0.5 nil #'tuned-elisp-doc--enable (current-buffer))))

(add-hook 'emacs-lisp-mode-hook #'tuned-elisp-doc-setup)
;; Buffers opened before this file loaded, `*scratch*' among them.
(dolist (buffer (buffer-list))
  (with-current-buffer buffer
    (when (derived-mode-p 'emacs-lisp-mode)
      (tuned-elisp-doc-setup))))

(provide 'tuned-elisp-doc)

;;; tuned-elisp-doc.el ends here
