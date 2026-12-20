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
;; lean/Tuned/ElispDoc.lean models which documentation a symbol's place
;; allows and how the line is cut; lean/Tuned/LeanDocHover.lean models when
;; the popup comes and goes.

;;; Code:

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

(defconst tuned-elisp-doc--orders
  '((function function)
    (call function variable)
    (quoted function variable face)
    (plain variable face))
  "The kinds of documentation each place allows, the likeliest first.")

(defun tuned-elisp-doc--kind (place have)
  "Return what the note of a symbol standing at PLACE is about, or nil.
HAVE lists the kinds, `function', `variable' and `face', the symbol has
documentation of.  Modelled by `Tuned.ElispDoc.choose'."
  (seq-find (lambda (kind) (memq kind have))
            (cdr (assq place tuned-elisp-doc--orders))))

(defun tuned-elisp-doc--cut (limit text)
  "Return the first line of TEXT, at most LIMIT characters.
A longer line is cut and ends with an ellipsis.  Modelled by
`Tuned.ElispDoc.cut'."
  (let* ((end (seq-position text ?\n))
         (line (if end (substring text 0 end) text)))
    (if (<= (length line) limit)
        line
      (concat (substring line 0 limit) "…"))))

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

(defun tuned-elisp-doc--at ()
  "Return (SPAN NAME NOTE) for the documented symbol at point, or nil.
SPAN is the symbol's (START . END).  NOTE is (LABEL ARGUMENTS LINE),
ARGUMENTS nil for what is not a function."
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
               (tuned-elisp-doc--documentation symbol kind)))))))))))

(defun tuned-elisp-doc--body (name note)
  "Return the popup of the symbol NAME with NOTE, as `--at' gives it."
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
        (buffer-string)))))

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
