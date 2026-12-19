;;; lean-elc-gen-opcodes.el --- Generate gen/Opcodes.lean from Emacs bytecomp.el -*- lexical-binding: t; -*-

;;; Commentary:
;; Run from the lean-elc directory:
;;   emacs --batch -l emacs/lean-elc-gen-opcodes.el
;; or with an explicit output path:
;;   emacs --batch -l emacs/lean-elc-gen-opcodes.el -- gen/Opcodes.lean
;;
;; The opcode numbers are read out of Emacs' own `bytecomp.el', never
;; hand-copied.  The table is bound to the Emacs version that generated it.

;;; Code:

(require 'find-func)

(defun lean-elc-gen--string-literal (s)
  "Return S as a Lean string literal."
  (concat "\""
          (mapconcat
           (lambda (c)
             (cond
              ((eq c ?\\) "\\\\")
              ((eq c ?\") "\\\"")
              ((eq c ?\n) "\\n")
              ((eq c ?\t) "\\t")
              ((eq c ?\r) "\\r")
              ((< c 32) (format "\\x%02x" c))
              (t (char-to-string c))))
           s "")
          "\""))

(defun lean-elc-gen--escape-elisp-doc (s)
  "Make S safe to print from elisp."
  (if (stringp s) s ""))

(defun lean-elc-gen--run (out)
  (let* ((src (or (ignore-errors (find-library-name "bytecomp"))
                  (error "Cannot find bytecomp.el source")))
         (forms '())
         (buf (generate-new-buffer " *lean-elc-bytecomp*")))
    (unwind-protect
        (with-current-buffer buf
          (insert-file-contents src)
          (goto-char (point-min))
          (condition-case nil
              (while t
                (let ((form (read (current-buffer))))
                  (when (and (consp form) (eq (car form) 'byte-defop))
                    (push form forms))))
            (end-of-file nil)))
      (kill-buffer buf))
    (setq forms (nreverse forms))
    (unless forms
      (error "No byte-defop forms found in %s" src))
    (with-temp-file out
      (insert "import Lean\n\n")
      (insert "namespace LeanElc.Gen\n\n")
      (insert "/-- One entry of the Emacs bytecode opcode table.\n")
      (insert "Generated from Emacs' `bytecomp.el` by `emacs/lean-elc-gen-opcodes.el`;\n")
      (insert "do not edit by hand. -/\n")
      (insert "structure OpcodeDef where\n")
      (insert "  code : Nat\n")
      (insert "  name : String\n")
      (insert "  stackAdjust : Option Int\n")
      (insert "  doc : String\n")
      (insert "  deriving Repr, DecidableEq\n\n")
      (insert "/-- Emacs version whose `bytecomp.el` produced this table. -/\n")
      (insert (format "def generatedFromEmacs : String := %s\n\n"
                      (lean-elc-gen--string-literal emacs-version)))
      (insert "def opcodes : List OpcodeDef := [\n")
      (dolist (form forms)
        (let* ((code (cadr form))
               (adj (caddr form))
               (name (cadddr form))
               (doc (car (cddddr form))))
          (insert "  { code := " (number-to-string code)
                  ", name := " (lean-elc-gen--string-literal (symbol-name name))
                  ", stackAdjust := " (if (integerp adj) (concat "some (" (number-to-string adj) ")") "none")
                  ", doc := " (lean-elc-gen--string-literal (lean-elc-gen--escape-elisp-doc doc))
                  " },\n")))
      (insert "]\n\n")
      (insert "def opcodeAt (code : Nat) : Option OpcodeDef :=\n")
      (insert "  opcodes.find? (fun d => d.code == code)\n\n")
      (insert "def opcodeByName (name : String) : Option OpcodeDef :=\n")
      (insert "  opcodes.find? (fun d => d.name == name)\n\n")
      (insert "def opcodesByCode : List (Nat × OpcodeDef) :=\n")
      (insert "  opcodes.map (fun d => (d.code, d))\n\n")
      (insert "end LeanElc.Gen\n"))
    (message "Wrote %s (%d opcode definitions, Emacs %s)" out (length forms) emacs-version)))

(let* ((args (member "--" command-line-args))
       (out (or (cadr args) "gen/Opcodes.lean")))
  (lean-elc-gen--run out))

;;; lean-elc-gen-opcodes.el ends here
