;;; tuned-lean.el --- Lean 4 syntax highlighting only  -*- lexical-binding: t; -*-

;; Author: Xueliang Zhong
;; Version: 0.1.0
;; Package-Requires: ((emacs "30.1"))
;; Keywords: languages

;;; Commentary:
;; `.lean' files open in `tuned-lean-mode', a small `prog-mode' derivative
;; that only colors the source.  It starts no language server or build, and
;; needs no tree-sitter grammar: it works on a machine with no Lean toolchain
;; at all.  Lean runs only to write the documentation table that `K' reads,
;; once for each installed toolchain; see `tuned-lean-doc'.
;;
;; The syntax table knows Lean's two comment forms: `--' to the end of the
;; line and nested `/- ... -/' blocks.  Font-lock colors keywords,
;; declaration names, types, tactics, numbers, strings and operators.
;;
;; Imenu, and so `tuned-tagbar', lists definitions, theorems, types,
;; namespaces, variables and macros, grouped by kind.  Declarations quoted
;; in comments or strings are skipped.

;;; Code:

(require 'imenu)
(require 'rx)
(require 'tuned-help)

(autoload 'tuned-lean-doc "tuned-lean-doc" nil t)
(autoload 'tuned-lean-doc-prefetch "tuned-lean-doc")
(autoload 'tuned-lean-doc-hover-mode "tuned-lean-doc" nil t)
(defvar evil-lookup-func)

(defgroup tuned-lean nil
  "Lean 4 syntax highlighting."
  :group 'languages
  :prefix "tuned-lean-")

(defcustom tuned-lean-doc-prefetch t
  "Whether opening a Lean file writes the documentation table ahead.
It is written once for each toolchain, when Emacs is idle, so that the
first `K' does not wait."
  :type 'boolean
  :group 'tuned-lean)

(defcustom tuned-lean-doc-hover t
  "Whether resting the cursor on Lean syntax shows a short note on it.
See `tuned-lean-doc-hover-mode'."
  :type 'boolean
  :group 'tuned-lean)

(defun tuned-lean--prefetch-later ()
  "Write the documentation table of this file's toolchain when idle."
  (when (and tuned-lean-doc-prefetch
             buffer-file-name
             (not noninteractive)
             (not (file-remote-p buffer-file-name)))
    (run-with-idle-timer 1 nil #'tuned-lean-doc-prefetch
                         (file-name-directory buffer-file-name))))

(defconst tuned-lean--keywords
  '("abbrev" "admit" "attribute" "axiom" "by" "calc" "catch" "class"
    "constant" "constants" "declare_syntax_cat" "decreasing_by" "def"
    "deriving" "do" "elab" "else" "end" "example" "export" "extends"
    "finally" "for" "forall" "from" "fun" "have" "hiding" "if" "import"
    "in" "include" "inductive" "infix" "infixl" "infixr" "initialize"
    "instance" "let" "lemma" "local" "macro" "macro_rules" "match"
    "mutual" "namespace" "nomatch" "noncomputable" "notation" "opaque"
    "open" "partial" "postfix" "precedence" "prefix" "private"
    "protected" "rec" "renaming" "return" "run_cmd" "scoped" "section"
    "set_option" "show" "structure" "suffices" "syntax" "termination_by"
    "then" "theorem" "universe" "universes" "unsafe" "using" "variable"
    "variables" "where" "with" "without")
  "Lean 4 keywords.")

(defconst tuned-lean--tactics
  '("aesop" "all_goals" "any_goals" "apply" "assumption" "by_cases"
    "by_contra" "case" "cases" "constructor" "contradiction" "convert"
    "decide" "done" "exact" "exact_mod_cast" "exfalso" "exists"
    "fail_if_success" "field_simp" "first" "focus" "fold" "gcongr"
    "haveI" "induction" "intro" "intros" "left" "linarith"
    "native_decide" "next" "nlinarith" "norm_cast" "norm_num" "omega"
    "obtain" "positivity" "push_neg" "rcases" "refine" "rename"
    "repeat" "rfl" "right" "ring" "rw" "simp" "simp_all" "skip"
    "slice_goal" "split" "subst" "tauto" "trace_state" "trivial" "try"
    "unfold" "use")
  "Common Lean 4 tactics, highlighted like keywords.")

(defconst tuned-lean--types
  '("Add" "Applicative" "Array" "BEq" "Bool" "Char" "Coe" "Decidable"
    "DecidableEq" "Div" "Empty" "Eq" "False" "Fin" "Finite" "Fintype"
    "Float" "Functor" "HEq" "Hashable" "Iff" "Inhabited" "Int"
    "LawfulBEq" "LawfulOrd" "LE" "List" "LT" "Mod" "Monad" "Mul" "Nat"
    "Neg" "Nonempty" "OfNat" "OfScientific" "Option" "Ord" "Pow"
    "PSigma" "Prod" "Prop" "Quot" "Quotient" "Repr" "Sigma" "Sort"
    "String" "Sub" "Subtype" "Sum" "ToString" "True" "Type" "UInt8"
    "UInt16" "UInt32" "UInt64" "Unit" "USize" "ℂ" "ℕ" "ℚ" "ℝ" "ℤ")
  "Lean 4 types and type constructors.")

(defconst tuned-lean--declarations
  '("abbrev" "axiom" "constant" "def" "instance" "lemma" "opaque"
    "theorem")
  "Declarations whose next word is a defined name.")

(defconst tuned-lean--type-declarations
  '("class" "inductive" "namespace" "section" "structure")
  "Declarations whose next word is a type or namespace name.")

(defconst tuned-lean--variable-declarations
  '("universe" "variable")
  "Declarations whose next word is a variable name.")

(defconst tuned-lean--warnings
  '("admit" "assert!" "dbg_trace" "panic!" "sorry" "unreachable!")
  "Lean 4 terms that deserve `font-lock-warning-face'.")

(defconst tuned-lean--ascii-operators
  '("->" "<-" "=>" "<=" ">=" "==" "!=" ":=" "<->" "/\\" "\\/" "&&"
    "||" "++" "::" "..." ".." "+" "-" "*" "/" "%" "^" "=" "<" ">")
  "Lean 4 ASCII operators.")

(defconst tuned-lean--unicode-operators
  '("∀" "∃" "λ" "→" "←" "↔" "↦" "⇒" "⟹" "⟶" "⟵" "≡" "≃" "≅"
    "≤" "≥" "≠" "¬" "∧" "∨" "∈" "∉" "⊆" "⊂" "⊇" "⊃" "∪" "∩"
    "∅" "⊢" "⊣" "⟨" "⟩" "⬝" "∘" "×" "÷" "⁻¹" "⁻" "⁺" "∑" "∏"
    "∫" "√" "∞" "∂" "∇")
  "Lean 4 Unicode operators and binders.")

(defconst tuned-lean--keyword-regexp
  (concat "\\<" (regexp-opt tuned-lean--keywords) "\\>")
  "Regexp matching a Lean 4 keyword.")

(defconst tuned-lean--tactic-regexp
  (concat "\\<" (regexp-opt tuned-lean--tactics) "\\>")
  "Regexp matching a Lean 4 tactic.")

(defconst tuned-lean--type-regexp
  (concat "\\<" (regexp-opt tuned-lean--types) "\\>")
  "Regexp matching a Lean 4 type.")

(defconst tuned-lean--starred-type-regexp
  (rx word-start (or "Sort" "Type") "*")
  "Regexp matching `Type*' and `Sort*'.")

(defconst tuned-lean--warning-regexp
  (concat "\\<" (regexp-opt tuned-lean--warnings) "\\>")
  "Regexp matching a Lean 4 warning term.")

(defconst tuned-lean--operator-regexp
  (regexp-opt (append tuned-lean--ascii-operators
                      tuned-lean--unicode-operators))
  "Regexp matching a Lean 4 operator.")

(defconst tuned-lean--number-regexp
  (rx word-start
      (or (and "0" (any "xX") (one-or-more (any "0-9a-fA-F_")))
          (and "0" (any "bB") (one-or-more (any "01_")))
          (and "0" (any "oO") (one-or-more (any "0-7_")))
          (and (one-or-more (any "0-9_"))
               (optional "." (one-or-more (any "0-9_")))
               (optional (any "eE") (optional (any "+-"))
                         (one-or-more (any "0-9_")))))
      word-end)
  "Regexp matching a Lean 4 numeral.")

(defconst tuned-lean--char-regexp
  (rx word-start "'" (or (and "\\" anychar) (not (any "'\\\n"))) "'"
      word-end)
  "Regexp matching a Lean 4 character literal.")

(defconst tuned-lean--attribute-regexp
  (rx "@[" (zero-or-more (not (any "]"))) "]")
  "Regexp matching a Lean 4 attribute such as `@[simp]'.")

(defconst tuned-lean--hash-command-regexp
  (rx (group "#"
             (or "assert" "check" "check_failure" "compile" "eval"
                 "exit" "guard_msgs" "help" "print" "reduce" "synth"))
      word-end)
  "Regexp matching a Lean 4 `#check'-style command.")

(defconst tuned-lean--constructor-regexp
  (rx line-start (zero-or-more whitespace) "|" (one-or-more whitespace)
      (group (one-or-more (not (any " \t\n\r:({[,")))))
  "Regexp matching an inductive constructor or a match arm at line start.")

(defconst tuned-lean--escaped-name-regexp
  (rx "«" (one-or-more (not (any "»"))) "»")
  "Regexp matching a Lean 4 escaped identifier.")

(defun tuned-lean--declaration-regexp (keywords)
  "Return a regexp matching one of KEYWORDS and its defined name.
The first group is the keyword and the second the name."
  (concat "\\(\\<" (regexp-opt keywords) "\\>\\)"
          "[ \t\n]+"
          "\\([^ \t\n\r:({[,]+\\)"))

(defconst tuned-lean--font-lock-keywords
  `((,tuned-lean--attribute-regexp . font-lock-preprocessor-face)
    (,tuned-lean--hash-command-regexp (1 font-lock-preprocessor-face))
    (,tuned-lean--warning-regexp . font-lock-warning-face)
    (,tuned-lean--keyword-regexp . font-lock-keyword-face)
    (,tuned-lean--tactic-regexp . font-lock-keyword-face)
    (,tuned-lean--type-regexp . font-lock-type-face)
    (,tuned-lean--starred-type-regexp . font-lock-type-face)
    (,tuned-lean--number-regexp . font-lock-constant-face)
    (,tuned-lean--char-regexp . font-lock-string-face)
    (,tuned-lean--operator-regexp . font-lock-builtin-face)
    (,tuned-lean--escaped-name-regexp . font-lock-variable-name-face)
    (,(tuned-lean--declaration-regexp tuned-lean--declarations)
     (1 font-lock-keyword-face)
     (2 font-lock-function-name-face))
    (,(tuned-lean--declaration-regexp tuned-lean--type-declarations)
     (1 font-lock-keyword-face)
     (2 font-lock-type-face))
    (,(tuned-lean--declaration-regexp tuned-lean--variable-declarations)
     (1 font-lock-keyword-face)
     (2 font-lock-variable-name-face))
    (,tuned-lean--constructor-regexp (1 font-lock-constant-face)))
  "Font-lock keywords for Lean 4.")

(defun tuned-lean--font-lock-syntactic-face (state)
  "Return the face for the string or comment named by parse STATE.
A block comment that starts with `/--' is a documentation comment."
  (cond
   ((nth 3 state) 'font-lock-string-face)
   ((nth 4 state)
    (let ((start (nth 8 state)))
      (if (and start
               (save-excursion
                 (goto-char start)
                 (looking-at "/--")))
          'font-lock-doc-face
        'font-lock-comment-face)))))

;;; Imenu

(defconst tuned-lean--imenu-sections
  '(("Definitions" "def" "abbrev" "opaque" "instance")
    ("Theorems" "theorem" "lemma")
    ("Types" "inductive" "structure" "class")
    ("Axioms" "axiom" "constant" "constants")
    ("Namespaces" "namespace" "section")
    ("Variables" "variable" "universe")
    ("Macros" "macro" "syntax" "elab" "notation"
     "infix" "infixl" "infixr" "prefix" "postfix"))
  "Imenu sections and the declaration keywords that fill them.")

(defconst tuned-lean--imenu-keywords
  (apply #'append (mapcar #'cdr tuned-lean--imenu-sections))
  "Every declaration keyword that becomes an imenu tag.")

(defconst tuned-lean--imenu-keyword-section
  (let ((table (make-hash-table :test #'equal)))
    (dolist (entry tuned-lean--imenu-sections)
      (dolist (keyword (cdr entry))
        (puthash keyword (car entry) table)))
    table)
  "Hash table from a declaration keyword to its imenu section.")

(defconst tuned-lean--imenu-regexp
  (concat "^[ \t]*"
          ;; An attribute on the same line as the declaration.
          "\\(?:@\\[[^]\n]*\\][ \t]*\\)?"
          ;; private, protected, noncomputable and the other modifiers.
          "\\(?:\\(?:private\\|protected\\|noncomputable\\|unsafe\\|partial\\|local\\|scoped\\|mutual\\)[ \t]+\\)*"
          "\\(\\_<" (regexp-opt tuned-lean--imenu-keywords) "\\_>\\)"
          "[ \t]+"
          "\\(«[^»\n]+»\\|[^ \t\n\r:({[,\"«»]+\\)")
  "Regexp matching a Lean declaration and its name.
The first group is the keyword and the second the name.")

(defun tuned-lean-imenu-create-index ()
  "Return an imenu index of the Lean 4 declarations in the buffer.
Declarations are grouped by kind.  Comments and strings are skipped, so a
declaration quoted in documentation is not a tag.  Constructors and
structure fields are not listed; they are not symbols at the top level."
  (save-excursion
    (save-restriction
      (widen)
      (goto-char (point-min))
      (let ((table (make-hash-table :test #'equal)))
        (while (re-search-forward tuned-lean--imenu-regexp nil t)
          (let* ((start (match-beginning 0))
                 (end (match-end 0))
                 (keyword (match-string-no-properties 1))
                 (name (match-string-no-properties 2))
                 (position (match-beginning 2))
                 (state (save-match-data
                          (save-excursion (syntax-ppss start)))))
            (unless (or (nth 3 state) (nth 4 state))
              ;; `class inductive Foo' names the type after two keywords.
              (when (and (equal keyword "class")
                         (equal name "inductive"))
                (save-excursion
                  (goto-char end)
                  (when (looking-at
                         "[ \t]+\\(«[^»\n]+»\\|[^ \t\n\r:({[,\"«»]+\\)")
                    (setq name (match-string-no-properties 1)
                          position (match-beginning 1)))))
              (let ((section
                     (gethash keyword tuned-lean--imenu-keyword-section)))
                (when (and section name)
                  (puthash section
                           (cons (cons (copy-sequence name)
                                       (copy-marker position))
                                 (gethash section table))
                           table))))))
        (let (index)
          (dolist (entry tuned-lean--imenu-sections)
            (let ((items (nreverse (gethash (car entry) table))))
              (when items
                (push (cons (car entry) items) index))))
          (nreverse index))))))

(defvar tuned-lean--syntax-table
  (let ((table (make-syntax-table)))
    ;; Nested block comments: /- ... -/ ; line comments: -- ...
    (modify-syntax-entry ?/ ". 14nb" table)
    (modify-syntax-entry ?- ". 123" table)
    (modify-syntax-entry ?\n ">" table)
    ;; Brackets.
    (modify-syntax-entry ?\[ "(]" table)
    (modify-syntax-entry ?\] ")[" table)
    (modify-syntax-entry ?\{ "(}" table)
    (modify-syntax-entry ?\} "){" table)
    ;; Strings.
    (modify-syntax-entry ?\" "\"" table)
    (modify-syntax-entry ?\\ "/" table)
    ;; Lean identifiers may contain these punctuation characters.
    (dolist (char '(?' ?_ ?! ??))
      (modify-syntax-entry char "w" table))
    table)
  "Syntax table for `tuned-lean-mode'.")

;;;###autoload
(define-derived-mode tuned-lean-mode prog-mode "Lean 4"
  "Major mode for editing Lean 4 source.
This mode highlights the source; it starts no language server or build.
`K' shows the documentation of the syntax at point, and resting the
cursor on it shows a short note.  The syntax table
handles nested `/- ... -/' comments and `--' line comments.  Imenu lists the declarations in the buffer, grouped
by kind."
  :syntax-table tuned-lean--syntax-table
  :group 'tuned-lean
  (setq-local evil-lookup-func #'tuned-lean-doc)
  (tuned-lean--prefetch-later)
  (when (and tuned-lean-doc-hover (not noninteractive))
    (tuned-lean-doc-hover-mode 1))
  (setq-local comment-start "--")
  (setq-local comment-start-skip "--+[ \t]*")
  (setq-local comment-end "")
  (setq-local comment-use-syntax t)
  (setq-local font-lock-defaults
              `(,tuned-lean--font-lock-keywords
                nil nil nil
                (font-lock-syntactic-face-function
                 . tuned-lean--font-lock-syntactic-face)))
  (setq-local imenu-create-index-function
              #'tuned-lean-imenu-create-index)
  (setq-local indent-tabs-mode nil))

(tuned-help-bind tuned-lean-mode-map)

;;;###autoload
(add-to-list 'auto-mode-alist '("\\.lean\\'" . tuned-lean-mode) t)

(provide 'tuned-lean)
;;; tuned-lean.el ends here
