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
;;
;; Keywords and tactic names are colored alike, and only whole: the tactics
;; are every one of Lean 4 core and the common ones of Mathlib, and the
;; `rfl' of `Eq.rfl' is not a tactic.  lean/Tuned/LeanHighlight.lean proves
;; that only a whole name is colored and that its color is its own.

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
    "variables" "where" "with" "without"
    ;; Words inside tactics: `simp only', `rw ... at h', `generalizing'.
    "at" "generalizing" "only")
  "Lean 4 keywords.")

(defconst tuned-lean--tactics
  '(;; Every tactic of Lean 4 core whose first token is a name, from the
    ;; documentation table of v4.36.0 (`tuned-lean-doc'); `ident' is left
    ;; out, it is the syntax of a bare name.
    "ac_nf" "ac_nf0" "ac_rfl" "admit" "all_goals" "and_intros"
    "any_goals" "apply" "apply?" "apply_assumption" "apply_ext_theorem"
    "apply_mod_cast" "apply_rfl" "apply_rules" "array_get_dec"
    "array_mem_dec" "as_aux_lemma" "assumption" "assumption_mod_cast"
    "attempt_all" "attempt_all_par" "bv_check" "bv_decide" "bv_decide?"
    "bv_normalize" "bv_omega" "by_cases" "calc" "case" "case'" "cases"
    "cbv" "change" "classical" "clean_wf" "clear" "clear_value" "congr"
    "constructor" "constructor!" "contradiction" "conv" "conv'" "cutsat"
    "dbg_trace" "decide" "decide_cbv" "decreasing_tactic"
    "decreasing_trivial" "decreasing_trivial_pre_omega"
    "decreasing_with" "delta" "deriving_LawfulEq_tactic"
    "deriving_LawfulEq_tactic_step" "deriving_ReflEq_tactic" "done"
    "dsimp" "dsimp!" "dsimp?" "dsimp?!" "eq_refl" "erw" "exact" "exact?"
    "exact_mod_cast" "exfalso" "exists" "expose_names" "ext" "ext1"
    "extract_lets" "fail" "fail_if_success" "false_or_by_contra" "first"
    "first_par" "focus" "fun_cases" "fun_induction" "funext"
    "generalize" "get_elem_tactic" "get_elem_tactic_extensible"
    "get_elem_tactic_trivial" "grind" "grind?" "grind_linarith"
    "grind_norm" "grind_order" "grobner" "guard_expr" "guard_hyp"
    "guard_target" "have" "have'" "haveI" "if" "impossible" "induction"
    "infer_instance" "injection" "injections" "intro" "intros" "iterate"
    "left" "let" "let'" "letI" "let_to_have" "lia" "lift_lets"
    "massumption" "match" "mcases" "mclear" "mconstructor" "mdup"
    "mexact" "mexfalso" "mexists" "mframe" "mhave" "mintro" "mleave"
    "mleft" "mpure" "mpure_intro" "mrefine" "mrename_i" "mreplace"
    "mrevert" "mright" "mspec" "mspec_no_bind" "mspec_no_simp"
    "mspecialize" "mspecialize_pure" "mstart" "mstop" "mvcgen" "mvcgen?"
    "mvcgen_trivial" "mvcgen_trivial_extensible" "native_decide" "next"
    "nofun" "nomatch" "norm_cast" "norm_cast0" "obtain" "omega" "open"
    "push_cast" "rcases" "refine" "refine'" "refine_lift" "refine_lift'"
    "rename" "rename_i" "repeat" "repeat'" "repeat1'" "replace" "revert"
    "rewrite" "rfl" "rfl'" "right" "rintro" "rotate_left" "rotate_right"
    "run_tac" "rw" "rw?" "rw_mod_cast" "rwa" "set_option" "show"
    "show_term" "simp" "simp!" "simp?" "simp?!" "simp_all" "simp_all!"
    "simp_all?" "simp_all?!" "simp_all_arith" "simp_all_arith!"
    "simp_arith" "simp_arith!" "simp_wf" "simpa" "simpa!" "simpa?"
    "simpa?!" "sizeOf_list_dec" "skip" "sleep" "solve" "solve_by_elim"
    "sorry" "specialize" "split" "stop" "subst" "subst_eqs" "subst_vars"
    "suffices" "suggestions" "sym" "symm" "symm_saturate" "trace"
    "trace_state" "trivial" "try" "try?" "try_suggestions" "unfold"
    "unhygienic" "vcgen" "wait_for_unblock_async" "with_implicit"
    "with_reducible" "with_reducible_and_instances" "with_unfolding_all"
    "with_unfolding_none"
    ;; Common ones of Mathlib.
    "aesop" "by_contra" "convert" "field_simp" "fold" "gcongr"
    "linarith" "nlinarith" "norm_num" "positivity" "push_neg" "ring"
    "slice_goal" "tauto" "use")
  "Lean 4 tactics, highlighted like keywords.
A name is colored only whole, see `tuned-lean--search-known'.")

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

(defun tuned-lean--search-known (regexp limit)
  "Find the next whole name matched by REGEXP before LIMIT, for font-lock.
REGEXP matches a word: `_', `?', `!' and `\='' are word characters of
the mode, so `rename_i' and `simp_all?' are one word.  A word next to a
dot is a part of a name such as `Eq.rfl', and is skipped.  Modelled by
`Tuned.LeanHighlight.colored'."
  (let (found)
    (while (and (not found) (re-search-forward regexp limit t))
      (unless (or (eq (char-before (match-beginning 0)) ?.)
                  (eq (char-after (match-end 0)) ?.))
        (setq found t)))
    found))

(defun tuned-lean--match-keyword (limit)
  "Font-lock matcher of a whole keyword before LIMIT."
  (tuned-lean--search-known tuned-lean--keyword-regexp limit))

(defun tuned-lean--match-tactic (limit)
  "Font-lock matcher of a whole tactic name before LIMIT."
  (tuned-lean--search-known tuned-lean--tactic-regexp limit))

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
    (tuned-lean--match-keyword . font-lock-keyword-face)
    (tuned-lean--match-tactic . font-lock-keyword-face)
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
