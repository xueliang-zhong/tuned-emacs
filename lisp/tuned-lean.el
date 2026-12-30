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
;; `M-.' jumps to where the name at point is declared, in this buffer or else
;; in the other `.lean' files of the project.  It reads the text only;
;; constructors, fields and library names are not found.  Evil's `C-]' does
;; the same on a name of the project, and documents syntax as `K' does
;; elsewhere, see `tuned-lean-jump-or-doc'.
;;
;; The note under the cursor (`tuned-lean-doc-hover-mode') shows the
;; signature and doc comment of a definition that is visible by the text:
;; spelled from an enclosing or opened namespace.  Imports are not followed.
;;
;; Keywords and tactic names are colored alike, and only whole: the tactics
;; are every one of Lean 4 core and the common ones of Mathlib, and the
;; `rfl' of `Eq.rfl' is not a tactic.  lean/Tuned/LeanHighlight.lean proves
;; that only a whole name is colored and that its color is its own.

;; F8 opens a window beside the source that shows the goals and macro
;; expansions at the cursor.  That one does run Lean on the file; see
;; `tuned-lean-lens'.
;;
;;; Code:

(eval-when-compile (require 'tuned-tel))

(require 'cl-lib)
(require 'imenu)
(require 'rx)
(require 'seq)
(require 'subr-x)
(require 'tuned-help)

(autoload 'tuned-lean-doc "tuned-lean-doc" nil t)
(autoload 'tuned-lean-lens "tuned-lean-lens" nil t)
(autoload 'tuned-lean-lens-auto-read "tuned-lean-lens")
(declare-function tuned-lean-doc-hover-dismiss "tuned-lean-doc")
(autoload 'tuned-lean-doc-prefetch "tuned-lean-doc")
(autoload 'tuned-lean-doc-hover-mode "tuned-lean-doc" nil t)
(declare-function xref-make "xref")
(declare-function xref-make-file-location "xref")
(declare-function xref-make-buffer-location "xref")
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

(defcustom tuned-lean-lens-auto t
  "Whether visiting a Lean file has Lean read it in the background.
The table of `tuned-lean-lens' is then ready when F8 is pressed, and is
read again after each save.  Reading a file runs it, its `#eval' lines and
its macros: turn this off to read only the buffers where F8 was pressed."
  :type 'boolean
  :group 'tuned-lean)

(defun tuned-lean--lens-later ()
  "Have Lean read this file in the background when Emacs is idle."
  (when (and tuned-lean-lens-auto
             buffer-file-name
             (not noninteractive)
             (not (file-remote-p buffer-file-name)))
    (run-with-idle-timer 1.5 nil #'tuned-lean-lens-auto-read
                         (current-buffer))))

;;; The loader of the background jobs

;; The window of F8 reads a file, `K' has the documentation table written
;; and the index of the online manual fetched: each is a job of the buffer
;; that asked, and the mode line of that buffer shows the loader of
;; `tuned-spinner' while it has one.  The theorems on the list of jobs and
;; when the loader runs are beside the functions that keep the list.

(defvar tuned-lean--jobs nil
  "The background jobs of Lean, newest first, each (BUFFER . KIND).")

(defvar-local tuned-lean--spinning nil
  "Non-nil while this buffer's mode-line loader runs for a job of Lean.")

(defun tuned-lean--jobs-begin (jobs job)
  "Return JOBS with JOB begun, once."
  (declare (ftype (function (list cons) list)))
  (cons job (remove job jobs)))

(tel-declare tuned-lean--jobs-begin
  ((jobs (list (cons buf kind))) (job (cons buf kind)))
  (list (cons buf kind)) :types (buf kind))

(defun tuned-lean--jobs-finish (jobs job)
  "Return JOBS without JOB."
  (declare (ftype (function (list cons) list)))
  (remove job jobs))

(tel-declare tuned-lean--jobs-finish
  ((jobs (list (cons buf kind))) (job (cons buf kind)))
  (list (cons buf kind)) :types (buf kind))

(defun tuned-lean--spinning-among (busy requested)
  "Return those of the buffers REQUESTED that are among those BUSY."
  (declare (ftype (function (list list) list)))
  (seq-filter (lambda (buffer) (member buffer busy)) requested))

(tel-declare tuned-lean--spinning-among
  ((busy (list buf)) (requested (list buf))) (list buf) :types (buf))

(tel-theorem spin-mem-among ((busy (list buf)) (requested (list buf))
                            (b buf))
  :types (buf)
  :prop (iff (member b (tuned-lean--spinning-among busy requested))
             (and (member b requested) (member b busy)))
  :by ((unfold tuned-lean--spinning-among) (grind)))

(tel-theorem spin-begin-spins
    ((jobs (list (cons buf kind))) (j (cons buf kind)))
  :types (buf kind)
  :prop (member (car j)
                (mapcar #'car (tuned-lean--jobs-begin jobs j)))
  :by ((unfold tuned-lean--jobs-begin) (grind)))

(tel-theorem spin-begin-idempotent
    ((jobs (list (cons buf kind))) (j (cons buf kind)))
  :types (buf kind)
  :prop (equal (tuned-lean--jobs-begin
                (tuned-lean--jobs-begin jobs j) j)
               (tuned-lean--jobs-begin jobs j))
  :by ((unfold tuned-lean--jobs-begin) (simp)))

(tel-theorem spin-finish-stops-the-last
    ((jobs (list (cons buf kind))) (j (cons buf kind)))
  :types (buf kind)
  :prop (implies (forall ((k (cons buf kind)))
                   (implies (member k jobs)
                            :then (implies (equal (car k) (car j))
                                           :then (equal k j))))
                 :then (not (member (car j)
                                    (mapcar #'car
                                            (tuned-lean--jobs-finish jobs j)))))
  :by ((intro h) (unfold tuned-lean--jobs-finish) (grind)))

(tel-theorem spin-finish-keeps-the-others
    ((jobs (list (cons buf kind))) (j (cons buf kind))
     (k (cons buf kind)))
  :types (buf kind)
  :prop (implies (and (member k jobs)
                      (not (equal k j))
                      (equal (car k) (car j)))
                 :then (member (car j)
                               (mapcar #'car
                                       (tuned-lean--jobs-finish jobs j))))
  :by ((intro h) (unfold tuned-lean--jobs-finish) (grind)))

(tel-theorem spin-finish-other-buffer
    ((jobs (list (cons buf kind))) (j (cons buf kind)) (b buf))
  :types (buf kind)
  :prop (implies (not (equal b (car j)))
                 :then (iff (member b
                                    (mapcar #'car
                                            (tuned-lean--jobs-finish jobs j)))
                            (member b (mapcar #'car jobs))))
  :by ((intro h) (unfold tuned-lean--jobs-finish) (simp-all) (grind)))

(tel-theorem spin-begin-other-buffer
    ((jobs (list (cons buf kind))) (j (cons buf kind)) (b buf))
  :types (buf kind)
  :prop (implies (not (equal b (car j)))
                 :then (iff (member b
                                    (mapcar #'car
                                            (tuned-lean--jobs-begin jobs j)))
                            (member b (mapcar #'car jobs))))
  :by ((intro h) (unfold tuned-lean--jobs-begin) (simp-all) (grind)))

(tel-theorem spin-idle-does-not-spin
    ((jobs (list (cons buf kind))) (b buf))
  :types (buf kind)
  :prop (implies (forall ((j (cons buf kind)))
                   (implies (member j jobs)
                            :then (not (equal (car j) b))))
                 :then (not (member b (mapcar #'car jobs))))
  :by ((intro h) (grind)))

(declare-function tuned-spinner-mode-line-start "tuned-spinner")
(declare-function tuned-spinner-mode-line-label "tuned-spinner")
(declare-function tuned-spinner-mode-line-stop "tuned-spinner")

(defun tuned-lean--job-sync (buffer label &optional also)
  "Make the loader of BUFFER run if it has a job, with LABEL, else stop it.
ALSO is a function the loader calls with each frame it draws, to draw the
same loader somewhere else."
  (setq tuned-lean--jobs
        (seq-filter (lambda (job) (buffer-live-p (car job))) tuned-lean--jobs))
  (when (buffer-live-p buffer)
    (let ((on (and (tuned-lean--spinning-among
                    (mapcar #'car tuned-lean--jobs) (list buffer))
                   t)))
      (with-current-buffer buffer
        (cond
         ((and on (not tuned-lean--spinning))
          (require 'tuned-spinner)
          (setq tuned-lean--spinning t)
          (apply #'tuned-spinner-mode-line-start (or label "Lean")
                 (and also (list :also also))))
         ((and on also)
          (tuned-spinner-mode-line-start (or label "Lean") :also also))
         ((and on label)
          (tuned-spinner-mode-line-label label))
         ((and (not on) tuned-lean--spinning)
          (setq tuned-lean--spinning nil)
          (tuned-spinner-mode-line-stop)))))))

(defun tuned-lean--job-begin (buffer kind label &optional also)
  "Note that BUFFER has a job of KIND, and show the loader with LABEL.
ALSO is as for `tuned-lean--job-sync'."
  (setq tuned-lean--jobs
        (tuned-lean--jobs-begin tuned-lean--jobs (cons buffer kind)))
  (tuned-lean--job-sync buffer label also))

(defun tuned-lean--job-end (buffer kind)
  "Note that the job of KIND of BUFFER is over; stop the loader if it was last."
  (setq tuned-lean--jobs
        (tuned-lean--jobs-finish tuned-lean--jobs (cons buffer kind)))
  (tuned-lean--job-sync buffer nil))

(defun tuned-lean--prefetch-later ()
  "Write the documentation table of this file's toolchain when idle."
  (when (and tuned-lean-doc-prefetch
             buffer-file-name
             (not noninteractive)
             (not (file-remote-p buffer-file-name)))
    (run-with-idle-timer 1 nil #'tuned-lean-doc-prefetch
                         (file-name-directory buffer-file-name)
                         (current-buffer))))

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

(defconst tuned-lean--declared-name-regexp
  "\\(?:«[^»\n]+»\\|[^ \t\n\r:({[,\"«»]\\)+"
  "Regexp matching the name of a declaration, such as `Foo.«a b»'.")

(defconst tuned-lean--imenu-regexp
  (concat "^[ \t]*"
          ;; An attribute on the same line as the declaration.
          "\\(?:@\\[[^]\n]*\\][ \t]*\\)?"
          ;; private, protected, noncomputable and the other modifiers.
          "\\(?:\\(?:private\\|protected\\|noncomputable\\|unsafe\\|partial\\|local\\|scoped\\|mutual\\)[ \t]+\\)*"
          "\\(\\_<" (regexp-opt tuned-lean--imenu-keywords) "\\_>\\)"
          "[ \t]+"
          "\\(" tuned-lean--declared-name-regexp "\\)")
  "Regexp matching a Lean declaration and its name.
The first group is the keyword and the second the name.")

;; The callers skip comments and strings with `syntax-ppss', so the buffer
;; must use `tuned-lean--syntax-table'.
(defun tuned-lean--map-declarations (function)
  "Call FUNCTION on each declaration in the buffer, in order.
FUNCTION takes the keyword, the name and the position of the name.  A
declaration quoted in a comment or a string is skipped."
  (save-excursion
    (save-restriction
      (widen)
      (goto-char (point-min))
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
                       (concat "[ \t]+\\(" tuned-lean--declared-name-regexp
                               "\\)"))
                  (setq name (match-string-no-properties 1)
                        position (match-beginning 1)))))
            (funcall function keyword name position)))))))

(defun tuned-lean-imenu-create-index ()
  "Return an imenu index of the Lean 4 declarations in the buffer.
Declarations are grouped by kind.  Comments and strings are skipped, so a
declaration quoted in documentation is not a tag.  Constructors and
structure fields are not listed; they are not symbols at the top level."
  (let ((table (make-hash-table :test #'equal)))
    (tuned-lean--map-declarations
     (lambda (keyword name position)
       (let ((section (gethash keyword tuned-lean--imenu-keyword-section)))
         (when (and section name)
           (puthash section
                    (cons (cons (copy-sequence name) (copy-marker position))
                          (gethash section table))
                    table)))))
    (let (index)
      (dolist (entry tuned-lean--imenu-sections)
        (let ((items (nreverse (gethash (car entry) table))))
          (when items
            (push (cons (car entry) items) index))))
      (nreverse index))))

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

;;; Character literals

(defun tuned-lean--literal-quote-p (quote)
  "Return non-nil when the `\"' at QUOTE is inside a character literal.
The literal is `\='\"\='' or `\='\\\"\='', after no character of a name
and no backslash, and not within a string."
  (let ((start (1- quote)))
    (when (eq (char-before quote) ?\\)
      (setq start (1- start)))
    (and (eq (char-after start) ?\')
         (eq (char-after (1+ quote)) ?\')
         (not (let ((before (char-before start)))
                (and before
                     (or (<= ?a before ?z) (<= ?A before ?Z)
                         (<= ?0 before ?9)
                         (memq before '(?_ ?\' ?? ?! ?\\))))))
         (not (save-match-data
                (nth 3 (save-excursion (syntax-ppss quote)))))
         ;; The quote that closed the literal before opens no other one.
         (not (and (eq (char-before start) ?\")
                   (tuned-lean--literal-quote-p (1- start)))))))

(defconst tuned-lean--syntax-propertize
  (syntax-propertize-rules
   ("\"" (0 (when (tuned-lean--literal-quote-p (match-beginning 0))
              (string-to-syntax ".")))))
  "The `syntax-propertize-function' of Lean: the quote of `\='\"\='' is no string.
Modelled by `Tuned.LeanJump.inString'.")

(defun tuned-lean--use-font-lock ()
  "Color the current buffer as Lean source."
  (setq-local font-lock-defaults
              `(,tuned-lean--font-lock-keywords
                nil nil nil
                (font-lock-syntactic-face-function
                 . tuned-lean--font-lock-syntactic-face))))

(defun tuned-lean--use-syntax ()
  "Read the current buffer with the syntax of Lean."
  (set-syntax-table tuned-lean--syntax-table)
  (setq-local syntax-propertize-function tuned-lean--syntax-propertize)
  (setq-local parse-sexp-lookup-properties t))

;;; Jump to a declaration

;; `M-.' and Evil's `C-]' ask xref, and this backend answers from the text
;; alone: the declarations of the buffer, then those of the other `.lean'
;; files of the project.  lean/Tuned/LeanJump.lean models the cutting of a
;; name, the scopes and the choice among declarations.
;;
;; A declaration is a list (FULL PLACE NAMESPACE): its full name as a list
;; of parts, where it is, and whether it is a `namespace' line.

(defconst tuned-lean--scope-regexp
  (concat "^[ \t]*"
          "\\(?:@\\[[^]\n]*\\][ \t]*\\)?"
          "\\(?:\\(?:public\\|private\\|protected\\|noncomputable\\|unsafe\\|meta\\|local\\|scoped\\)[ \t]+\\)*"
          "\\(\\_<" (regexp-opt '("namespace" "section" "mutual" "end")) "\\_>\\)"
          "\\(?:[ \t]+\\(\\(?:«[^»\n]*»\\|[^ \t\n\r:({[,\"«»-]\\)+\\)\\)?")
  "Regexp matching a line that opens or closes a Lean scope.
The first group is the keyword and the second the name, if any.")

(defconst tuned-lean--name-regexp
  "\\(?:«[^»\n]*»\\|[[:alnum:]_'!?.₀-₉ₐ-ₜᵢ-ᵪ]\\)+"
  "Regexp matching a Lean name, its dots and `«...»' parts included.")

(defconst tuned-lean--open-regexp
  "^[ \t]*open\\_>\\([^\n]*\\)"
  "Regexp matching a line that opens namespaces.
The group is the rest of the line.")

(defun tuned-lean--open-names (rest)
  "Return (NAMES . IN) for REST, what follows `open' on its line.
NAMES are lists of parts; IN is non-nil for `open ... in'.  `open scoped'
opens notations only, so it has no names."
  (let ((words (split-string (replace-regexp-in-string "--.*\\'" "" rest)
                             "[ \t\r]+" t))
        names)
    (unless (equal (car words) "scoped")
      (let ((left words))
        (while (and left
                    (not (member (car left) '("in" "hiding" "renaming")))
                    (not (string-prefix-p "(" (car left))))
          (push (tuned-lean--name-parts (pop left)) names))))
    (cons (delq nil (nreverse names)) (and (member "in" words) t))))

(defun tuned-lean--name-parts (name)
  "Return the parts of NAME, cut at the dots outside `«...»'.
Modelled by `Tuned.LeanJump.parts'."
  (let ((start 0)
        parts)
    (while (string-match "«[^»]*»?\\|[^.«]+" name start)
      (push (match-string 0 name) parts)
      (setq start (match-end 0)))
    (nreverse parts)))

(defun tuned-lean--events ()
  "Return the scope and declaration events of the buffer, in order.
An event is (POSITION push FRAMES), (POSITION pop COUNT) or
\(POSITION decl NAME NAMESPACE).  A frame is a part of a namespace name,
or nil for a section or `mutual'."
  (let (events)
    (tuned-lean--map-declarations
     (lambda (keyword name position)
       ;; The scope lines below declare the namespaces.
       (unless (member keyword '("namespace" "section"))
         (push (list position 'decl (tuned-lean--name-parts name) nil)
               events))))
    (save-excursion
      (save-restriction
        (widen)
        (goto-char (point-min))
        (while (re-search-forward tuned-lean--scope-regexp nil t)
          (let* ((keyword (match-string-no-properties 1))
                 (start (match-beginning 1))
                 (end (match-end 0))
                 (name (match-string-no-properties 2))
                 (position (match-beginning 2))
                 (parts (and name (tuned-lean--name-parts name)))
                 (state (save-match-data
                          (save-excursion (syntax-ppss start)))))
            (unless (or (nth 3 state) (nth 4 state))
              ;; A scope changes at the end of its line, so that point on
              ;; the name of `end Foo' is still inside Foo.
              (pcase keyword
                ("namespace"
                 (when parts
                   (push (list position 'decl parts t) events)
                   (push (list end 'push parts) events)))
                ("end"
                 (push (list end 'pop (max 1 (length parts))) events))
                (_
                 (push (list end 'push
                             (make-list (if (equal keyword "section")
                                            (max 1 (length parts))
                                          1)
                                        nil))
                       events)))))))
      (save-restriction
        (widen)
        (goto-char (point-min))
        (while (re-search-forward tuned-lean--open-regexp nil t)
          (let ((start (match-beginning 0))
                (end (match-end 0))
                (rest (match-string-no-properties 1)))
            (unless (save-match-data
                      (save-excursion
                        (let ((state (syntax-ppss start)))
                          (or (nth 3 state) (nth 4 state)))))
              (let ((opened (tuned-lean--open-names rest)))
                (when (car opened)
                  (push (list end 'open (car opened) (cdr opened))
                        events))))))))
    (sort (nreverse events)
          (lambda (a b) (< (car a) (car b))))))

(defun tuned-lean--walk (events)
  "Return (DECLARATIONS . SCOPE) of EVENTS.
DECLARATIONS are in order, their places the event positions, and SCOPE is
the namespace parts still open at the end.  A name that starts with
`_root_' ignores the scope.  Modelled by `Tuned.LeanJump.walk' and
`Tuned.LeanJump.run'."
  (let (stack declarations)
    (pcase-dolist (`(,position ,kind ,data ,namespace) events)
      (pcase kind
        ('push (setq stack (append stack data)))
        ('pop (setq stack (butlast stack data)))
        ('decl
         (push (list (if (equal (car data) "_root_")
                         (cdr data)
                       (append (delq nil (copy-sequence stack)) data))
                     position namespace)
               declarations))))
    (cons (nreverse declarations) (delq nil (copy-sequence stack)))))

(defun tuned-lean--opened (events)
  "Return the namespaces still opened at the end of EVENTS.
An `open' lasts as long as the section or namespace it is in, and an
`open ... in' until the declaration after the next one.  Modelled by
`Tuned.LeanJump.orun'."
  (let ((depth 0)
        opened)
    ;; An entry is (DEPTH NAME LIFE), LIFE nil, `fresh' or `used'.
    (pcase-dolist (`(,_ ,kind ,data ,flag) events)
      (pcase kind
        ('push (setq depth (+ depth (length data))))
        ('pop (setq depth (max 0 (- depth data))
                    opened (seq-filter (lambda (o) (<= (car o) depth))
                                       opened)))
        ('decl (setq opened
                     (delq nil
                           (mapcar (lambda (o)
                                     (pcase (nth 2 o)
                                       ('fresh (list (car o) (cadr o) 'used))
                                       ('used nil)
                                       (_ o)))
                                   opened))))
        ('open (setq opened
                     (append opened
                             (mapcar (lambda (name)
                                       (list depth name (and flag 'fresh)))
                                     data))))))
    (mapcar #'cadr opened)))

(defun tuned-lean--nearest (parts scope declarations)
  "Return the DECLARATIONS named PARTS from the nearest namespace of SCOPE."
  (cl-loop for k from (length scope) downto 0
           for full = (append (take k scope) parts)
           thereis (seq-filter (lambda (d) (equal (car d) full)) declarations)))

(defun tuned-lean--visible (parts scope opened declarations)
  "Return the DECLARATIONS that PARTS names visibly inside SCOPE.
The name must be spelled out from an enclosing namespace, or from one of
OPENED; the nearest enclosing one wins.  Namespace lines are left out.
Modelled by `Tuned.LeanJump.visible'."
  (let ((real (seq-remove (lambda (d) (nth 2 d)) declarations)))
    (or (tuned-lean--nearest parts scope real)
        (let ((wanted (cl-loop
                       for k from 0 to (length scope)
                       append (mapcar (lambda (name)
                                        (append (take k scope) name parts))
                                      opened))))
          (seq-filter (lambda (d) (member (car d) wanted)) real)))))

(defun tuned-lean--resolve (parts scope declarations)
  "Return the DECLARATIONS that the name PARTS means inside SCOPE.
The nearest enclosing namespace that has the name wins; otherwise every
full name ending in PARTS is returned.  Namespace lines are returned only
when nothing else is.  Modelled by `Tuned.LeanJump.resolve'."
  (let* ((length (length parts))
         (hits (or (tuned-lean--nearest parts scope declarations)
                   (seq-filter
                    (lambda (d)
                      (and (>= (length (car d)) length)
                           (equal (last (car d) length) parts)))
                    declarations))))
    (or (seq-remove (lambda (d) (nth 2 d)) hits)
        hits)))

(defun tuned-lean--attempts (parts)
  "Return the names to look up for PARTS, in order.
When the first part starts with a small letter the name may be a field of
a local, as `chars' of `p.chars'.  Modelled by `Tuned.LeanJump.attempts'."
  (when parts
    (cons parts
          (and (cdr parts)
               (<= ?a (aref (car parts) 0) ?z)
               (list (last parts))))))

(defun tuned-lean--lookup (parts scope sources)
  "Return the declarations the name PARTS means inside SCOPE.
SOURCES are functions returning declarations, the nearest first; one is
called only when those before it lack the whole name.  Modelled by
`Tuned.LeanJump.lookup'."
  (cl-loop for name in (tuned-lean--attempts parts)
           thereis (cl-loop for source in sources
                            thereis (tuned-lean--resolve
                                     name scope (funcall source)))))

(defun tuned-lean--buffer-declarations (&optional file)
  "Return the declarations of the current buffer, placed as xref locations.
FILE is where the text comes from when the buffer does not visit it."
  (mapcar
   (lambda (declaration)
     (pcase-let ((`(,full ,position ,namespace) declaration))
       (list full
             (save-excursion
               (save-restriction
                 (widen)
                 (goto-char position)
                 (xref-make
                  (buffer-substring-no-properties (line-beginning-position)
                                                  (line-end-position))
                  (if (or file buffer-file-name)
                      (xref-make-file-location
                       (or file buffer-file-name)
                       (line-number-at-pos position t)
                       (- position (line-beginning-position)))
                    (xref-make-buffer-location (current-buffer) position)))))
             namespace)))
   (car (tuned-lean--walk (tuned-lean--events)))))

(defun tuned-lean--project-root ()
  "Return the root of the Lean project of the current buffer, or nil.
It is the nearest directory with a lakefile, or else the Git root.  A
home directory is not a project, even with a repository of dot files."
  (and buffer-file-name
       (not (file-remote-p buffer-file-name))
       (let ((root (or (locate-dominating-file
                        buffer-file-name
                        (lambda (directory)
                          (or (file-exists-p
                               (expand-file-name "lakefile.toml" directory))
                              (file-exists-p
                               (expand-file-name "lakefile.lean" directory)))))
                       (locate-dominating-file buffer-file-name ".git"))))
         (and root
              (not (file-equal-p root "~"))
              root))))

(defun tuned-lean--project-files ()
  "Return the other `.lean' files of the project of the current buffer.
Hidden directories, `.lake' with the packages among them, are left out."
  (when-let* ((root (tuned-lean--project-root)))
    (let ((own (file-truename buffer-file-name)))
      (seq-remove
       (lambda (file)
         (or (string-prefix-p "." (file-name-nondirectory file))
             (equal (file-truename file) own)))
       (directory-files-recursively
        root "\\.lean\\'" nil
        (lambda (directory)
          (not (string-prefix-p "." (file-name-nondirectory directory)))))))))

(defun tuned-lean--file-declarations (file word)
  "Return the declarations of FILE, or nil when it does not mention WORD.
A buffer that visits FILE is read instead of the disk, so that unsaved
edits count.  WORD nil reads every file."
  (let ((buffer (get-file-buffer file)))
    (if buffer
        (with-current-buffer buffer
          (with-syntax-table tuned-lean--syntax-table
            (tuned-lean--buffer-declarations)))
      (with-temp-buffer
        (insert-file-contents file)
        (when (or (null word)
                  (save-excursion (search-forward word nil t)))
          (tuned-lean--use-syntax)
          (tuned-lean--buffer-declarations file))))))

(defun tuned-lean--definitions (identifier)
  "Return the xref items for the declarations IDENTIFIER names."
  (let* ((parts (tuned-lean--name-parts identifier))
         ;; Every name tried ends in this part, so a file without it has
         ;; nothing to offer.
         (word (car (last parts)))
         (files 'unread)
         (scope (cdr (tuned-lean--walk
                      (seq-take-while (lambda (event) (<= (car event) (point)))
                                      (tuned-lean--events))))))
    (mapcar
     #'cadr
     (tuned-lean--lookup
      parts scope
      (list #'tuned-lean--buffer-declarations
            (lambda ()
              (when (eq files 'unread)
                (setq files (mapcan (lambda (file)
                                      (tuned-lean--file-declarations file word))
                                    (tuned-lean--project-files))))
              files))))))

(defun tuned-lean--name-bounds ()
  "Return (START . END) of the whole dotted name at or before point, or nil."
  (save-excursion
    (let ((point (point))
          found)
      (goto-char (line-beginning-position))
      (while (and (not found)
                  (re-search-forward tuned-lean--name-regexp
                                     (line-end-position) t))
        (when (<= (match-beginning 0) point (match-end 0))
          (setq found (cons (match-beginning 0) (match-end 0)))))
      (when found
        ;; The dot of `.mk' or of `h.' is no part of the name, and the
        ;; marks of `!b' belong to the operator.
        (goto-char (car found))
        (skip-chars-forward ".!?'" (cdr found))
        (setq found (cons (point) (cdr found)))
        (goto-char (cdr found))
        (skip-chars-backward "." (car found))
        (and (< (car found) (point))
             (cons (car found) (point)))))))

(defun tuned-lean--name-at-point ()
  "Return the whole dotted name at or just before point, or nil."
  (when-let* ((bounds (tuned-lean--name-bounds)))
    (buffer-substring-no-properties (car bounds) (cdr bounds))))

(defun tuned-lean--xref-backend ()
  "Return the xref backend of Lean buffers."
  'tuned-lean)

(cl-defmethod xref-backend-identifier-at-point ((_backend (eql 'tuned-lean)))
  "Return the Lean name at point."
  (tuned-lean--name-at-point))

(cl-defmethod xref-backend-definitions ((_backend (eql 'tuned-lean)) identifier)
  "Return where IDENTIFIER is declared."
  (tuned-lean--definitions identifier))

(cl-defmethod xref-backend-identifier-completion-table
  ((_backend (eql 'tuned-lean)))
  "Return the full names declared in the buffer and in its project."
  (delete-dups
   (mapcar (lambda (declaration)
             (string-join (car declaration) "."))
           (append (tuned-lean--buffer-declarations)
                   (mapcan (lambda (file)
                             (tuned-lean--file-declarations file nil))
                           (tuned-lean--project-files))))))

;;; What the note under the cursor shows of a definition

;; The note is shown on every rest of the cursor, so the files are not read
;; again while they stay as they were.  A declaration of this index is
;; (FULL (SOURCE . POSITION) NAMESPACE), SOURCE a file or a buffer.

(defconst tuned-lean--files-ttl 10
  "Seconds the list of the files of a project is kept.")

(defconst tuned-lean--signature-lines 12
  "The most lines of a signature the note shows.")

(defvar tuned-lean--index (make-hash-table :test #'equal)
  "Hash table from a file to (STAMP . DECLARATIONS).")

(defvar tuned-lean--file-lists (make-hash-table :test #'equal)
  "Hash table from a project root to (TIME . FILES).")

(defvar-local tuned-lean--own-index nil
  "(TICK EVENTS DECLARATIONS) of this buffer.")

(defun tuned-lean--own-index ()
  "Return (EVENTS DECLARATIONS) of the current buffer, kept until an edit."
  (let ((tick (buffer-chars-modified-tick)))
    (unless (eql tick (car tuned-lean--own-index))
      (let ((events (tuned-lean--events)))
        (setq tuned-lean--own-index
              (list tick events
                    (mapcar (lambda (d)
                              (list (car d)
                                    (cons (current-buffer) (nth 1 d))
                                    (nth 2 d)))
                            (car (tuned-lean--walk events)))))))
    (cdr tuned-lean--own-index)))

(defun tuned-lean--indexed (file)
  "Return the declarations of FILE, reading it only when it changed.
A buffer that visits FILE is read instead of the disk."
  (let ((buffer (get-file-buffer file)))
    (if buffer
        (with-current-buffer buffer
          (with-syntax-table tuned-lean--syntax-table
            (cadr (tuned-lean--own-index))))
      (when-let* ((attributes (file-attributes file)))
        (let ((stamp (list (file-attribute-modification-time attributes)
                           (file-attribute-size attributes)))
              (kept (gethash file tuned-lean--index)))
          (if (equal stamp (car kept))
              (cdr kept)
            (let ((declarations
                   (with-temp-buffer
                     (insert-file-contents file)
                     (tuned-lean--use-syntax)
                     (mapcar (lambda (d)
                               (list (car d) (cons file (nth 1 d)) (nth 2 d)))
                             (car (tuned-lean--walk (tuned-lean--events)))))))
              (puthash file (cons stamp declarations) tuned-lean--index)
              declarations)))))))

(defun tuned-lean--listed-files ()
  "Return `tuned-lean--project-files', kept for a few seconds."
  (when-let* ((root (tuned-lean--project-root)))
    (let* ((key (cons root buffer-file-name))
           (kept (gethash key tuned-lean--file-lists)))
      (if (and kept (< (- (float-time) (car kept)) tuned-lean--files-ttl))
          (cdr kept)
        (cdr (puthash key (cons (float-time) (tuned-lean--project-files))
                      tuned-lean--file-lists))))))

(defun tuned-lean--signature-length (text)
  "Return how much of TEXT, a declaration and what follows, is its head.
It ends before the first `:=', `where', blank line, match arm or line at
the margin that is outside brackets.  Modelled by
`Tuned.LeanJump.sigLen'."
  (let ((size (length text))
        (depth 0)
        (i 0)
        word done)
    (cl-flet ((id-char-p (c)
                (or (<= ?a c ?z) (<= ?A c ?Z) (<= ?0 c ?9)
                    (memq c '(?_ ?\' ?? ?!)))))
      (while (and (not done) (< i size))
        (let ((c (aref text i)))
          (if (and (= depth 0)
                   (pcase c
                     (?: (and (< (1+ i) size) (eq (aref text (1+ i)) ?=)))
                     (?w (and (not word)
                              (<= (+ i 5) size)
                              (string= (substring text i (+ i 5)) "where")
                              (not (and (< (+ i 5) size)
                                        (id-char-p (aref text (+ i 5)))))))
                     (?\n (let ((j (1+ i)))
                            (if (and (< j size) (memq (aref text j) '(?\s ?\t)))
                                (progn
                                  (while (and (< j size)
                                              (memq (aref text j) '(?\s ?\t)))
                                    (setq j (1+ j)))
                                  (or (= j size)
                                      (memq (aref text j) '(?\n ?|))))
                              t)))))
              (setq done t)
            (cond ((memq c '(?\( ?\[ ?{ ?⟨ ?⦃)) (setq depth (1+ depth)))
                  ((memq c '(?\) ?\] ?} ?⟩ ?⦄)) (setq depth (max 0 (1- depth)))))
            (setq word (and (id-char-p c) t)
                  i (1+ i))))))
    i))

(defun tuned-lean--doc-before (position)
  "Return the text of the `/--' comment before POSITION, or nil.
Attributes and other comments may stand between them."
  (save-excursion
    (goto-char position)
    (let (doc done)
      (while (not done)
        (skip-chars-backward " \t\r\n")
        (let* ((end (point))
               (state (and (> end (point-min))
                           (save-excursion (syntax-ppss (1- end))))))
          (cond
           ((and state (nth 4 state))
            (goto-char (nth 8 state))
            (when (looking-at "/--")
              (setq done t
                    doc (string-trim
                         (string-remove-suffix
                          "-/" (buffer-substring-no-properties
                                (+ (point) 3) end))))))
           ((and (eq (char-before) ?\])
                 (progn (beginning-of-line)
                        (looking-at-p "[ \t]*@\\["))))
           (t (setq done t)))))
      doc)))

(defun tuned-lean--head-at (position)
  "Return (SIGNATURE . DOC) of the declaration whose name is at POSITION."
  (save-excursion
    (save-restriction
      (widen)
      (goto-char position)
      (beginning-of-line)
      (let* ((text (buffer-substring-no-properties
                    (point) (min (point-max) (+ (point) 4000))))
             (head (string-trim-right
                    (substring text 0 (tuned-lean--signature-length text))))
             (lines (split-string head "\n")))
        (cons (if (> (length lines) tuned-lean--signature-lines)
                  (concat (string-join (take tuned-lean--signature-lines lines)
                                       "\n")
                          " …")
                head)
              (tuned-lean--doc-before (point)))))))

(defun tuned-lean--head (place)
  "Return (SIGNATURE . DOC) of the declaration at PLACE of the index."
  (pcase-let ((`(,source . ,position) place))
    (cond
     ((bufferp source)
      (with-current-buffer source
        (with-syntax-table tuned-lean--syntax-table
          (tuned-lean--head-at position))))
     (t (with-temp-buffer
          (insert-file-contents source)
          (tuned-lean--use-syntax)
          (tuned-lean--head-at position))))))

(defun tuned-lean--definition-at-point ()
  "Return (SPAN NAME INFO) for the visible definition named at point, or nil.
SPAN is the name's (START . END), INFO a plist of :signature, :doc and
:more, how many other declarations have the name.  Nothing in a comment or
a string is a name, and a declaration is not shown on its own line."
  (when-let* ((bounds (tuned-lean--name-bounds))
              ((< (point) (cdr bounds)))
              ((let ((state (save-excursion (syntax-ppss))))
                 (not (or (nth 3 state) (nth 4 state))))))
    (let ((name (buffer-substring-no-properties (car bounds) (cdr bounds))))
      (when-let* ((found (tuned-lean--visible-here
                          (tuned-lean--name-parts name))))
        (let ((head (tuned-lean--head (nth 1 (car found)))))
          (list bounds name
                (list :signature (car head) :doc (cdr head)
                      :more (1- (length found)))))))))

(defun tuned-lean--visible-here (parts)
  "Return the declarations PARTS names visibly at point, but not on its line.
Those of the buffer come first; the other files are asked only when it has
none."
  (let* ((own (tuned-lean--own-index))
         (events (seq-take-while (lambda (e) (<= (car e) (point)))
                                 (car own)))
         (scope (cdr (tuned-lean--walk events)))
         (opened (tuned-lean--opened events))
         (hits (or (tuned-lean--visible parts scope opened (cadr own))
                   (tuned-lean--visible
                    parts scope opened
                    (mapcan (lambda (file)
                              (copy-sequence (tuned-lean--indexed file)))
                            (tuned-lean--listed-files))))))
    (seq-remove (lambda (d)
                  (and (eq (car (nth 1 d)) (current-buffer))
                       (<= (line-beginning-position) (cdr (nth 1 d))
                           (line-end-position))))
                hits)))

;;; `C-]' and the note: a definition, or syntax

;; `K' explains syntax and Lean's own names, `C-]' jumps to the names of the
;; project.  One word can be both, as a `def left' beside the tactic `left',
;; so where the word stands decides.  `C-]' and the note ask the same
;; question, so they never disagree.

(declare-function tuned-lean-doc "tuned-lean-doc")
(declare-function tuned-lean-doc--category "tuned-lean-doc")
(declare-function tuned-lean-doc--entries "tuned-lean-doc")
(declare-function tuned-lean-doc--hover-table "tuned-lean-doc")
(declare-function tuned-lean-doc--read "tuned-lean-doc")
(declare-function tuned-lean-doc--token-at "tuned-lean-doc")
(declare-function evil-define-key* "evil-core")
(declare-function evil-set-command-property "evil-common")
(defvar xref-prompt-for-identifier)

(tel-type lean-jump-meaning (member definition syntax))

(defun tuned-lean--meaning (name declaring reserved head known visible)
  "Return `definition' or `syntax', what the word at point means.
NAME: point is on a name.  DECLARING: a declaration keyword stands before
it.  RESERVED: it is a keyword.  HEAD: it stands where a tactic begins.
KNOWN: `K' has documentation for it.  VISIBLE: a definition of the project
is visible under it."
  (declare (ftype (function (boolean boolean boolean boolean boolean boolean) (member definition syntax))))
  (cond ((not name) 'syntax)
        (declaring 'definition)
        (reserved 'syntax)
        ((and head known) 'syntax)
        (visible 'definition)
        (known 'syntax)
        (t 'definition)))

(tel-declare tuned-lean--meaning
  ((name bool) (declaring bool) (reserved bool) (head bool)
   (known bool) (visible bool))
  lean-jump-meaning)

(tel-theorem lean-jump-no-name-is-syntax
    ((declaring bool) (reserved bool) (head bool) (known bool)
     (visible bool))
  :prop (equal (tuned-lean--meaning nil declaring reserved head known visible)
               'syntax)
  :by ((unfold tuned-lean--meaning) (simp-all)))

(tel-theorem lean-jump-keyword-is-syntax
    ((name bool) (declaring bool) (reserved bool) (head bool)
     (known bool) (visible bool))
  :prop (implies (and (not declaring)
                      reserved)
                 :then (equal (tuned-lean--meaning name declaring reserved head known visible)
                              'syntax))
  :by ((intro h) (unfold tuned-lean--meaning) (simp-all)))

(tel-theorem lean-jump-tactic-head-is-syntax
    ((name bool) (declaring bool) (reserved bool) (head bool)
     (known bool) (visible bool))
  :prop (implies (and (not declaring)
                      head known)
                 :then (equal (tuned-lean--meaning name declaring reserved head known visible)
                              'syntax))
  :by ((intro h) (unfold tuned-lean--meaning) (simp-all)))

(tel-theorem lean-jump-visible-definition-wins
    ((name bool) (declaring bool) (reserved bool) (head bool)
     (known bool) (visible bool))
  :prop (implies (and name
                      (not reserved)
                      (not head)
                      visible)
                 :then (equal (tuned-lean--meaning name declaring reserved head known visible)
                              'definition))
  :by ((intro h) (unfold tuned-lean--meaning) (simp-all)))

(tel-theorem lean-jump-jump-kept
    ((name bool) (declaring bool) (reserved bool) (head bool)
     (known bool) (visible bool))
  :prop (implies (and name (not reserved) (not known))
                 :then (equal (tuned-lean--meaning name declaring reserved head known visible)
                              'definition))
  :by ((intro h) (unfold tuned-lean--meaning) (simp-all)))

(tel-theorem lean-jump-syntax-has-a-reason
    ((name bool) (declaring bool) (reserved bool) (head bool)
     (known bool) (visible bool))
  :prop (implies (equal (tuned-lean--meaning name declaring reserved head known visible)
                        'syntax)
                 :then (or (not name) reserved known))
  :by ((intro h) (unfold tuned-lean--meaning :at h) (simp-all) (grind)))

(tel-theorem lean-jump-known-is-syntax
    ((name bool) (declaring bool) (reserved bool) (head bool)
     (known bool) (visible bool))
  :prop (implies (and name (not declaring) (not reserved)
                      (not visible) known)
                 :then (equal (tuned-lean--meaning name declaring reserved head known visible)
                              'syntax))
  :by ((intro h) (unfold tuned-lean--meaning) (simp-all)))

(defun tuned-lean--known-word-p (name)
  "Return non-nil when `K' has documentation for the word NAME at point.
Without a table, the keywords and tactics stand for it."
  (require 'tuned-lean-doc)
  (let ((file (tuned-lean-doc--hover-table)))
    (if (not file)
        (and (or (member name tuned-lean--tactics)
                 (member name tuned-lean--types))
             t)
      (pcase-let* ((`(,rows ,tokens ,longest) (tuned-lean-doc--read file))
                   (line (buffer-substring-no-properties
                          (line-beginning-position) (line-end-position)))
                   (span (tuned-lean-doc--token-at
                          tokens longest line
                          (- (point) (line-beginning-position)))))
        (and span
             (tuned-lean-doc--entries
              rows (substring line (car span) (cdr span))
              (tuned-lean-doc--category))
             t)))))

(defun tuned-lean--meaning-at-point ()
  "Return `definition' or `syntax', what the word at point means."
  (require 'tuned-lean-doc)
  (let ((bounds (tuned-lean--name-bounds)))
    (if (not (and bounds (< (point) (cdr bounds))))
        'syntax
      (let ((name (buffer-substring-no-properties (car bounds) (cdr bounds)))
            (before (buffer-substring-no-properties
                     (line-beginning-position) (car bounds))))
        (tuned-lean--meaning
         t
         (string-match-p
          (concat "\\_<" (regexp-opt tuned-lean--imenu-keywords)
                  "[ \t]+\\'")
          before)
         (member name tuned-lean--keywords)
         (and (string-match-p
               ;; The start of a line or bullet, after `by', `;', `<;>', `=>'
               ;; or `|', or after a tactic that takes a tactic.
               (concat "\\(?:\\`[ \t]*\\(?:·[ \t]*\\)?"
                       "\\|\\(?:\\_<"
                       (regexp-opt '("by" "try" "repeat" "all_goals"
                                     "any_goals" "focus"))
                       "\\_>\\|;\\|<;>\\|=>\\||\\)[ \t]*\\)\\'")
               before)
              (equal (tuned-lean-doc--category) "tactic"))
         (tuned-lean--known-word-p name)
         (tuned-lean--visible-here (tuned-lean--name-parts name)))))))

(defun tuned-lean-jump-or-doc (&optional prompt)
  "Jump to the definition named at point, or document the syntax there.
With PROMPT, a prefix argument, ask for a name and jump to it.  `M-.' jumps
always, and `K' documents always."
  (interactive "P")
  (if (or prompt (eq (tuned-lean--meaning-at-point) 'definition))
      (let ((xref-prompt-for-identifier (and prompt t)))
        (call-interactively #'xref-find-definitions))
    (tuned-lean-doc)))

;;;###autoload
(define-derived-mode tuned-lean-mode prog-mode "Lean 4"
  "Major mode for editing Lean 4 source.
This mode highlights the source; it starts no language server or build.
`K' shows the documentation of the syntax at point, and resting the
cursor on it shows a short note.  The syntax table handles nested
`/- ... -/' comments and `--' line comments.  Imenu lists the declarations
in the buffer, grouped by kind.
`\\[xref-find-definitions]' jumps to where the name at point is declared,
in the buffer or in another file of the project.
`\\[tuned-lean-lens]' shows the goals and macro expansions at the cursor."
  :syntax-table tuned-lean--syntax-table
  :group 'tuned-lean
  (setq-local syntax-propertize-function tuned-lean--syntax-propertize)
  (setq-local evil-lookup-func #'tuned-lean-doc)
  (tuned-lean--prefetch-later)
  (tuned-lean--lens-later)
  (when (and tuned-lean-doc-hover (not noninteractive))
    (tuned-lean-doc-hover-mode 1))
  (setq-local comment-start "--")
  (setq-local comment-start-skip "--+[ \t]*")
  (setq-local comment-end "")
  (setq-local comment-use-syntax t)
  (tuned-lean--use-font-lock)
  (setq-local imenu-create-index-function
              #'tuned-lean-imenu-create-index)
  (add-hook 'xref-backend-functions #'tuned-lean--xref-backend nil t)
  (setq-local indent-tabs-mode nil))

(tuned-help-bind tuned-lean-mode-map)
;; Over the global F8, in Lean buffers only.
(keymap-set tuned-lean-mode-map "<f8>" #'tuned-lean-lens)

(defun tuned-lean-escape ()
  "Take the note under the cursor away, then do what ESC does.
The note stays away while the cursor stays on its word."
  (interactive)
  (when (featurep 'tuned-lean-doc)
    (tuned-lean-doc-hover-dismiss))
  (if (fboundp 'evil-force-normal-state)
      (call-interactively #'evil-force-normal-state)
    (keyboard-quit)))

(with-eval-after-load 'evil
  (evil-define-key* '(normal motion insert visual) tuned-lean-mode-map
    (kbd "<escape>") #'tuned-lean-escape)
  ;; A jump list entry, so that `C-o' comes back.
  (evil-set-command-property 'tuned-lean-jump-or-doc :jump t)
  (evil-define-key* '(normal motion) tuned-lean-mode-map
    (kbd "C-]") #'tuned-lean-jump-or-doc))

;;;###autoload
(add-to-list 'auto-mode-alist '("\\.lean\\'" . tuned-lean-mode) t)

(provide 'tuned-lean)
;;; tuned-lean.el ends here
