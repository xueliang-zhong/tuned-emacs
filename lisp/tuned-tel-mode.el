;;; tuned-tel-mode.el --- tel forms: highlighting, imenu, Lean, manual  -*- lexical-binding: t; -*-

;; Author: Xueliang Zhong
;; Version: 0.1.0
;; Package-Requires: ((emacs "30.1") (tuned-async "0.1.0") (tuned-lean-doc "0.1.0"))
;; Keywords: lisp, languages

;;; Commentary:

;; `tuned-tel-mode' is a minor mode for Emacs Lisp files with the theorems of
;; tel (https://github.com/xueliang-zhong/theorems-in-emacs-lisp) beside the
;; code.  It is on in every Emacs Lisp file, and changes nothing in one
;; without tel forms.
;;
;; - The tel forms, their names, options, types, statement words, tactics and
;;   the constructors that name the cases of a proof are highlighted.
;; - Imenu lists the theorems, types and relations beside the definitions.
;; - F8 shows the Lean 4 that `tel emit' makes of the buffer, at the form
;;   point is in.  F8 or q closes it.
;; - K on a tactic or a case of a proof, or on a type, opens its page in the online
;;   Lean reference manual.  On another word of tel, K opens tel's own
;;   documentation at that word.
;; - When the cursor rests on a word of tel, a line in the echo area says
;;   what it is and what K opens.
;;
;; In a file without tel forms F8 and K do what they did before.
;;
;; The pure decisions below are proved here, with tel itself; there is no
;; Lean model elsewhere.  The mode also reads its own source: this file is
;; one of its tests.

;;; Code:

(eval-when-compile (require 'tuned-tel))

(require 'tuned-async)
(require 'seq)
(require 'eldoc)

(declare-function tuned-lean-doc--open "tuned-lean-doc")
(declare-function tuned-lean-mode "tuned-lean")
(declare-function evil-define-key* "evil-core")
(declare-function evil-normalize-keymaps "evil-core")
(defvar imenu--index-alist)
(defvar tuned-elisp-doc-at-functions)
(defvar tuned-tel-mode)
(defvar tuned-elisp-doc-hover-mode)
(defvar tuned-lean-doc-hover-at-function)
(defvar tuned-lean-doc-hover-body-function)
(declare-function tuned-lean-doc-hover-mode "tuned-lean-doc")

(defgroup tuned-tel-mode nil
  "Editing tel theorems."
  :group 'lisp
  :prefix "tuned-tel-mode-")

(defcustom tuned-tel-mode-auto t
  "Whether Emacs Lisp files turn `tuned-tel-mode' on."
  :type 'boolean)

(defcustom tuned-tel-mode-program
  (expand-file-name "~/workspace/theorems-in-emacs-lisp/bin/tel")
  "The `tel' command.  When there is no such file, `tel' on the path."
  :type 'file)

;; ============================================================
;; The words, and what each one is
;; ============================================================

(defun tuned-tel-mode--tactics ()
  "Return the tactics of tel's proofs."
  (declare (ftype (function () list)))
  (list "intro" "induction" "cases" "fun-induction" "fun-cases"
        "mutual-induction" "by-cases" "have" "obtain" "split" "unfold"
        "generalize" "subst" "revert" "funext" "show" "simp" "simp-only"
        "simp-all" "simpa" "rw" "grind" "omega" "decide" "exact" "apply"
        "exists" "constructor" "left" "right" "rfl" "trivial" "assumption"
        "contradiction" "exfalso" "congr" "goal" "all-goals" "same-eval"
        "lean" "hole"))
(tel-declare tuned-tel-mode--tactics () (list string))

(defun tuned-tel-mode--types ()
  "Return the type names of tel."
  (declare (ftype (function () list)))
  (list "nat" "int" "bool" "string" "list" "cons" "null" "function" "prop"
        "expr" "struct"))
(tel-declare tuned-tel-mode--types () (list string))

(defun tuned-tel-mode--operators ()
  "Return the words that only statements have."
  (declare (ftype (function () list)))
  (list "implies" "iff" "forall" "exists" "divides" "distinct-p" "sorted-p"
        "permutation-p" "prefix-p" "suffix-p" "subsequence-p" "the" "lean"))
(tel-declare tuned-tel-mode--operators () (list string))

(defun tuned-tel-mode--forms ()
  "Return the forms of tel."
  (declare (ftype (function () list)))
  (list "tel-declare" "tel-theorem" "tel-type" "tel-relation" "tel-lean"))
(tel-declare tuned-tel-mode--forms () (list string))

(defun tuned-tel-mode--options ()
  "Return the options of tel's forms and tactics."
  (declare (ftype (function () list)))
  (list ":prop" ":by" ":by-lean" ":requires" ":termination-by" ":using"
        ":types" ":loops" ":locals" ":generalizing" ":at" ":as" ":from"
        ":then" ":other" "<-"))
(tel-declare tuned-tel-mode--options () (list string))

(defun tuned-tel-mode--constructors ()
  "Return the constructors of Lean's types that name the cases of a proof."
  (declare (ftype (function () list)))
  (list "inl" "inr" "zero" "succ" "nil" "cons" "some" "t"))
(tel-declare tuned-tel-mode--constructors () (list string))

(tel-type tel-role
  (member tactic hole type operator form option constructor))

(defun tuned-tel-mode--role (word head proof)
  "Return what WORD is inside a tel form, or nil.
HEAD says that WORD follows an open parenthesis, PROOF that it comes
after a :by."
  (declare (ftype (function (string boolean boolean) (or null (member tactic hole type operator form option constructor)))))
  (cond ((and proof head (equal word "hole")) 'hole)
        ((and proof head (member word (tuned-tel-mode--tactics))) 'tactic)
        ((and proof head (member word (tuned-tel-mode--constructors)))
         'constructor)
        ((member word (tuned-tel-mode--options)) 'option)
        ((and head (member word (tuned-tel-mode--forms))) 'form)
        ;; A proof states facts too, as in (have h (divides a b) ...).
        ((and head (member word (tuned-tel-mode--operators))) 'operator)
        (proof nil)
        ((member word (tuned-tel-mode--types)) 'type)))
(tel-declare tuned-tel-mode--role ((word string) (head bool) (proof bool))
  (or null tel-role))

(tel-theorem tel-mode-tactic-only-heads-a-proof
    ((word string) (head bool) (proof bool))
  :prop (implies (eq (tuned-tel-mode--role word head proof) 'tactic)
                 :then (and head proof))
  :by ((unfold tuned-tel-mode--role) (grind)))

(tel-theorem tel-mode-no-type-in-a-proof ((word string) (head bool))
  :prop (not (eq (tuned-tel-mode--role word head t) 'type))
  :by ((unfold tuned-tel-mode--role) (grind)))

(tel-theorem tel-mode-constructor-only-heads-a-proof
    ((word string) (head bool) (proof bool))
  :prop (implies (eq (tuned-tel-mode--role word head proof) 'constructor)
                 :then (and head proof))
  :by ((unfold tuned-tel-mode--role) (grind)))

(tel-theorem tel-mode-cases-and-facts-of-a-proof ()
  :prop (and (eq (tuned-tel-mode--role "inl" t t) 'constructor)
             (eq (tuned-tel-mode--role "inr" t t) 'constructor)
             (eq (tuned-tel-mode--role "divides" t t) 'operator))
  :by (decide))

(tel-theorem tel-mode-hole-stands-out ()
  :prop (eq (tuned-tel-mode--role "hole" t t) 'hole)
  :by (decide))

(tel-theorem tel-mode-hole-only-heads-a-proof
    ((word string) (head bool) (proof bool))
  :prop (implies (eq (tuned-tel-mode--role word head proof) 'hole)
                 :then (and head proof))
  :by ((unfold tuned-tel-mode--role) (grind)))

(tel-theorem tel-mode-operator-only-heads
    ((word string) (head bool) (proof bool))
  :prop (implies (eq (tuned-tel-mode--role word head proof) 'operator) :then head)
  :by ((unfold tuned-tel-mode--role) (grind)))

(tel-theorem tel-mode-form-only-heads
    ((word string) (head bool) (proof bool))
  :prop (implies (eq (tuned-tel-mode--role word head proof) 'form) :then head)
  :by ((unfold tuned-tel-mode--role) (grind)))

;; `exists' is both a tactic and a word of statements.
(tel-theorem tel-mode-exists-by-place ()
  :prop (and (eq (tuned-tel-mode--role "exists" t t) 'tactic)
             (eq (tuned-tel-mode--role "exists" t nil) 'operator))
  :by (decide))

;; ============================================================
;; The page of a word in the Lean reference
;; ============================================================

(defun tuned-tel-mode--pages ()
  "Return the syntax kind or declaration in Lean's manual of each word."
  (declare (ftype (function () list)))
  (list
   (cons "intro" "Lean.Parser.Tactic.intro")
   (cons "induction" "Lean.Parser.Tactic.induction")
   (cons "cases" "Lean.Parser.Tactic.cases")
   (cons "fun-induction" "Lean.Parser.Tactic.funInduction")
   (cons "fun-cases" "Lean.Parser.Tactic.funCases")
   (cons "mutual-induction" "Lean.Parser.Tactic.funInduction")
   (cons "by-cases" "«tacticBy_cases_:_»")
   (cons "have" "Lean.Parser.Tactic.tacticHave__")
   (cons "obtain" "Lean.Parser.Tactic.obtain")
   (cons "split" "Lean.Parser.Tactic.split")
   (cons "unfold" "Lean.Parser.Tactic.unfold")
   (cons "generalize" "Lean.Parser.Tactic.generalize")
   (cons "subst" "Lean.Parser.Tactic.subst")
   (cons "revert" "Lean.Parser.Tactic.revert")
   (cons "funext" "tacticFunext___")
   (cons "show" "Lean.Parser.Tactic.show")
   (cons "simp" "Lean.Parser.Tactic.simp")
   (cons "simp-only" "Lean.Parser.Tactic.simp")
   (cons "simp-all" "Lean.Parser.Tactic.simpAll")
   (cons "simpa" "Lean.Parser.Tactic.simpa")
   (cons "rw" "Lean.Parser.Tactic.rwSeq")
   (cons "grind" "Lean.Parser.Tactic.grind")
   (cons "omega" "Lean.Parser.Tactic.omega")
   (cons "decide" "Lean.Parser.Tactic.decide")
   (cons "exact" "Lean.Parser.Tactic.exact")
   (cons "apply" "Lean.Parser.Tactic.apply")
   (cons "exists" "Lean.Parser.Tactic.«tacticExists_,,»")
   (cons "constructor" "Lean.Parser.Tactic.constructor")
   (cons "left" "Lean.Parser.Tactic.left")
   (cons "right" "Lean.Parser.Tactic.right")
   (cons "rfl" "Lean.Parser.Tactic.tacticRfl")
   (cons "trivial" "Lean.Parser.Tactic.tacticTrivial")
   (cons "assumption" "Lean.Parser.Tactic.assumption")
   (cons "contradiction" "Lean.Parser.Tactic.contradiction")
   (cons "exfalso" "Lean.Parser.Tactic.tacticExfalso")
   (cons "congr" "Lean.Parser.Tactic.congr")
   (cons "goal" "Lean.Parser.Tactic.«tacticNext_=>_»")
   (cons "all-goals" "Lean.Parser.Tactic.allGoals")
   (cons "nat" "Nat")
   (cons "int" "Int")
   (cons "bool" "Bool")
   (cons "string" "String")
   (cons "list" "List")
   (cons "cons" "Prod")))
(tel-declare tuned-tel-mode--pages () (list (cons string string)))

(defun tuned-tel-mode--page (word)
  "Return the manual's name for WORD, or nil."
  (declare (ftype (function (string) (or null string))))
  (let ((entry (assoc word (tuned-tel-mode--pages))))
    (and entry (cdr entry))))
(tel-declare tuned-tel-mode--page ((word string)) (or null string))

;; tel's own words, which Lean does not have, are the only ones with no page.
(tel-theorem tel-mode-every-lean-tactic-has-a-page ()
  :prop (equal (seq-remove (lambda (w) (tuned-tel-mode--page w))
                           (tuned-tel-mode--tactics))
               (list "same-eval" "lean" "hole"))
  :by (decide))

(defun tuned-tel-mode--constructor-pages ()
  "Return the declaration in Lean's manual of each constructor."
  (declare (ftype (function () list)))
  (list (cons "inl" "Or.inl") (cons "inr" "Or.inr")
        (cons "zero" "Nat.zero") (cons "succ" "Nat.succ")
        (cons "nil" "List.nil") (cons "cons" "List.cons")
        (cons "some" "Option.some") (cons "t" "Bool.true")))
(tel-declare tuned-tel-mode--constructor-pages () (list (cons string string)))

(tel-theorem tel-mode-every-constructor-has-a-page ()
  :prop (equal (seq-remove (lambda (w)
                             (assoc w (tuned-tel-mode--constructor-pages)))
                           (tuned-tel-mode--constructors))
               nil)
  :by (decide))

(defun tuned-tel-mode--opens (word head proof)
  "Return the manual's name that K opens for WORD, or nil.
HEAD and PROOF are as for `tuned-tel-mode--role'."
  (declare (ftype (function (string boolean boolean) (or null string))))
  (let ((role (tuned-tel-mode--role word head proof)))
    (cond ((or (eq role 'tactic) (eq role 'type))
           (tuned-tel-mode--page word))
          ;; `cons' is a type and a constructor, with a page for each.
          ((eq role 'constructor)
           (let ((entry (assoc word (tuned-tel-mode--constructor-pages))))
             (and entry (cdr entry)))))))
(tel-declare tuned-tel-mode--opens ((word string) (head bool) (proof bool))
  (or null string))

(tel-theorem tel-mode-k-leaves-other-words
    ((word string) (head bool) (proof bool))
  :prop (implies (null (tuned-tel-mode--role word head proof))
                 :then (null (tuned-tel-mode--opens word head proof)))
  :by ((intro h) (unfold tuned-tel-mode--opens) (simp h)))

(tel-theorem tel-mode-k-opens-grind ()
  :prop (equal (tuned-tel-mode--opens "grind" t t) "Lean.Parser.Tactic.grind")
  :by (decide))

;; ============================================================
;; What a word means, in one line
;; ============================================================

(defun tuned-tel-mode--tactic-help ()
  "Return the line of help of each tactic."
  (declare (ftype (function () list)))
  (list
   (cons "intro" "name the hypotheses and variables of the goal")
   (cons "induction" "induction on a value, one case for each constructor")
   (cons "cases" "one goal for each constructor of a value or hypothesis")
   (cons "fun-induction" "induction that follows the recursion of a function")
   (cons "fun-cases" "one goal for each branch of a function")
   (cons "mutual-induction" "induction for functions that call each other")
   (cons "by-cases" "one goal where a proposition holds, one where not")
   (cons "have" "prove or name an intermediate fact")
   (cons "obtain" "take a fact apart and name its parts")
   (cons "split" "split the if or match of the goal")
   (cons "unfold" "replace functions by their definitions")
   (cons "generalize" "call a term by a new name from now on")
   (cons "subst" "replace a variable by what a hypothesis says it equals")
   (cons "revert" "move a hypothesis back into the goal")
   (cons "funext" "prove functions equal at each argument")
   (cons "show" "say which proposition the goal is")
   (cons "simp" "rewrite the goal with simplification facts")
   (cons "simp-only" "rewrite with the given facts only")
   (cons "simp-all" "simplify the goal and every hypothesis")
   (cons "simpa" "simplify the goal and a fact until they agree")
   (cons "rw" "rewrite with an equation; (<- h) goes right to left")
   (cons "grind" "general automation; give it the facts it needs")
   (cons "omega" "linear arithmetic on integers and naturals")
   (cons "decide" "compute the answer of a decidable goal")
   (cons "exact" "close the goal with exactly this fact")
   (cons "apply" "reduce the goal to the premises of a fact")
   (cons "exists" "give the witness of an exists")
   (cons "constructor" "split the goal into the parts of its constructor")
   (cons "left" "prove the left side of an or")
   (cons "right" "prove the right side of an or")
   (cons "rfl" "both sides are the same by definition")
   (cons "trivial" "close an easy goal")
   (cons "assumption" "close the goal with a hypothesis")
   (cons "contradiction" "close the goal from contradicting hypotheses")
   (cons "exfalso" "prove False instead of the goal")
   (cons "congr" "equal calls from equal arguments")
   (cons "goal" "work on the first goal only")
   (cons "all-goals" "run the tactics on every goal")
   (cons "same-eval" "show that two programs behave alike")
   (cons "lean" "Lean's own tactics, as text")
   (cons "hole" "show the goal here; the theorem stays incomplete")))
(tel-declare tuned-tel-mode--tactic-help () (list (cons string string)))

(defun tuned-tel-mode--word-help ()
  "Return the line of help of each word of tel that is not a tactic."
  (declare (ftype (function () list)))
  (list
   (cons "tel-declare" "the types of a defun, so theorems can mention it")
   (cons "tel-theorem" "a theorem; without :by it is incomplete")
   (cons "tel-type" "a type: member, struct or variants")
   (cons "tel-relation" "a relation: what its rules give, and no more")
   (cons "tel-lean" "Lean text put in the file, as a last resort")
   (cons ":prop" "the statement of the theorem")
   (cons ":by" "the proof: a tactic or a list of tactics")
   (cons ":by-lean" "a whole proof as Lean text")
   (cons ":requires" "a precondition that every caller must meet")
   (cons ":termination-by" "a nat that each recursive call makes smaller")
   (cons ":using" "earlier theorems that side conditions need")
   (cons ":types" "type parameters")
   (cons ":loops" "types and measures of named-let and while loops")
   (cons ":locals" "types of local variables that start as nil")
   (cons ":generalizing" "variables that stay general in an induction")
   (cons ":at" "the hypotheses a tactic works on")
   (cons ":as" "the name of the equation")
   (cons ":from" "name an earlier fact without proving it again")
   (cons ":then" "the conclusion after several premises")
   (cons ":other" "every symbol that the other variants do not name")
   (cons "nat" "natural number: (- a b) needs b <= a")
   (cons "int" "integer, unbounded")
   (cons "bool" "t or nil")
   (cons "string" "string of Unicode characters")
   (cons "list" "(list T), a proper list; nil is the empty one")
   (cons "cons" "(cons A B), a pair")
   (cons "null" "(or null T), a T or nil")
   (cons "function" "(function (A ...) R), called with funcall")
   (cons "prop" "a proposition, in theorems only")
   (cons "expr" "a program, in theorems only")
   (cons "struct" "(struct (SLOT TYPE)...), a cl-defstruct of the file")
   (cons "the" "(the T X) says that X has type T")
   (cons "lean" "(lean \"Name\" X...) applies something of Lean")
   (cons "<-" "use the fact from right to left")
   (cons "implies" "if the first holds, so does the last")
   (cons "iff" "each holds exactly when the other does")
   (cons "forall" "for all values of the variables")
   (cons "exists" "there are values of the variables")
   (cons "divides" "the first divides the second")
   (cons "distinct-p" "no element occurs twice")
   (cons "sorted-p" "each element is related to every later one")
   (cons "permutation-p" "the same elements, equally often")
   (cons "prefix-p" "the first list is how the second begins")
   (cons "suffix-p" "the first list is how the second ends")
   (cons "subsequence-p" "the second list with some elements left out")))
(tel-declare tuned-tel-mode--word-help () (list (cons string string)))

(defun tuned-tel-mode--lookup-in (word table)
  "Return what TABLE has for WORD, or nil."
  (declare (ftype (function (string list) (or null string))))
  (let ((entry (assoc word table)))
    (and entry (cdr entry))))
(tel-declare tuned-tel-mode--lookup-in
  ((word string) (table (list (cons string string)))) (or null string))

(defun tuned-tel-mode--constructor-help ()
  "Return the line of help of each constructor."
  (declare (ftype (function () list)))
  (list
   (cons "inl" "Or.inl, the left side of an or holds; (inl h) names it")
   (cons "inr" "Or.inr, the right side of an or holds; (inr h) names it")
   (cons "zero" "the case of the natural number 0")
   (cons "succ" "the case n + 1; (succ n ih) names n and the hypothesis")
   (cons "nil" "the case of the empty list, of none or of false")
   (cons "cons" "the case of a list with a head and a tail")
   (cons "some" "the case of a value that is there, not nil")
   (cons "t" "the case where it is true")))
(tel-declare tuned-tel-mode--constructor-help () (list (cons string string)))

(tel-theorem tel-mode-every-constructor-has-help ()
  :prop (equal (seq-remove (lambda (w)
                             (tuned-tel-mode--lookup-in
                              w (tuned-tel-mode--constructor-help)))
                           (tuned-tel-mode--constructors))
               nil)
  :by (decide))

(defun tuned-tel-mode--help (word head proof)
  "Return the line of help of WORD where it stands, or nil.
HEAD and PROOF are as for `tuned-tel-mode--role'."
  (declare (ftype (function (string boolean boolean) (or null string))))
  (let ((role (tuned-tel-mode--role word head proof)))
    (cond ((null role) nil)
          ((or (eq role 'tactic) (eq role 'hole))
           (tuned-tel-mode--lookup-in word (tuned-tel-mode--tactic-help)))
          ((eq role 'constructor)
           (tuned-tel-mode--lookup-in word (tuned-tel-mode--constructor-help)))
          (t (tuned-tel-mode--lookup-in word (tuned-tel-mode--word-help))))))
(tel-declare tuned-tel-mode--help ((word string) (head bool) (proof bool))
  (or null string))

(tel-theorem tel-mode-every-tactic-has-help ()
  :prop (equal (seq-remove (lambda (w)
                             (tuned-tel-mode--lookup-in
                              w (tuned-tel-mode--tactic-help)))
                           (tuned-tel-mode--tactics))
               nil)
  :by (decide))

(tel-theorem tel-mode-every-word-has-help ()
  :prop (equal (seq-remove (lambda (w)
                             (tuned-tel-mode--lookup-in
                              w (tuned-tel-mode--word-help)))
                           (append (tuned-tel-mode--forms)
                                   (tuned-tel-mode--options)
                                   (tuned-tel-mode--types)
                                   (tuned-tel-mode--operators)))
               nil)
  :by (decide))

(tel-theorem tel-mode-no-help-for-other-words
    ((word string) (head bool) (proof bool))
  :prop (implies (null (tuned-tel-mode--role word head proof))
                 :then (null (tuned-tel-mode--help word head proof)))
  :by ((intro h) (unfold tuned-tel-mode--help) (simp h)))

;; The same word, and the help of the place it is in.
(tel-theorem tel-mode-help-of-exists-by-place ()
  :prop (and (equal (tuned-tel-mode--help "exists" t t)
                    "give the witness of an exists")
             (equal (tuned-tel-mode--help "exists" t nil)
                    "there are values of the variables"))
  :by (decide))

;; `:from' and `:then' are used by the examples of theorems-in-emacs-lisp.
(tel-theorem tel-mode-example-options-are-options ()
  :prop (and (eq (tuned-tel-mode--role ":from" nil t) 'option)
             (eq (tuned-tel-mode--role ":then" nil nil) 'option)
             (equal (tuned-tel-mode--help ":from" nil t)
                    "name an earlier fact without proving it again")
             (equal (tuned-tel-mode--help ":then" nil nil)
                    "the conclusion after several premises"))
  :by (decide))

;; ============================================================
;; The name Lean has for a Lisp name
;; ============================================================

(defun tuned-tel-mode--lean-char (char)
  "Return what CHAR of a Lisp name is in the name `tel emit' gives it."
  (declare (ftype (function (natnum) natnum)))
  (if (= char ?-) ?_ char))
(tel-declare tuned-tel-mode--lean-char ((char nat)) nat)

(tel-theorem tel-mode-lean-name-has-no-dash ((chars (list nat)))
  :prop (not (member ?- (mapcar #'tuned-tel-mode--lean-char chars)))
  :by ((induction chars
         (nil (simp))
         ((cons c cs ih) (grind tuned-tel-mode--lean-char)))))

(tel-theorem tel-mode-lean-name-keeps-length ((chars (list nat)))
  :prop (= (length (mapcar #'tuned-tel-mode--lean-char chars)) (length chars))
  :by (simp))

;; tel cannot compute on whole strings, so the step over the characters is
;; what is proved; this joins them.
(defun tuned-tel-mode--lean-name (name)
  "Return what `tel emit' calls the function or theorem NAME."
  (concat (mapcar #'tuned-tel-mode--lean-char name)))

;; ============================================================
;; Where point is
;; ============================================================

(defconst tuned-tel-mode--form-regexp
  "(tel-\\(?:declare\\|theorem\\|type\\|relation\\|lean\\)\\_>"
  "The start of a tel form.")

(defun tuned-tel-mode--form-start (pos)
  "Return the start of the tel form that POS is in, or nil.
nil in a string or a comment."
  (save-excursion
    (save-match-data
      (let ((state (syntax-ppss pos)))
        (unless (or (nth 3 state) (nth 4 state))
          (catch 'found
            (dolist (open (nth 9 state))
              (goto-char open)
              (when (looking-at tuned-tel-mode--form-regexp)
                (throw 'found open)))))))))

(defun tuned-tel-mode--after-by-p (start pos)
  "Return non-nil when a :by of the form at START comes before POS."
  (save-excursion
    (save-match-data
      (goto-char pos)
      (catch 'found
        (while (re-search-backward ":by\\_>" start t)
          (let ((state (save-excursion (syntax-ppss))))
            (unless (or (nth 3 state) (nth 4 state))
              (throw 'found t))))))))

(defun tuned-tel-mode--word-at (beg end)
  "Return (WORD HEAD PROOF) for the symbol from BEG to END, or nil.
nil outside a tel form."
  (when-let* ((start (tuned-tel-mode--form-start beg)))
    (list (buffer-substring-no-properties beg end)
          (eq (char-before beg) ?\()
          (and (tuned-tel-mode--after-by-p start beg) t))))

(defun tuned-tel-mode--has-forms-p ()
  "Return non-nil when the buffer has a tel form."
  (save-excursion
    (save-restriction
      (widen)
      (save-match-data
        (goto-char (point-min))
        (re-search-forward (concat "^[ \t]*" tuned-tel-mode--form-regexp)
                           nil t)))))

;; ============================================================
;; Highlighting and imenu
;; ============================================================

(defface tuned-tel-mode-form '((t :inherit font-lock-keyword-face :weight bold))
  "Face of `tel-theorem' and the other forms.")
(defface tuned-tel-mode-name '((t :inherit font-lock-function-name-face
                                  :weight bold))
  "Face of the name a tel form defines or declares.")
(defface tuned-tel-mode-option '((t :inherit font-lock-comment-face
                                    :slant normal))
  "Face of :prop, :by and the other options.")
(defface tuned-tel-mode-tactic '((t :inherit font-lock-builtin-face
                                    :weight bold))
  "Face of a tactic in a proof.")
(defface tuned-tel-mode-type '((t :inherit font-lock-type-face))
  "Face of a type.")
(defface tuned-tel-mode-operator '((t :inherit font-lock-constant-face))
  "Face of a word of statements.")
(defface tuned-tel-mode-constructor '((t :inherit font-lock-constant-face))
  "Face of a constructor that names a case of a proof.")
(defface tuned-tel-mode-hole '((t :inherit font-lock-warning-face))
  "Face of a hole, which leaves its theorem incomplete.")

(defvar tuned-tel-mode--face nil
  "The face of the word the matcher has just found.")

(defun tuned-tel-mode--match-word (limit)
  "Find the next word before LIMIT that has a role in a tel form."
  (catch 'found
    (while (re-search-forward "\\_<\\(?:<-\\|[a-z][a-z0-9-]*\\)\\_>"
                              limit t)
      (when-let* ((word (save-match-data
                          (tuned-tel-mode--word-at (match-beginning 0)
                                                   (match-end 0))))
                  (role (apply #'tuned-tel-mode--role word)))
        (setq tuned-tel-mode--face
              (intern (format "tuned-tel-mode-%s" role)))
        (throw 'found t)))))

(defun tuned-tel-mode--match-option (limit)
  "Find the next option of a tel form before LIMIT."
  (catch 'found
    (while (re-search-forward "\\_<:[a-z-]+\\_>" limit t)
      (when (tuned-tel-mode--form-start (match-beginning 0))
        (throw 'found t)))))

(defconst tuned-tel-mode--keywords
  '(("(\\(tel-\\(?:declare\\|theorem\\|type\\|relation\\|lean\\)\\)\\_>\
[ \t]*\\(\\(?:\\sw\\|\\s_\\)+\\)?"
     (1 'tuned-tel-mode-form t)
     (2 'tuned-tel-mode-name t t))
    (tuned-tel-mode--match-option (0 'tuned-tel-mode-option t))
    (tuned-tel-mode--match-word (0 tuned-tel-mode--face t))))

(defconst tuned-tel-mode--imenu
  (mapcar (lambda (entry)
            (list (car entry)
                  (concat "^[ \t]*(tel-" (cdr entry)
                          "[ \t\n]+\\(\\(?:\\sw\\|\\s_\\)+\\)")
                  1))
          '(("Theorems" . "theorem") ("Tel types" . "type")
            ("Relations" . "relation")))
  "What `tuned-tel-mode' adds to `imenu-generic-expression'.")

(defun tuned-tel-mode--refontify ()
  "Highlight the buffer again."
  (when font-lock-mode
    (font-lock-flush)))

;; ============================================================
;; F8: the Lean that tel makes
;; ============================================================

(defvar-local tuned-tel-mode--source nil
  "In a buffer of Lean, the buffer it was made from.")

(defun tuned-tel-mode--root ()
  "Return the folder of tel, or nil."
  (when-let* ((program (tuned-tel-mode--program)))
    (file-name-directory
     (directory-file-name
      (file-name-directory (file-truename program))))))

(defun tuned-tel-mode--program ()
  "Return the `tel' command, or nil."
  (if (file-exists-p tuned-tel-mode-program)
      tuned-tel-mode-program
    (executable-find "tel")))

(defun tuned-tel-mode--buffer-name (source)
  "Return the name of the buffer of Lean made from SOURCE."
  (format "*tel emit: %s*" (buffer-name source)))

(defun tuned-tel-mode--form-name ()
  "Return the name of the definition or theorem point is in, or nil."
  (save-excursion
    (save-match-data
      (end-of-line)
      (when (re-search-backward
             "^(\\(?:tel-theorem\\|tel-declare\\|cl-defun\\|defun\\|defsubst\\)\
[ \t\n]+\\(\\(?:\\sw\\|\\s_\\)+\\)"
             nil t)
        (match-string-no-properties 1)))))

(defun tuned-tel-mode--goto-name (name window)
  "Show in WINDOW the Lean definition of the Lisp NAME."
  (when name
    (with-current-buffer (window-buffer window)
      (goto-char (point-min))
      (when (re-search-forward
             (format "^\\(?:theorem\\|def\\) «?%s»?[ \n]"
                     (regexp-quote (tuned-tel-mode--lean-name name)))
             nil t)
        (set-window-point window (match-beginning 0))
        (set-window-start window (match-beginning 0))))))

(defun tuned-tel-mode--show (source output code name)
  "Show OUTPUT, what `tel emit' said of SOURCE with exit code CODE.
NAME is the definition to show first."
  (let ((buffer (get-buffer-create (tuned-tel-mode--buffer-name source))))
    (with-current-buffer buffer
      (let ((inhibit-read-only t))
        (erase-buffer)
        (if (eql code 0)
            (progn (unless (derived-mode-p 'tuned-lean-mode)
                     (require 'tuned-lean)
                     (tuned-lean-mode))
                   (insert output))
          (fundamental-mode)
          (insert output)
          (require 'compile)
          (compilation-minor-mode 1))
        (goto-char (point-min)))
      (setq tuned-tel-mode--source source
            default-directory (buffer-local-value 'default-directory source))
      (setq buffer-read-only t)
      (set-buffer-modified-p nil)
      (tuned-tel-mode-output-mode 1))
    (let ((window (display-buffer
                   buffer '((display-buffer-reuse-window
                             display-buffer-in-direction)
                            (direction . right)
                            (window-width . 0.5)))))
      (when (and window (eql code 0))
        (tuned-tel-mode--goto-name name window)))))

(defun tuned-tel-mode--close (window)
  "Close WINDOW, which shows Lean."
  ;; A window made for the Lean goes; `quit-window' alone left it, showing
  ;; the source a second time.
  (if (eq (car (window-parameter window 'quit-restore)) 'window)
      (delete-window window)
    (quit-window nil window)))

(defun tuned-tel-mode-emit ()
  "Show the Lean that tel makes of this buffer, as it is now.
When it is already shown, close it."
  (interactive)
  (let* ((source (current-buffer))
         (shown (get-buffer-window (tuned-tel-mode--buffer-name source))))
    (if shown
        (tuned-tel-mode--close shown)
      (let* ((program (or (tuned-tel-mode--program)
                          (user-error "No `tel' command; see \
`tuned-tel-mode-program'")))
             (directory (make-temp-file "tuned-tel-" t))
             (copy (expand-file-name
                    (file-name-nondirectory (or buffer-file-name "buffer.el"))
                    directory))
             (real (or buffer-file-name (buffer-name)))
             (name (tuned-tel-mode--form-name)))
        ;; A copy, so that nothing has to be saved first.
        (let ((coding-system-for-write 'utf-8-unix))
          (save-restriction
            (widen)
            (write-region nil nil copy nil 'silent)))
        (message "tel emit...")
        (tuned-async-run
         :name "tuned-tel-emit"
         :command (append (and (eq system-type 'windows-nt) (list "sh"))
                          (list program "emit" copy))
         :slot 'tuned-tel-emit
         :environment (cons (concat "TEL_EMACS="
                                    (expand-file-name invocation-name
                                                      invocation-directory))
                            process-environment)
         :timeout 60
         :on-done
         (lambda (output code)
           (delete-directory directory t)
           (message nil)
           (tuned-tel-mode--show
            source (string-replace copy real output) code name)))))))

(defun tuned-tel-mode-quit ()
  "Close the window of Lean."
  (interactive)
  (tuned-tel-mode--close (selected-window)))

(defvar-keymap tuned-tel-mode-output-mode-map
  "<f8>" #'tuned-tel-mode-quit)

(define-minor-mode tuned-tel-mode-output-mode
  "Keys of the buffer that shows what `tel emit' made."
  :keymap tuned-tel-mode-output-mode-map
  (when (fboundp 'evil-normalize-keymaps)
    (evil-normalize-keymaps)))

;; ============================================================
;; K: the reference manual
;; ============================================================

(defun tuned-tel-mode--word-here ()
  "Return (SPAN . (WORD HEAD PROOF)) for the symbol at point, or nil.
nil outside a tel form."
  (when-let* ((bounds (bounds-of-thing-at-point 'symbol))
              (word (tuned-tel-mode--word-at (car bounds) (cdr bounds))))
    (cons bounds word)))

(defun tuned-tel-mode--documents ()
  "Return the files of tel's documentation that are there."
  (when-let* ((root (tuned-tel-mode--root)))
    (seq-filter #'file-readable-p
                (list (expand-file-name "skills/tel/SKILL.md" root)
                      (expand-file-name "README.md" root)))))

(defun tuned-tel-mode--target-of (word)
  "Return what K opens for WORD, a list (WORD HEAD PROOF), or nil.
\(lean . PAGE) is a page of Lean's manual, (tel . WORD) tel's own
documentation at WORD."
  (let ((page (apply #'tuned-tel-mode--opens word)))
    (cond (page (cons 'lean page))
          ((and (apply #'tuned-tel-mode--role word)
                (tuned-tel-mode--documents))
           (cons 'tel (car word))))))

(defun tuned-tel-mode--target ()
  "Return what K opens at point, as `tuned-tel-mode--target-of' does."
  (when-let* ((here (tuned-tel-mode--word-here)))
    (tuned-tel-mode--target-of (cdr here))))

(defun tuned-tel-mode--places (word)
  "Return the regexps that find WORD in a document, the best first."
  (let ((quoted (regexp-quote word)))
    (list (concat "^| `(?" quoted "[ )`]")   ; the row of a table for it
          (concat "^|.*`[^`\n]*" quoted "[ )`]") ; a row that shows it
          (concat "`(?" quoted "[ )`]")
          (concat "(" quoted "[ )\n]")
          (concat quoted "\\_>"))))

(defun tuned-tel-mode--find (word files)
  "Return (FILE . POSITION) of the best place of WORD in FILES, or nil."
  (catch 'found
    (dolist (regexp (tuned-tel-mode--places word))
      (dolist (file files)
        (with-temp-buffer
          (insert-file-contents file)
          (let ((case-fold-search nil))
            (when (re-search-forward regexp nil t)
              (throw 'found (cons file (line-beginning-position))))))))))

(defun tuned-tel-mode--open-document (word)
  "Show tel's documentation at WORD in another window."
  (let ((place (or (tuned-tel-mode--find word (tuned-tel-mode--documents))
                   (user-error "tel's documentation does not mention `%s'"
                               word))))
    (find-file-other-window (car place))
    (goto-char (cdr place))
    (recenter 3)))

(defun tuned-tel-mode--release ()
  "Return the Lean release tel uses, such as \"4.36.0\", or nil."
  (when-let* ((root (tuned-tel-mode--root))
              (file (expand-file-name "lean/lean-toolchain" root))
              ((file-readable-p file)))
    (with-temp-buffer
      (insert-file-contents file)
      (when (re-search-forward ":v\\([0-9][0-9a-z.-]*\\)" nil t)
        (match-string 1)))))

(defun tuned-tel-mode-lookup ()
  "Open the documentation of the word of tel at point."
  (interactive)
  (pcase (or (tuned-tel-mode--target)
             (user-error "No word of tel at point"))
    (`(lean . ,page)
     (require 'tuned-lean-doc)
     (tuned-lean-doc--open
      (list (tuned-tel-mode--release) page (string-search "Tactic" page))))
    (`(tel . ,word)
     (tuned-tel-mode--open-document word))))

;; ============================================================
;; The note under the cursor
;; ============================================================

(defun tuned-tel-mode--note (word)
  "Return the note of WORD, a list (WORD HEAD PROOF), or nil."
  (when-let* ((help (apply #'tuned-tel-mode--help word)))
    (concat (propertize (car word) 'face 'bold) "  " help
            (pcase (car (tuned-tel-mode--target-of word))
              ('lean (propertize "\nK: Lean manual" 'face 'shadow))
              ('tel (propertize "\nK: tel's documentation" 'face 'shadow))))))

(defun tuned-tel-mode--at ()
  "Return (SPAN WORD NOTE) for the word of tel at point, or nil."
  (when-let* ((here (tuned-tel-mode--word-here))
              (note (tuned-tel-mode--note (cdr here))))
    (list (car here) (cadr here) note)))

(defun tuned-tel-mode--body (_word note)
  "Return NOTE, which is ready to show."
  note)

(defun tuned-tel-mode--quiet-eldoc (&rest _)
  "Return t where this mode's note is the one to show, else nil.
It runs before ElDoc's strategy, which would put the arguments of
`tel-theorem' or of `list' over the note.  t tells ElDoc to leave the echo
area as it is; nil from the strategy would clear it."
  (and (bound-and-true-p tuned-lean-doc-hover-mode)
       (or (not (bound-and-true-p evil-local-mode))
           (eq (bound-and-true-p evil-state) 'normal))
       (tuned-tel-mode--at)
       t))

(defvar-local tuned-tel-mode--hovering nil
  "Non-nil when this mode turned the note under the cursor on.")

(defun tuned-tel-mode--hover-on (buffer)
  "Turn the note under the cursor on in BUFFER, if it has tel forms.
Where `tuned-elisp-doc' shows its own note, that one asks this mode first."
  (when (buffer-live-p buffer)
    (with-current-buffer buffer
      (when (and tuned-tel-mode
                 (not (bound-and-true-p tuned-elisp-doc-hover-mode))
                 (tuned-tel-mode--has-forms-p))
        (require 'tuned-lean-doc)
        (setq-local tuned-lean-doc-hover-at-function #'tuned-tel-mode--at
                    tuned-lean-doc-hover-body-function #'tuned-tel-mode--body)
        (setq tuned-tel-mode--hovering t)
        (tuned-lean-doc-hover-mode 1)))))

(defun tuned-tel-mode--hover-off ()
  "Turn off the note that `tuned-tel-mode--hover-on' turned on."
  (when tuned-tel-mode--hovering
    (setq tuned-tel-mode--hovering nil)
    (unless (bound-and-true-p tuned-elisp-doc-hover-mode)
      (tuned-lean-doc-hover-mode -1)
      (kill-local-variable 'tuned-lean-doc-hover-at-function)
      (kill-local-variable 'tuned-lean-doc-hover-body-function))))

;; ============================================================
;; The mode
;; ============================================================

;; A binding that is there only where it has something to do, so that the
;; key keeps what it did everywhere else.
(defvar tuned-tel-mode--f8
  `(menu-item "" tuned-tel-mode-emit
              :filter ,(lambda (command)
                         (and (tuned-tel-mode--has-forms-p) command))))

(defvar tuned-tel-mode--k
  `(menu-item "" tuned-tel-mode-lookup
              :filter ,(lambda (command)
                         (and (tuned-tel-mode--target) command))))

(defvar tuned-tel-mode-map
  (let ((map (make-sparse-keymap)))
    (define-key map [f8] tuned-tel-mode--f8)
    map))

(with-eval-after-load 'evil
  (evil-define-key* '(normal motion) tuned-tel-mode-map
    "K" tuned-tel-mode--k)
  ;; `q' records a macro in a buffer of Lean otherwise.
  (evil-define-key* '(normal motion) tuned-tel-mode-output-mode-map
    "q" #'tuned-tel-mode-quit))

;;;###autoload
(define-minor-mode tuned-tel-mode
  "Highlighting, imenu, Lean and help for the tel theorems of a file.
\\<tuned-tel-mode-map>`\\[tuned-tel-mode-emit]' shows the Lean that tel makes.
The cursor resting on a word of tel says what it is, and K opens its
documentation."
  :lighter nil
  :keymap tuned-tel-mode-map
  (require 'imenu)
  (if tuned-tel-mode
      (progn
        (font-lock-add-keywords nil tuned-tel-mode--keywords 'append)
        (setq-local imenu-generic-expression
                    (append imenu-generic-expression tuned-tel-mode--imenu))
        (add-hook 'tuned-elisp-doc-at-functions #'tuned-tel-mode--at nil t)
        (add-function :before-until (local 'eldoc-documentation-strategy)
                      #'tuned-tel-mode--quiet-eldoc)
        ;; Once Emacs is idle: the file may not be read yet, and the note's
        ;; code should not slow opening it.
        (unless noninteractive
          (run-with-idle-timer 0.5 nil #'tuned-tel-mode--hover-on
                               (current-buffer))))
    (remove-hook 'tuned-elisp-doc-at-functions #'tuned-tel-mode--at t)
    (remove-function (local 'eldoc-documentation-strategy)
                     #'tuned-tel-mode--quiet-eldoc)
    (tuned-tel-mode--hover-off)
    (font-lock-remove-keywords nil tuned-tel-mode--keywords)
    (dolist (entry tuned-tel-mode--imenu)
      (setq-local imenu-generic-expression
                  (remove entry imenu-generic-expression))))
  (setq imenu--index-alist nil)
  (tuned-tel-mode--refontify)
  (when (fboundp 'evil-normalize-keymaps)
    (evil-normalize-keymaps)))

;;;###autoload
(defun tuned-tel-mode-maybe ()
  "Turn `tuned-tel-mode' on in a buffer that visits a file."
  (when (and tuned-tel-mode-auto
             buffer-file-name
             (not (string-prefix-p " " (buffer-name))))
    (tuned-tel-mode 1)))

;;;###autoload
(add-hook 'emacs-lisp-mode-hook #'tuned-tel-mode-maybe)

(provide 'tuned-tel-mode)
;;; tuned-tel-mode.el ends here
