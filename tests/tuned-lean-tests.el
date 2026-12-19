;;; tuned-lean-tests.el --- tests for Lean 4 highlighting -*- lexical-binding: t; -*-

;; Run: emacs -Q --batch -L lisp -L tests -l tests/tuned-lean-tests.el -f ert-run-tests-batch-and-exit
;;
;; These tests need no Lean toolchain and no tree-sitter grammar: they only
;; ask font-lock what face it put on a token.

;;; Code:

(require 'ert)
(require 'tuned-lean)

(defun tuned-lean-tests--face (needle text)
  "Return the face on the first occurrence of NEEDLE in TEXT."
  (with-temp-buffer
    (insert text)
    (tuned-lean-mode)
    (font-lock-ensure)
    (goto-char (point-min))
    (unless (search-forward needle nil t)
      (error "Test text does not contain %S" needle))
    (get-text-property (match-beginning 0) 'face)))

(ert-deftest tuned-lean-mode-opens-lean-files ()
  "`.lean' files use `tuned-lean-mode'."
  (should (eq 'tuned-lean-mode
              (cdr (assoc "\\.lean\\'" auto-mode-alist)))))

(ert-deftest tuned-lean-highlights-keywords-and-types ()
  "Keywords and built-in types get their own faces."
  (let ((text "theorem foo : Nat := by\n  rfl\n"))
    (should (eq 'font-lock-keyword-face
                (tuned-lean-tests--face "theorem" text)))
    (should (eq 'font-lock-type-face
                (tuned-lean-tests--face "Nat" text)))
    (should (eq 'font-lock-keyword-face
                (tuned-lean-tests--face "by" text)))
    (should (eq 'font-lock-keyword-face
                (tuned-lean-tests--face "rfl" text)))))

(ert-deftest tuned-lean-highlights-every-tactic-alike ()
  "Tactics of one family, and the words inside them, share one color."
  (let ((text (concat "theorem t : True := by\n  unfold f\n  dsimp only\n"
                      "  rename_i hn\n  simp_all? at h\n  simpa using h\n"
                      "  exact?\n  rfl'\n  induction n generalizing m\n")))
    (dolist (word '("unfold" "dsimp" "only" "rename_i" "simp_all?" "at"
                    "simpa" "using" "exact?" "rfl'" "induction"
                    "generalizing"))
      (should (equal (list word 'font-lock-keyword-face)
                     (list word (tuned-lean-tests--face word text)))))))

(ert-deftest tuned-lean-colors-only-whole-names ()
  "A tactic name inside a longer name is not colored."
  (let ((text "example := Eq.rfl\nexample := h.symm\nexample := simp.x\n"))
    (should-not (tuned-lean-tests--face "rfl" text))
    (should-not (tuned-lean-tests--face "symm" text))
    (should-not (tuned-lean-tests--face "simp" text))))

(ert-deftest tuned-lean-highlights-definition-names ()
  "The name after a declaration keyword is highlighted."
  (should (eq 'font-lock-function-name-face
              (tuned-lean-tests--face
               "extend"
               "def extend (env : Env) (v : Nat) : Nat :=\n  v\n"))))

(ert-deftest tuned-lean-highlights-type-declaration-names ()
  "Inductive, structure and class names are highlighted as types."
  (let ((text "inductive Expr where\n  | const : Nat -> Expr\n"))
    (should (eq 'font-lock-type-face
                (tuned-lean-tests--face "Expr" text)))
    (should (eq 'font-lock-constant-face
                (tuned-lean-tests--face "const" text))))
  (should (eq 'font-lock-type-face
              (tuned-lean-tests--face
               "State"
               "structure State where\n  fns : List Nat\n"))))

(ert-deftest tuned-lean-handles-nested-comments ()
  "Nested block comments are comments, and code after them is not."
  (let ((text "/- outer /- inner -/ still outer -/\ndef foo : Nat := 0\n"))
    (should (eq 'font-lock-comment-face
                (tuned-lean-tests--face "outer" text)))
    (should (eq 'font-lock-comment-face
                (tuned-lean-tests--face "inner" text)))
    (should (eq 'font-lock-keyword-face
                (tuned-lean-tests--face "def" text)))
    (should (eq 'font-lock-function-name-face
                (tuned-lean-tests--face "foo" text)))))

(ert-deftest tuned-lean-does-not-fontify-comment-text ()
  "A declaration mentioned in a comment stays a comment."
  (let ((text "/- theorem hidden : Nat -/\ndef visible : Nat := 0\n"))
    (should (eq 'font-lock-comment-face
                (tuned-lean-tests--face "theorem" text)))
    (should (eq 'font-lock-function-name-face
                (tuned-lean-tests--face "visible" text)))))

(ert-deftest tuned-lean-highlights-strings-numbers-and-operators ()
  "Strings, numbers, hash commands and operators are highlighted."
  (let ((text "def s : String := \"hello\"\n#eval 42 + 1\n"))
    (should (eq 'font-lock-type-face
                (tuned-lean-tests--face "String" text)))
    (should (eq 'font-lock-string-face
                (tuned-lean-tests--face "hello" text)))
    (should (eq 'font-lock-preprocessor-face
                (tuned-lean-tests--face "#eval" text)))
    (should (eq 'font-lock-constant-face
                (tuned-lean-tests--face "42" text)))
    (should (eq 'font-lock-builtin-face
                (tuned-lean-tests--face "+" text)))))

(ert-deftest tuned-lean-highlights-doc-comments ()
  "A `/--' comment uses `font-lock-doc-face'."
  (should (eq 'font-lock-doc-face
              (tuned-lean-tests--face
               "documentation"
               "/-- documentation -/\ndef x : Nat := 0\n"))))

;;; Imenu

(defun tuned-lean-tests--imenu (text)
  "Return the imenu index of TEXT in `tuned-lean-mode'."
  (with-temp-buffer
    (insert text)
    (tuned-lean-mode)
    (tuned-lean-imenu-create-index)))

(defun tuned-lean-tests--imenu-names (index)
  "Return every name in imenu INDEX."
  (apply #'append
         (mapcar (lambda (section) (mapcar #'car (cdr section))) index)))

(defun tuned-lean-tests--section-names (index section)
  "Return the names of SECTION in imenu INDEX."
  (mapcar #'car (cdr (assoc section index))))

(ert-deftest tuned-lean-imenu-groups-declarations ()
  "Definitions, theorems, types and namespaces get their own sections."
  (let* ((text "def foo : Nat := 0
theorem bar : True := trivial
lemma baz : True := trivial
inductive Qux where
  | mk : Qux
structure Quux where
  n : Nat
class Lawful where
namespace N
section S
axiom ax : False
universe u
macro m : term => `(0)
")
         (index (tuned-lean-tests--imenu text)))
    (should (equal '("foo")
                   (tuned-lean-tests--section-names index "Definitions")))
    (should (equal '("bar" "baz")
                   (tuned-lean-tests--section-names index "Theorems")))
    (should (equal '("Qux" "Quux" "Lawful")
                   (tuned-lean-tests--section-names index "Types")))
    (should (equal '("ax")
                   (tuned-lean-tests--section-names index "Axioms")))
    (should (equal '("N" "S")
                   (tuned-lean-tests--section-names index "Namespaces")))
    (should (equal '("u")
                   (tuned-lean-tests--section-names index "Variables")))
    (should (equal '("m")
                   (tuned-lean-tests--section-names index "Macros")))))

(ert-deftest tuned-lean-imenu-skips-comments-and-strings ()
  "A declaration inside a comment or a string is not a tag."
  (let* ((text "#eval \"
def hidden-in-string : Nat
\"
/- theorem hidden-in-comment : True -/
-- lemma also-hidden : True
def visible : Nat := 0
")
         (names (tuned-lean-tests--imenu-names
                 (tuned-lean-tests--imenu text))))
    (should (equal '("visible") names))))

(ert-deftest tuned-lean-imenu-handles-modifiers-and-attributes ()
  "Modifiers before a declaration do not hide it."
  (let* ((text "private noncomputable def hidden : Nat := 0
@[simp] theorem thm : True := trivial
protected lemma lem : True := trivial
")
         (index (tuned-lean-tests--imenu text)))
    (should (equal '("hidden")
                   (tuned-lean-tests--section-names index "Definitions")))
    (should (equal '("thm" "lem")
                   (tuned-lean-tests--section-names index "Theorems")))))

(ert-deftest tuned-lean-imenu-handles-class-inductive ()
  "`class inductive Foo' names Foo, not the word inductive."
  (let* ((index (tuned-lean-tests--imenu
                 "class inductive Foo where\n  | mk : Foo\n")))
    (should (equal '("Foo")
                   (tuned-lean-tests--section-names index "Types")))))

(ert-deftest tuned-lean-imenu-handles-escaped-names ()
  "An escaped identifier is one tag, including its space."
  (let* ((index (tuned-lean-tests--imenu
                 "def «odd name» : Nat := 0\n")))
    (should (equal '("«odd name»")
                   (tuned-lean-tests--section-names index "Definitions")))))

(ert-deftest tuned-lean-imenu-skips-anonymous-instances ()
  "Only a named instance becomes a tag."
  (let* ((index (tuned-lean-tests--imenu
                 "instance : Inhabited Nat := ⟨0⟩
instance instFoo : Inhabited Nat := ⟨0⟩
")))
    (should (equal '("instFoo")
                   (tuned-lean-tests--section-names index "Definitions")))))

(ert-deftest tuned-lean-imenu-is-the-mode-backend ()
  "Imenu asks `tuned-lean-mode' for its own index."
  (with-temp-buffer
    (insert "def foo : Nat := 0\n")
    (tuned-lean-mode)
    (should (eq imenu-create-index-function
                #'tuned-lean-imenu-create-index))
    (should (assoc "Definitions" (imenu--make-index-alist t)))))

(provide 'tuned-lean-tests)
;;; tuned-lean-tests.el ends here
