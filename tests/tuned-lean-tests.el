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

(ert-deftest tuned-lean-imenu-keeps-escaped-parts-of-a-name ()
  "An escaped part does not cut a dotted name short."
  (let ((index (tuned-lean-tests--imenu "def Foo.«odd name».x : Nat := 0\n")))
    (should (equal '("Foo.«odd name».x")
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

;;; Jumping to a declaration

(require 'xref)

(defun tuned-lean-tests--line (item)
  "Return (FILE . TEXT) of the xref ITEM."
  (let* ((location (xref-item-location item))
         (marker (xref-location-marker location)))
    (with-current-buffer (marker-buffer marker)
      (save-excursion
        (goto-char marker)
        (cons (and buffer-file-name (file-name-nondirectory buffer-file-name))
              (buffer-substring-no-properties (line-beginning-position)
                                              (line-end-position)))))))

(defmacro tuned-lean-tests--with-project (files &rest body)
  "Run BODY in a new directory holding FILES, a list of (NAME . TEXT).
The first file is visited.  `directory' is the directory."
  (declare (indent 1))
  `(let ((directory (file-name-as-directory
                     (make-temp-file "tuned-lean-project-" t)))
         (before (buffer-list)))
     (unwind-protect
         (let ((files ,files))
           (dolist (file files)
             (let ((name (expand-file-name (car file) directory))
                   (coding-system-for-write 'utf-8-unix))
               (make-directory (file-name-directory name) t)
               (write-region (cdr file) nil name nil 'quiet)))
           (with-current-buffer (find-file-noselect
                                 (expand-file-name (caar files) directory))
             ,@body))
       (dolist (buffer (buffer-list))
         (unless (memq buffer before)
           (with-current-buffer buffer (set-buffer-modified-p nil))
           (kill-buffer buffer)))
       (delete-directory directory t))))

(defun tuned-lean-tests--definitions (name)
  "Return (FILE . TEXT) of each definition of NAME."
  (mapcar #'tuned-lean-tests--line
          (xref-backend-definitions 'tuned-lean name)))

(defconst tuned-lean-tests--math
  "namespace Tuned.MarkdownMath

/- def radicand : in a comment -/
def radicand (s : List Char) : Nat := 0

theorem Piece.chars_ok : True := trivial

def _root_.List.total : Nat := 0

end Tuned.MarkdownMath

def outside : Nat := radicand []
")

(ert-deftest tuned-lean-jump-reaches-a-name-however-it-is-qualified ()
  "A name, partly or fully qualified, reaches the declaration."
  (tuned-lean-tests--with-project
      (list (cons "Math.lean" tuned-lean-tests--math))
    (dolist (name '("radicand" "MarkdownMath.radicand"
                    "Tuned.MarkdownMath.radicand"))
      (should (equal '(("Math.lean"
                        . "def radicand (s : List Char) : Nat := 0"))
                     (tuned-lean-tests--definitions name))))
    (should (equal '(("Math.lean" . "def _root_.List.total : Nat := 0"))
                   (tuned-lean-tests--definitions "List.total")))
    (should-not (tuned-lean-tests--definitions "Tuned.MarkdownMath.total"))
    (should-not (tuned-lean-tests--definitions "Other.radicand"))
    (should-not (tuned-lean-tests--definitions "nothing"))))

(ert-deftest tuned-lean-jump-takes-the-nearest-namespace ()
  "Inside a namespace its own declaration wins; outside, both are listed."
  (tuned-lean-tests--with-project
      '(("A.lean" . "namespace A
def x : Nat := 0
def use : Nat := x
end A
namespace B
def x : Nat := 1
def use : Nat := x
end B
def use : Nat := x
"))
    (goto-char (point-min))
    (search-forward "def use : Nat := x")
    (should (equal '("def x : Nat := 0")
                   (mapcar #'cdr (tuned-lean-tests--definitions "x"))))
    (search-forward "def use : Nat := x")
    (should (equal '("def x : Nat := 1")
                   (mapcar #'cdr (tuned-lean-tests--definitions "x"))))
    (search-forward "def use : Nat := x")
    (should (= 2 (length (tuned-lean-tests--definitions "x"))))))

(ert-deftest tuned-lean-jump-searches-the-project ()
  "Other files of the project are read, the buffer first; `.lake' is not."
  (tuned-lean-tests--with-project
      '(("src/Main.lean" . "def here : Nat := helper\ndef both : Nat := 0\n")
        ("lakefile.toml" . "name = \"t\"\n")
        ("Lib/Help.lean" . "namespace Lib\ndef helper : Nat := 1\ndef both : Nat := 1\nend Lib\n")
        (".lake/packages/Dep.lean" . "def helper : Nat := 2\n"))
    (should (equal '(("Help.lean" . "def helper : Nat := 1"))
                   (tuned-lean-tests--definitions "helper")))
    (should (equal '(("Main.lean" . "def both : Nat := 0"))
                   (tuned-lean-tests--definitions "both")))
    (should (equal '(("Help.lean" . "def both : Nat := 1"))
                   (tuned-lean-tests--definitions "Lib.both")))))

(ert-deftest tuned-lean-jump-reads-unsaved-buffers ()
  "A buffer visiting a project file is read instead of the disk."
  (tuned-lean-tests--with-project
      '(("Main.lean" . "def here : Nat := fresh\n")
        (".git/HEAD" . "ref: refs/heads/main\n")
        ("Other.lean" . "def old : Nat := 0\n"))
    (with-current-buffer (find-file-noselect
                          (expand-file-name "Other.lean" directory))
      (goto-char (point-max))
      (insert "def fresh : Nat := 1\n"))
    (should (equal '(("Other.lean" . "def fresh : Nat := 1"))
                   (tuned-lean-tests--definitions "fresh")))))

(ert-deftest tuned-lean-jump-name-at-point ()
  "The whole dotted name is taken, wherever in it point is."
  (with-temp-buffer
    (insert "exact (Tuned.Math.radicand_spec s).mp h₁ «odd name».x !b")
    (tuned-lean-mode)
    (dolist (case '(("Tuned" . "Tuned.Math.radicand_spec")
                    ("radicand" . "Tuned.Math.radicand_spec")
                    ("_spec" . "Tuned.Math.radicand_spec")
                    ("mp" . "mp")
                    ("h₁" . "h₁")
                    ("odd " . "«odd name».x")
                    ("!b" . "b")))
      (goto-char (point-min))
      (search-forward (car case))
      (goto-char (match-beginning 0))
      (should (equal (cons (car case) (xref-backend-identifier-at-point
                                       'tuned-lean))
                     case)))))

(ert-deftest tuned-lean-jump-goes-there-and-back ()
  "`xref-find-definitions' moves to the name, and going back returns."
  (tuned-lean-tests--with-project
      '(("Main.lean" . "def here : Nat := there\ndef there : Nat := 0\n"))
    (switch-to-buffer (current-buffer))
    (should (eq 'tuned-lean (xref-find-backend)))
    (goto-char (point-min))
    (search-forward ":= ")
    (let ((start (point)))
      (xref-find-definitions (xref-backend-identifier-at-point 'tuned-lean))
      (should (looking-at-p "there : Nat := 0"))
      (xref-go-back)
      (should (= start (point))))))

;;; The note on a definition

(require 'tuned-lean-doc)

(defun tuned-lean-tests--note (needle)
  "Return the note body at the last occurrence of NEEDLE, or nil."
  (goto-char (point-max))
  (search-backward needle)
  (let ((tuned-lean-doc--hover-version nil))
    (when-let* ((found (tuned-lean-doc--hover-at)))
      (substring-no-properties
       (tuned-lean-doc--hover-body (nth 1 found) (nth 2 found))))))

(ert-deftest tuned-lean-note-shows-signature-and-doc ()
  "A name shows the head of its declaration and its doc comment."
  (tuned-lean-tests--with-project
      '(("Main.lean" . "import Lib\nnamespace Lib\ndef use : Nat := twice 1\nend Lib\n")
        ("lakefile.toml" . "name = \"t\"\n")
        ("Lib.lean" . "namespace Lib
/-- Twice `n`. -/
@[simp]
def twice (n : Nat := 0)
    : Nat := n + n
end Lib
"))
    (tuned-lean-mode)
    (let ((note (tuned-lean-tests--note "twice")))
      (should (string-match-p "\\`def twice (n : Nat := 0)\n    : Nat\nTwice n\\.\n"
                              note))
      (should-not (string-match-p "n \\+ n" note)))))

(ert-deftest tuned-lean-note-shows-only-what-is-visible ()
  "A name in a namespace not opened shows nothing."
  (tuned-lean-tests--with-project
      '(("Main.lean" . "def a : Nat := hidden\nopen B\ndef b : Nat := hidden\n"))
    (with-current-buffer (current-buffer)
      (goto-char (point-max))
      (insert "namespace B\ndef hidden : Nat := 0\nend B\n"))
    (tuned-lean-mode)
    (should-not (progn (goto-char (point-min))
                       (search-forward "hidden")
                       (backward-char)
                       (tuned-lean-doc--hover-at)))
    (goto-char (point-min))
    (search-forward "b : Nat := hid")
    (should (equal "hidden" (nth 1 (tuned-lean-doc--hover-at))))))

(ert-deftest tuned-lean-note-skips-comments-and-its-own-line ()
  "No note in a comment, nor on the declaration itself."
  (with-temp-buffer
    (insert "def x : Nat := 0\n-- x\ndef y : Nat := x\n")
    (tuned-lean-mode)
    (goto-char (point-min))
    (search-forward "def ")
    (should-not (tuned-lean--definition-at-point))
    (search-forward "-- ")
    (should-not (tuned-lean--definition-at-point))
    (search-forward ":= ")
    (should (tuned-lean--definition-at-point))))

(defmacro tuned-lean-tests--at (needle &rest body)
  "Run BODY in a buffer of clashing names, point at the end of NEEDLE."
  (declare (indent 1))
  `(with-temp-buffer
     (insert "def left : Nat := 0
theorem t : left = 0 := by
  left
  exact left -- ([
  repeat left
  first | left
")
     (tuned-lean-mode)
     (goto-char (point-min))
     (search-forward ,needle)
     (backward-char)
     (let ((tuned-lean-doc--hover-version nil))
       ,@body)))

(ert-deftest tuned-lean-word-means-what-its-place-says ()
  "A tactic at the head of a line is one; the same word elsewhere is a name."
  (dolist (case '(("def left" . definition) ("t : left" . definition)
                  ("\n  left" . syntax) ("exact left" . definition)
                  ("  exact" . syntax) ("theorem" . syntax)
                  ("([" . syntax) ("repeat left" . syntax)
                  ("first | left" . syntax)))
    (tuned-lean-tests--at (car case)
      (should (equal (list (car case) (tuned-lean--meaning-at-point))
                     (list (car case) (cdr case)))))))

(ert-deftest tuned-lean-jump-or-doc-and-the-note-agree ()
  "`C-]' jumps where the note names a definition, and documents elsewhere."
  (dolist (case '(("exact left" . jump) ("\n  left" . doc)))
    (tuned-lean-tests--at (car case)
      (let (did)
        (cl-letf (((symbol-function 'xref-find-definitions)
                   (lambda (&rest _) (interactive) (setq did 'jump)))
                  ((symbol-function 'tuned-lean-doc)
                   (lambda () (interactive) (setq did 'doc)))
                  ((symbol-function 'tuned-lean-doc--hover-syntax)
                   (lambda () (list 'syntax-note)))
                  ((symbol-function 'tuned-lean--definition-at-point)
                   (lambda () (list 'definition-note))))
          (tuned-lean-jump-or-doc)
          (should (eq did (cdr case)))
          (should (equal (tuned-lean-doc--hover-at)
                         (if (eq did 'jump)
                             '(definition-note)
                           '(syntax-note)))))))))

(ert-deftest tuned-lean-note-reads-a-file-once ()
  "A file is read again only when it changed."
  (tuned-lean-tests--with-project
      '(("Main.lean" . "def a : Nat := 0\n")
        ("Other.lean" . "def b : Nat := 0\n"))
    (let ((file (expand-file-name "Other.lean" directory)))
      (should (eq (tuned-lean--indexed file) (tuned-lean--indexed file)))
      (write-region "def c : Nat := 0\ndef d : Nat := 0\n" nil file nil 'quiet)
      (should (equal '(("c") ("d"))
                     (mapcar #'car (tuned-lean--indexed file)))))))

(ert-deftest tuned-lean-quote-literal-opens-no-string ()
  "A declaration after `\'\"\'' is still found."
  (with-temp-buffer
    (insert "def q : Char := '\"'\ndef after : Nat := 0\n")
    (tuned-lean-mode)
    (should (member "after" (tuned-lean-tests--imenu-names
                             (tuned-lean-imenu-create-index))))))

(ert-deftest tuned-lean-escape-is-bound-in-lean-files ()
  "ESC in a Lean buffer takes the note away first."
  (should (commandp #'tuned-lean-escape))
  (with-temp-buffer
    (tuned-lean-mode)
    (let ((dismissed nil))
      (cl-letf (((symbol-function 'tuned-lean-doc-hover-dismiss)
                 (lambda () (setq dismissed t)))
                ((symbol-function 'evil-force-normal-state) #'ignore))
        (provide 'tuned-lean-doc)
        (tuned-lean-escape)
        (should dismissed)))))

(provide 'tuned-lean-tests)
;;; tuned-lean-tests.el ends here
