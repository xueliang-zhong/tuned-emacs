;;; tuned-pure-model-tests.el --- differential checks for pure models -*- lexical-binding: t; -*-

;; Run: emacs -Q --batch -L lisp -L tests \
;;        -l tests/tuned-pure-model-tests.el -f ert-run-tests-batch-and-exit
;;
;; Each test writes cases to a file, runs `lake exe tuned-check COMMAND', and
;; compares the output with the real Lisp function.  The check is skipped
;; when `lake' is not on PATH; the Lean CI job runs it with Lean installed.

;;; Code:

(setq load-prefer-newer t)

(require 'ert)
(require 'cl-lib)
(require 'subr-x)
(require 'tuned-jobs)
(require 'tuned-completion)
(require 'tuned-dired)
(require 'tuned-core)
(require 'tuned-modeline)
(require 'tuned-tmux-terminal)
(require 'tuned-parity)
(require 'tuned-quickfix)
(require 'tuned-windows)
(require 'tuned-panel)
(require 'tuned-git-commands)
(require 'tuned-org-babel-async)
(require 'tuned-worker)
(require 'tuned-help)
(require 'tuned-async)
(require 'tuned-lean-doc)
(require 'tuned-lean)
(require 'tuned-lean-lens)
(require 'tuned-elisp-doc)
(require 'tuned-markdown-math)
(require 'tuned-git-core)
(require 'tuned-git-status)
(require 'tuned-git-show)
(require 'tuned-git-gutter)
(require 'tuned-context)
(require 'tuned-perf-probes)
(require 'tuned-git-log)
(require 'tuned-lookup)
(require 'tuned-spell)
(require 'tuned-tagbar)
(require 'tuned-early)
(require 'imenu)
;; tuned-home turns recentf on, which reads and, at exit, writes its save
;; file.  Point it at a temporary file so the tests never touch the real list.
(defvar recentf-save-file)
(defvar recentf-auto-cleanup)
(let ((file (make-temp-file "tuned-pure-recentf-" nil ".eld")))
  (setq recentf-save-file file
        recentf-auto-cleanup 'never)
  (add-hook 'kill-emacs-hook (lambda () (ignore-errors (delete-file file)))))
(require 'tuned-home)

(defconst tuned-pure-model--lean-dir
  (expand-file-name "../lean"
                    (file-name-directory (or load-file-name buffer-file-name)))
  "The directory of the Lean project.")

(defconst tuned-pure-model--seed 20261212
  "The LCG seed; keep it fixed so a failure can be replayed.")

(defun tuned-pure-model--require-lake ()
  "Fail when Lean is required but `lake' is missing; skip otherwise."
  (unless (executable-find "lake")
    (if (getenv "TUNED_REQUIRE_LEAN")
        (ert-fail "lake is required (TUNED_REQUIRE_LEAN) but is not on PATH")
      (ert-skip "lake is not on PATH; the Lean CI job runs this test"))))

(defun tuned-pure-model--assert-source (feature)
  "In CI, refuse to test FEATURE when it was loaded from byte code."
  (when (getenv "TUNED_REQUIRE_LEAN")
    (let ((file (symbol-file feature 'defun)))
      (when (and file (string-suffix-p ".elc" file))
        (ert-fail (format "%s was loaded from %s, not source" feature file))))))

(defun tuned-pure-model--next (state)
  "Return (VALUE . NEXT-STATE) from the LCG STATE."
  (let ((next (logand (+ (* state 1103515245) 12345) #x7fffffff)))
    (cons next next)))

(defun tuned-pure-model--pick (items state)
  "Return (ITEM . NEXT-STATE) choosing from ITEMS with STATE."
  (let* ((step (tuned-pure-model--next state))
         (item (nth (mod (car step) (length items)) items)))
    (cons item (cdr step))))

(defun tuned-pure-model--string (alphabet length state)
  "Return (STRING . NEXT-STATE) of LENGTH characters from ALPHABET."
  (let ((parts nil)
        (state state))
    (dotimes (_ length)
      (let ((step (tuned-pure-model--pick alphabet state)))
        (push (car step) parts)
        (setq state (cdr step))))
    (cons (apply #'concat (nreverse parts)) state)))

(defun tuned-pure-model--lines (cases)
  "Write CASES to a temporary file and return its name.
The caller must delete the file."
  (let ((file (make-temp-file "tuned-pure-cases" nil ".txt")))
    (with-temp-file file
      (insert (mapconcat #'identity cases "\n") "\n"))
    file))

(defun tuned-pure-model--run (command cases)
  "Run COMMAND on CASES in the Lean checker and return its output lines."
  (let ((file (tuned-pure-model--lines cases)))
    (unwind-protect
        (let ((default-directory tuned-pure-model--lean-dir)
              (errors (generate-new-buffer " *tuned-check-stderr*")))
          (unwind-protect
              (with-temp-buffer
                (let ((proc (make-process
                             :name "tuned-check"
                             :buffer (current-buffer)
                             :stderr errors
                             :sentinel #'ignore
                             :command (list "lake" "exe" "tuned-check"
                                            command file))))
                  (while (process-live-p proc)
                    (accept-process-output proc 0.1))
                  (unless (eq (process-exit-status proc) 0)
                    (ert-fail
                     (format "lake exe tuned-check %s failed (%s): %s"
                             command (process-exit-status proc)
                             (with-current-buffer errors (buffer-string)))))
                  (split-string (buffer-string) "\n" t)))
            ;; The pipe that fills ERRORS can outlive the checker by a moment:
            ;; do not ask whether to kill it.
            (let ((kill-buffer-query-functions nil))
              (kill-buffer errors))))
      (delete-file file))))

(defun tuned-pure-model--compare (command cases expected)
  "Compare the checker's output for COMMAND and CASES with EXPECTED."
  (tuned-pure-model--require-lake)
  (let ((actual (tuned-pure-model--run command cases)))
    (cl-loop for case in cases
             for want in expected
             for got in actual
             for index from 0
             unless (equal got want)
             do (ert-fail
                 (format "%s case %d %S\n  Lean: %s\n  Lisp: %s"
                         command index case got want)))
    (should (= (length actual) (length cases)))))

;;; The window of what Lean sees

(defun tuned-pure-model--lens-span ()
  "Return a random span, small so that places often coincide."
  (let* ((l1 (1+ (random 4))) (c1 (random 4))
         (l2 (+ l1 (random 3))) (c2 (if (= l1 l2) (+ c1 (random 4)) (random 4))))
    (list l1 c1 l2 c2)))

(defun tuned-pure-model--lens-words (numbers)
  "Return NUMBERS as the checker reads them."
  (mapconcat #'number-to-string numbers " "))

(ert-deftest tuned-pure-model-lean-lens-pick ()
  "The tactic and the expansion shown are those the model picks."
  (tuned-pure-model--assert-source 'tuned-lean-lens)
  (random "lean-lens-pick")
  (let (cases expected)
    (dotimes (_ 1500)
      (let* ((spans (cl-loop repeat (random 7)
                             collect (tuned-pure-model--lens-span)))
             (place (cons (1+ (random 6)) (random 5)))
             (blank (zerop (random 2)))
             (floor (1+ (random 4)))
             (dirty (and (zerop (random 2))
                         (cons (1+ (random 5)) (random 5))))
             (picked (tuned-lean-lens--pick-now place blank floor dirty spans))
             (macro (tuned-lean-lens--pick-macro place spans)))
        (push (string-join
               (append (list (tuned-pure-model--lens-words
                              (list (car place) (cdr place)
                                    (if blank 1 0) floor))
                             (if dirty
                                 (format "%d %d" (car dirty) (cdr dirty))
                               "-"))
                       (mapcar #'tuned-pure-model--lens-words spans))
               ";")
              cases)
        (push (concat (if picked
                          (format "%s %s" (car picked)
                                  (tuned-pure-model--lens-words (cdr picked)))
                        "none")
                      ";"
                      (if macro (tuned-pure-model--lens-words macro) "none"))
              expected)))
    (tuned-pure-model--compare "lenspick" cases expected)))

(ert-deftest tuned-pure-model-lean-lens-after ()
  "What may be shown of a tactic is what the model allows."
  (tuned-pure-model--assert-source 'tuned-lean-lens)
  (random "lean-lens-after")
  (let (cases expected)
    (dotimes (_ 1000)
      (let ((dirty (and (< 0 (random 4)) (cons (1+ (random 5)) (random 5))))
            (tactic (tuned-pure-model--lens-span))
            (errors (cl-loop repeat (random 3)
                             collect (tuned-pure-model--lens-span))))
        (push (string-join
               (append (list (if dirty
                                 (format "%d %d" (car dirty) (cdr dirty))
                               "-")
                             (tuned-pure-model--lens-words tactic))
                       (mapcar #'tuned-pure-model--lens-words errors))
               ";")
              cases)
        (push (symbol-name (tuned-lean-lens--after dirty errors tactic))
              expected)))
    (tuned-pure-model--compare "lensafter" cases expected)))

(ert-deftest tuned-pure-model-lean-lens-chain ()
  "Expansions are chained and cut as the model does."
  (tuned-pure-model--assert-source 'tuned-lean-lens)
  (random "lean-lens-chain")
  (let ((pool ["a" "b" "c" "x % y" "50%" "f%" "binop% a" "%" "_%"])
        cases expected)
    (dotimes (_ 1500)
      (let* ((word (lambda () (aref pool (random (if (zerop (random 3)) 9 3)))))
             (source (funcall word))
             (steps (cl-loop repeat (random 8)
                             collect (cons (funcall word) (funcall word))))
             (chain (tuned-lean-lens--chain source steps)))
        (push (string-join
               (cons source (mapcar (lambda (s) (concat (car s) "|" (cdr s)))
                                    steps))
               "\t")
              cases)
        (push (concat "=" (string-join chain "|") "\t"
                      (string-join (tuned-lean-lens--shown chain) "|"))
              expected)))
    (tuned-pure-model--compare "lenschain" cases expected)))

(ert-deftest tuned-pure-model-lean-lens-result ()
  "A block, its end and an idle tactic are told apart as the model does."
  (tuned-pure-model--assert-source 'tuned-lean-lens)
  (random "lean-lens-result")
  (let ((goals (lambda ()
                 (nth (random 3) '(("no goals") ("a") ("a" "b")))))
        cases expected)
    (dotimes (_ 1000)
      (let ((tactic (tuned-pure-model--lens-span))
            (others (cl-loop repeat (random 4)
                             collect (tuned-pure-model--lens-span)))
            (before (funcall goals))
            (after (funcall goals)))
        (push (string-join
               (append (list (tuned-pure-model--lens-words tactic)
                             (string-join before "|")
                             (string-join after "|"))
                       (mapcar #'tuned-pure-model--lens-words others))
               ";")
              cases)
        (push (symbol-name (tuned-lean-lens--result
                            (tuned-lean-lens--block-p tactic others)
                            before after))
              expected)))
    (tuned-pure-model--compare "lensresult" cases expected)))

(ert-deftest tuned-pure-model-lean-lens-mix ()
  "A background is mixed as the model mixes it."
  (tuned-pure-model--assert-source 'tuned-lean-lens)
  (random "lean-lens-mix")
  (let (cases expected)
    (dotimes (_ 500)
      (let ((numbers (list (random 256) (random 256) (random 101))))
        (push (tuned-pure-model--lens-words numbers) cases)
        (push (number-to-string (apply #'tuned-lean-lens--mix numbers))
              expected)))
    (tuned-pure-model--compare "lensmix" cases expected)))

(ert-deftest tuned-pure-model-lean-lens-verdict ()
  "A declaration is called proved only where the model calls it so."
  (tuned-pure-model--assert-source 'tuned-lean-lens)
  (random "lean-lens-verdict")
  (let ((pool ["propext" "Quot.sound" "Classical.choice" "sorryAx" "mine" "its"])
        cases expected)
    (dotimes (_ 1500)
      (let* ((dirty (and (zerop (random 3)) (cons (1+ (random 5)) (random 5))))
             (decl (tuned-pure-model--lens-span))
             (axioms (cl-loop repeat (random 4)
                              collect (aref pool (random (length pool)))))
             (errors (and (zerop (random 3))
                          (list (tuned-pure-model--lens-span))))
             (got (tuned-lean-lens--verdict dirty errors decl axioms)))
        (push (string-join
               (append (list (if dirty
                                 (format "%d %d" (car dirty) (cdr dirty))
                               "-")
                             (tuned-pure-model--lens-words decl)
                             (string-join axioms " "))
                       (mapcar #'tuned-pure-model--lens-words errors))
               ";")
              cases)
        (push (if (consp got)
                  (concat "assumes " (string-join (cdr got) " "))
                (symbol-name got))
              expected)))
    (tuned-pure-model--compare "lensverdict" cases expected)))

(ert-deftest tuned-pure-model-lean-lens-closes ()
  "The end of a proof is announced where the model announces it."
  (tuned-pure-model--assert-source 'tuned-lean-lens)
  (random "lean-lens-closes")
  (let (cases expected)
    (dotimes (_ 1500)
      (let ((proved (< 0 (random 4)))
            (decl (tuned-pure-model--lens-span))
            (tactic (tuned-pure-model--lens-span))
            (after (nth (random 3) '(("no goals") ("no goals") ("⊢ P"))))
            (others (cl-loop repeat (random 3)
                             collect (tuned-pure-model--lens-span))))
        (push (string-join
               (append (list (if proved "1" "0")
                             (tuned-pure-model--lens-words decl)
                             (tuned-pure-model--lens-words tactic)
                             (string-join after "|"))
                       (mapcar #'tuned-pure-model--lens-words others))
               ";")
              cases)
        (push (if (tuned-lean-lens--closes (if proved 'proved 'holed)
                                           decl tactic others after)
                  "1" "0")
              expected)))
    (tuned-pure-model--compare "lenscloses" cases expected)))

(ert-deftest tuned-pure-model-lean-lens-mark ()
  "The columns marked in the source line are the model's."
  (tuned-pure-model--assert-source 'tuned-lean-lens)
  (random "lean-lens-mark")
  (let (cases expected)
    (dotimes (_ 1000)
      (let* ((indent (random 5))
             (length (random 8))
             (tactic (tuned-pure-model--lens-span))
             (mark (tuned-lean-lens--mark indent length tactic)))
        (push (format "%d %d;%s" indent length
                      (tuned-pure-model--lens-words tactic))
              cases)
        (push (format "%d %d" (car mark) (cdr mark)) expected)))
    (tuned-pure-model--compare "lensmark" cases expected)))

(ert-deftest tuned-pure-model-lean-lens-auto ()
  "Lean reads on its own where the model says."
  (tuned-pure-model--assert-source 'tuned-lean-lens)
  (let (cases expected)
    (dolist (auto '(nil t))
      (dolist (window '(nil t))
        (dolist (state '(nil t))
          (push (format "%d;%d;%d" (if auto 1 0) (if window 1 0) (if state 1 0))
                cases)
          (push (format "%d;%d"
                        (if (tuned-lean-lens--starts-on-visit auto state) 1 0)
                        (if (tuned-lean-lens--reruns-on-save auto window state)
                            1 0))
                expected))))
    (tuned-pure-model--compare "lensauto" cases expected)))

(ert-deftest tuned-pure-model-lean-spin ()
  "The loaders of the jobs of Lean run where the model says, at every step."
  (tuned-pure-model--assert-source 'tuned-lean)
  (random "lean-spin")
  (let (cases expected)
    (dotimes (_ 500)
      (let (jobs words states)
        (dotimes (_ (1+ (random 14)))
          (let* ((buffer (1+ (random 3)))
                 (kind (random 3))
                 (job (cons buffer kind))
                 (begin (zerop (random 2))))
            (push (format "%s%d:%d" (if begin "b" "f") buffer kind) words)
            (setq jobs (if begin
                           (tuned-lean--jobs-begin jobs job)
                         (tuned-lean--jobs-finish jobs job)))
            (let ((on (tuned-lean--spinning-among (mapcar #'car jobs) '(1 2 3))))
              (push (mapconcat (lambda (b) (if (memq b on) "1" "0"))
                               '(1 2 3) "")
                    states))))
        (push (string-join (reverse words) " ") cases)
        (push (concat "=" (string-join (reverse states) "/")) expected)))
    (tuned-pure-model--compare "leanspin" cases expected)))

(ert-deftest tuned-pure-model-lean-lens-statement ()
  "The statement of a declaration shows where the model shows it."
  (tuned-pure-model--assert-source 'tuned-lean-lens)
  (let (cases expected)
    (dolist (a '(nil t))
      (dolist (b '(nil t))
        (dolist (c '(nil t))
          (dolist (d '(nil t))
            (push (mapconcat (lambda (x) (if x "1" "0")) (list a b c d) ";")
                  cases)
            (push (if (tuned-lean-lens--statement-shown a b c d) "1" "0")
                  expected)))))
    (tuned-pure-model--compare "lensstatement" cases expected)))

(ert-deftest tuned-pure-model-lean-lens-suggest ()
  "The suggestion that goes with a tactic is the model's."
  (tuned-pure-model--assert-source 'tuned-lean-lens)
  (random "lean-lens-suggest")
  (let (cases expected)
    (dotimes (_ 500)
      (let* ((tactic (tuned-pure-model--lens-span))
             (suggestions (cl-loop repeat (random 5)
                                   collect (list (1+ (random 4)) (random 4)
                                                 (format "s%d" (random 9))))))
        (push (string-join
               (cons (tuned-pure-model--lens-words tactic)
                     (mapcar (lambda (s) (format "%d %d %s" (nth 0 s) (nth 1 s)
                                                 (nth 2 s)))
                             suggestions))
               ";")
              cases)
        (push (or (tuned-lean-lens--suggestion tactic suggestions) "-")
              expected)))
    (tuned-pure-model--compare "lenssuggest" cases expected)))

(ert-deftest tuned-pure-model-lean-lens-steps ()
  "The rewrite steps shown are the model's."
  (tuned-pure-model--assert-source 'tuned-lean-lens)
  (random "lean-lens-steps")
  (let (cases expected)
    (dotimes (_ 500)
      (let* ((tactic (tuned-pure-model--lens-span))
             (steps (cl-loop repeat (random 6)
                             collect (append (tuned-pure-model--lens-span)
                                             (list (format "r%d" (random 9))))))
             (step-str (lambda (s)
                         (format "%d %d %d %d %s"
                                 (nth 0 s) (nth 1 s) (nth 2 s) (nth 3 s)
                                 (nth 4 s)))))
        (push (string-join
               (cons (tuned-pure-model--lens-words tactic)
                     (mapcar step-str steps))
               ";")
              cases)
        (push (if-let* ((found (tuned-lean-lens--steps tactic steps)))
                  (mapconcat (lambda (s) (nth 4 s)) found ",")
                "-")
              expected)))
    (tuned-pure-model--compare "lenssteps" cases expected)))

;;; What the window says of a `rw', a `simp' and an `omega'

(defun tuned-pure-model--pick-from (items)
  "Return a random element of ITEMS."
  (nth (random (length items)) items))

(defun tuned-pure-model--lens-lines (&optional max)
  "Return random goal lines, some indented, as lines of a goal."
  (cl-loop repeat (random (or max 6))
           collect (tuned-pure-model--pick-from
                    '("a : Nat" "  : Nat" "h : x = y" "      y" "⊢ A"
                      "⊢ B ∧" "      C" "case succ" "  a : Nat"))))

(ert-deftest tuned-pure-model-lean-lens-groups ()
  "Lines are grouped as the model groups them."
  (tuned-pure-model--assert-source 'tuned-lean-lens)
  (random "lean-lens-groups")
  (let (cases expected)
    (dotimes (_ 500)
      (let ((lines (or (tuned-pure-model--lens-lines 8) (list "x"))))
        (push (string-join lines "|") cases)
        (push (mapconcat (lambda (group) (string-join group "|"))
                         (tuned-lean-lens--entries lines) "/")
              expected)))
    (tuned-pure-model--compare "lensgroups" cases expected)))

(ert-deftest tuned-pure-model-lean-lens-differing ()
  "The lines of a goal that a step changed are the model's."
  (tuned-pure-model--assert-source 'tuned-lean-lens)
  (random "lean-lens-differing")
  (let (cases expected)
    (dotimes (_ 800)
      (let ((previous (tuned-pure-model--lens-lines))
            (lines (tuned-pure-model--lens-lines)))
        (push (concat (string-join previous "|") ";" (string-join lines "|"))
              cases)
        (push (concat "=" (string-join
                           (tuned-lean-lens--differing previous lines) "|"))
              expected)))
    (tuned-pure-model--compare "lensdiffer" cases expected)))

(ert-deftest tuned-pure-model-lean-lens-number ()
  "The number of a step is the model's, with and without the circled digits."
  (tuned-pure-model--assert-source 'tuned-lean-lens)
  (let (cases expected)
    (dolist (ok '(0 1))
      (dotimes (n 16)
        (push (format "%d %d" ok n) cases)
        (push (cl-letf (((symbol-function 'char-displayable-p)
                         (lambda (_) (= ok 1))))
                (tuned-lean-lens--number n))
              expected)))
    (tuned-pure-model--compare "lensnumber" (nreverse cases) (nreverse expected))))

(ert-deftest tuned-pure-model-lean-lens-split ()
  "A list is cut at its top-level commas as the model cuts it."
  (tuned-pure-model--assert-source 'tuned-lean-lens)
  (random "lean-lens-split")
  (let (cases expected)
    (dotimes (_ 800)
      (let ((text (apply #'concat
                         (cl-loop repeat (1+ (random 6))
                                  collect (tuned-pure-model--pick-from
                                           '("a" "f(x, y)" "[1, 2]" "{p, q}"
                                             "," ", " " " ")" "(" "if a then b"
                                             "↑n" "]" "x"))))))
        (push text cases)
        (push (concat (string-join (tuned-lean-lens--split-top text) "|") "#")
              expected)))
    (tuned-pure-model--compare "lenssplit" cases expected)))

(ert-deftest tuned-pure-model-lean-lens-linear ()
  "A linear form is written as the model writes it."
  (tuned-pure-model--assert-source 'tuned-lean-lens)
  (random "lean-lens-linear")
  (let (cases expected)
    (dotimes (_ 800)
      (let ((coefficients (cl-loop repeat (random 5) collect (- (random 7) 3)))
            (atoms (cl-loop repeat (random 5)
                            collect (tuned-pure-model--pick-from
                                     '("a" "↑b" "x y" "p + -q" "if c then d"))))
            (constant (- (random 7) 3)))
        (push (format "%s;%s;%d"
                      (string-join (mapcar #'number-to-string coefficients) ",")
                      (string-join atoms ",") constant)
              cases)
        (push (concat "=" (tuned-lean-lens--linear coefficients atoms constant))
              expected)))
    (tuned-pure-model--compare "lenslinear" cases expected)))

(ert-deftest tuned-pure-model-lean-lens-constraint ()
  "A constraint of Lean is read as the model reads it."
  (tuned-pure-model--assert-source 'tuned-lean-lens)
  (random "lean-lens-constraint")
  (let (cases expected)
    (dotimes (_ 800)
      (let* ((terms (cl-loop repeat (1+ (random 4))
                             collect (pcase (random 4)
                                       (0 (format "%d" (- (random 9) 4)))
                                       (_ (format "%d * x%d" (- (random 7) 3)
                                                  (random 5))))))
             (text (concat (string-join terms " + ")
                           (tuned-pure-model--pick-from
                            '(" ≥ 0" " = 0" " ≥ 0" " > 0" "")))))
        (let ((names (cl-loop repeat (random 5)
                              collect (tuned-pure-model--pick-from
                                       '("a" "↑b" "c" "x y")))))
          (push (format "%s;%s" text (string-join names ",")) cases)
          (push (if-let* ((c (tuned-lean-lens--omega-constraint text names)))
                    (concat "=" c)
                  "-")
                expected))))
    (tuned-pure-model--compare "lensconstraint" cases expected)))

(ert-deftest tuned-pure-model-lean-lens-vectors ()
  "The vectors of a line are written over the atoms as the model writes them."
  (tuned-pure-model--assert-source 'tuned-lean-lens)
  (random "lean-lens-vectors")
  (let (cases expected)
    (dotimes (_ 800)
      (let ((names (cl-loop repeat (random 4)
                            collect (tuned-pure-model--pick-from
                                     '("a" "↑b" "c" "x y"))))
            (line (apply #'concat
                         (cl-loop repeat (1+ (random 4))
                                  collect (tuned-pure-model--pick-from
                                           '("[1, -1] ∈ [0, ∞)" "[0, 2] ∈ ∅"
                                             "• " "[1] ∈ {0}" "[ ] ∈ x" "[x] ∈ y"
                                             "[1, -1]∈" "[-2, 0, 1] ∈ (-∞, 5]"
                                             " : " "[" "] ∈" "[,] ∈"))))))
        (push (format "%s;%s" (string-join names ",") line) cases)
        (push (concat "=" (tuned-lean-lens--omega-vectors line names))
              expected)))
    (tuned-pure-model--compare "lensvectors" cases expected)))

(ert-deftest tuned-pure-model-lean-lens-facts ()
  "The assumptions of a line are written as facts as the model writes them."
  (tuned-pure-model--assert-source 'tuned-lean-lens)
  (random "lean-lens-facts")
  (let (cases expected)
    (dolist (ok '(0 1))
      (dotimes (_ 300)
        (let ((line (apply #'concat
                           (cl-loop repeat (1+ (random 4))
                                    collect (tuned-pure-model--pick-from
                                             '("assumption 0" "assumption 4"
                                               "assumption 12" "assumption x"
                                               "assumption" "assumption  3"
                                               " : " "fact" "assumptions 5"))))))
          (push (format "%d;%s" ok line) cases)
          (push (cl-letf (((symbol-function 'char-displayable-p)
                           (lambda (_) (= ok 1))))
                  (let ((r (tuned-lean-lens--omega-facts line)))
                    (concat "=" (car r) "#"
                            (mapconcat #'number-to-string (cdr r) ","))))
                expected))))
    (tuned-pure-model--compare "lensfacts" (nreverse cases) (nreverse expected))))

(defun tuned-pure-model--omega-constraint-line ()
  "Return a random `Adding proof of' line of a trace, at a random depth."
  (format "[omega] Adding proof of %s %s 0"
          (string-join
           (cl-loop repeat (1+ (random 4))
                    collect (if (zerop (random 4))
                                (format "%d" (- (random 9) 4))
                              (format "%d * x%d" (- (random 7) 3)
                                      (1+ (random 4)))))
           " + ")
          (tuned-pure-model--pick-from '("≥" "≥" "="))))

(defun tuned-pure-model--omega-justification (pad)
  "Return the lines of a random justification, PAD spaces in."
  (cons (concat pad "[omega] Justification:")
        (cl-loop repeat (1+ (random 5))
                 collect (concat (make-string (+ (length pad) 4 (* 2 (random 3))) ?\s)
                                 (format (tuned-pure-model--pick-from
                                          '("[1, -1] ∈ ∅: combination of:"
                                            "• [1, -1] ∈ [0, ∞): assumption %d"
                                            "• [0, 1] ∈ {0}: assumption %d"
                                            "[-1, 1, 0] ∈ (-∞, 5]: tidying up:"
                                            "• [1] ∈ [3, ∞): assumption %d"
                                            "• [2, 1, 1] ∈ [1, 5]: -1 * x + 1 * y combo of:"
                                            "• [0] ∈ [0, ∞): assumption %d"))
                                         (random 14)
                                         (random 14)
                                         (random 14)
                                         (random 14))))))

(defun tuned-pure-model--omega-atoms (pad)
  "Return the lines of a random atoms list, PAD spaces in, maybe over lines."
  (let* ((atoms (cl-loop repeat (random 4)
                         collect (tuned-pure-model--pick-from
                                  '("↑b" "↑a" "↑(b - a)" "x" "if p then q else r"
                                    "↑a.long.name.here"))))
         (text (format "Atoms: [%s]" (string-join atoms ", ")))
         (at (and (> (length atoms) 1) (zerop (random 2))
                  (string-search ", " text))))
    (append (list (concat pad "[omega] Extracted linear arithmetic problem:"))
            (if at
                (list (concat pad "    " (substring text 0 (1+ at)))
                      (concat pad "      " (string-trim (substring text (1+ at)))))
              (list (concat pad "    " text)))
            (list (concat pad "    impossible")))))

(defun tuned-pure-model--omega-run (pad)
  "Return the lines of a random run of an `omega', PAD spaces in."
  (append (list (concat pad "[omega] adding fact: p"))
          (cl-loop repeat (random 8)
                   collect (concat pad (tuned-pure-model--omega-constraint-line)))
          (tuned-pure-model--omega-atoms pad)
          (when (> (random 4) 0)
            (tuned-pure-model--omega-justification pad))))

(defun tuned-pure-model--omega-trace ()
  "Return a random trace of an `omega', as a list of lines."
  (let (lines)
    (dotimes (_ (1+ (random 3)))
      (setq lines
            (append lines
                    (list "[omega] analyzing 3 hypotheses:" "    [Nat, a ≤ b]")
                    (tuned-pure-model--omega-run "")
                    (when (zerop (random 2))
                      (append
                       (list "[omega] Case splitting on a ∧" "      b ∨ c")
                       (cl-loop repeat (1+ (random 3))
                                append (append
                                        (list "[omega] ✅️ Assuming fact:"
                                              "      a ∧"
                                              "        b")
                                        (tuned-pure-model--omega-run "  "))))))))
    (when (zerop (random 5))
      (push "garbage before the trace" lines))
    lines))

(ert-deftest tuned-pure-model-lean-lens-omega ()
  "What the window says of an omega's trace is the model's."
  (tuned-pure-model--assert-source 'tuned-lean-lens)
  (random "lean-lens-omega")
  (let (cases expected)
    (dolist (ok '(0 1))
      (dotimes (_ 300)
        (let ((lines (tuned-pure-model--omega-trace)))
          (push (format "%d;%s" ok (string-join lines "~")) cases)
          (push (cl-letf (((symbol-function 'char-displayable-p)
                           (lambda (_) (= ok 1))))
                  (if-let* ((text (tuned-lean-lens--omega-text-of
                                   (string-join lines "\n"))))
                      (concat "=" (string-replace "\n" "~" text))
                    "-"))
                expected))))
    (tuned-pure-model--compare "lensomega" (nreverse cases) (nreverse expected))))

(defun tuned-pure-model--text-parts (text)
  "Return the parts of TEXT, the text of a tactic, in the order they are drawn."
  (let (found (pos 0))
    (while (< pos (length text))
      (let ((role (get-text-property pos 'tuned-lean-lens-section text))
            (next (next-single-property-change pos 'tuned-lean-lens-section
                                               text (length text))))
        (when role
          (push (cons pos (pcase role ('rewrite 'steps) (_ role))) found))
        (setq pos next)))
    (dolist (note '("The goals are unchanged." "The tactic has changed"
                    "Changed since Lean read"))
      (when-let* ((at (string-search note text)))
        (push (cons at 'note) found)))
    (when-let* ((at (string-search "The tactic failed." text)))
      (push (cons at 'failed) found))
    (mapcar #'cdr (sort found (lambda (a b) (< (car a) (car b)))))))

(ert-deftest tuned-pure-model-lean-lens-layout ()
  "The sections of a tactic come in the order the model gives."
  (tuned-pure-model--assert-source 'tuned-lean-lens)
  (random "lean-lens-layout")
  (let (cases expected)
    (dotimes (_ 1200)
      (let* ((after (tuned-pure-model--pick-from '("⊢ B" "no goals" "⊢ A")))
             (tactic (list 3 2 3 9 "⊢ A" after))
             (tactics (and (zerop (random 2))
                           (list (list 3 4 3 6 "⊢ A" "⊢ C"))))
             (where (tuned-pure-model--pick-from '(here above around)))
             (dirty (tuned-pure-model--pick-from '(nil (3 . 5) (2 . 0) (9 . 0))))
             (errors (tuned-pure-model--pick-from
                      '(nil ((3 3 3 4 "boom")) ((8 0 8 1 "elsewhere")))))
             (steps (tuned-pure-model--pick-from
                     '(nil ((3 3 3 4 "h" "⊢ B")) ((8 0 8 1 "z" "⊢ Z")))))
             (suggestions (tuned-pure-model--pick-from
                           '(nil ((3 2 "simp only [foo]")) ((8 0 "exact x")))))
             (state (tuned-lean-lens--after dirty errors tactic))
             (result (tuned-lean-lens--result
                      (tuned-lean-lens--block-p tactic tactics)
                      (list "⊢ A") (list after)))
             (text (tuned-lean-lens--tactic-text
                    (cons where tactic) dirty errors tactics steps
                    suggestions)))
        (push (format "%d %s %s %d %d"
                      (if (eq where 'above) 1 0) state result
                      (if (tuned-lean-lens--steps tactic steps) 1 0)
                      (if (tuned-lean-lens--suggestion tactic suggestions) 1 0))
              cases)
        (push (mapconcat #'symbol-name (tuned-pure-model--text-parts text) ",")
              expected)))
    (tuned-pure-model--compare "lenslayout" (nreverse cases) (nreverse expected))))

(ert-deftest tuned-pure-model-lean-lens-layout-all ()
  "The parts of a tactic are the model's for every state, result and flag."
  (tuned-pure-model--assert-source 'tuned-lean-lens)
  (let (cases expected)
    (dolist (above '(0 1))
      (dolist (state '(goals stale failed unread))
        (dolist (result '(hidden same changed))
          (dolist (steps '(0 1))
            (dolist (said '(0 1))
              (push (format "%d %s %s %d %d" above state result steps said)
                    cases)
              (push (mapconcat #'symbol-name
                               (tuned-lean-lens--layout
                                (= above 1) state result (= steps 1)
                                (= said 1))
                               ",")
                    expected))))))
    (tuned-pure-model--compare "lenslayout" (nreverse cases) (nreverse expected))))

(ert-deftest tuned-pure-model-lean-lens-fold ()
  "TAB and S-TAB fold what the model folds, at every step."
  (tuned-pure-model--assert-source 'tuned-lean-lens)
  (random "lean-lens-fold")
  (let (cases expected)
    (dotimes (_ 500)
      (let (folds words states)
        (dotimes (_ (1+ (random 12)))
          (if (zerop (random 3))
              (let ((present (cl-loop for k from 1 to 4
                                      when (zerop (random 2)) collect k)))
                (push (format "a%s" (mapconcat #'number-to-string present ","))
                      words)
                (setq folds (tuned-lean-lens--toggle-all-folds folds present)))
            (let ((kind (1+ (random 4))))
              (push (format "t%d" kind) words)
              (setq folds (tuned-lean-lens--toggle-fold folds kind))))
          (push (mapconcat (lambda (k) (if (memq k folds) "1" "0"))
                           '(1 2 3 4) "")
                states))
        (push (string-join (reverse words) " ") cases)
        (push (concat "=" (string-join (reverse states) "/")) expected)))
    (tuned-pure-model--compare "lensfold" cases expected)))

(ert-deftest tuned-pure-model-lean-lens-section ()
  "The section at a place is the model's."
  (tuned-pure-model--assert-source 'tuned-lean-lens)
  (random "lean-lens-section")
  (let (cases expected)
    (dotimes (_ 500)
      (let* ((sections (cl-loop repeat (random 5)
                                collect (let ((a (random 8)))
                                          (list a (+ a (random 5)) (random 4)))))
             (p (random 12))
             (found (tuned-lean-lens--section-at sections p)))
        (push (string-join (cons (number-to-string p)
                                 (mapcar (lambda (s) (mapconcat #'number-to-string s " "))
                                         sections))
                           ";")
              cases)
        (push (if found (mapconcat #'number-to-string found " ") "-") expected)))
    (tuned-pure-model--compare "lenssection" cases expected)))

(ert-deftest tuned-pure-model-lean-lens-local ()
  "The type of a name is looked up as the model looks it up."
  (tuned-pure-model--assert-source 'tuned-lean-lens)
  (random "lean-lens-local")
  (let ((names ["a" "b" "c" "d"])
        (types ["A" "B" "C"])
        cases expected)
    (dotimes (_ 600)
      (let* ((hyps (lambda ()
                     (cl-loop repeat (random 4)
                              collect (cons (cl-loop repeat (1+ (random 2))
                                                     collect (aref names (random 4)))
                                            (aref types (random 3))))))
             (name (aref names (random 4)))
             (goals (funcall hyps))
             (statement (funcall hyps))
             (encode (lambda (hs)
                       (mapconcat (lambda (h)
                                    (format "%s:%s" (string-join (car h) ",") (cdr h)))
                                  hs "|"))))
        (push (format "%s;%s;%s" name (funcall encode goals)
                      (funcall encode statement))
              cases)
        (push (or (tuned-lean-lens--local-type name goals statement) "-")
              expected)))
    (tuned-pure-model--compare "lenslocal" cases expected)))

(ert-deftest tuned-pure-model-lean-lens-fresh ()
  "The goal lines marked new are the model's."
  (tuned-pure-model--assert-source 'tuned-lean-lens)
  (random "lean-lens-fresh")
  (let ((words (lambda ()
                 (cl-loop repeat (random 6)
                          collect (nth (random 4) '("a" "b" "c" "d")))))
        cases expected)
    (dotimes (_ 500)
      (let ((before (funcall words))
            (after (funcall words)))
        (push (concat (string-join before " ") ";" (string-join after " "))
              cases)
        (push (concat "=" (mapconcat (lambda (new) (if new "1" "0"))
                                     (tuned-lean-lens--fresh before after) ""))
              expected)))
    (tuned-pure-model--compare "lensfresh" cases expected)))

(ert-deftest tuned-pure-model-lean-lens-step ()
  "Edits and runs, in any order, leave the state the model leaves."
  (tuned-pure-model--assert-source 'tuned-lean-lens)
  (random "lean-lens-step")
  (let (cases expected)
    (dotimes (_ 1500)
      (let ((state nil) (edits 0) words starts)
        (dotimes (_ (1+ (random 12)))
          (pcase (random 3)
            (0 (let ((offset (random 20)))
                 (push (format "e%d" offset) words)
                 (setq edits (1+ edits)
                       state (tuned-lean-lens--step state (list 'edit offset)))))
            (1 (push "s" words)
               (push (cons (or (plist-get state :next) 0) edits) starts)
               (setq state (tuned-lean-lens--step state '(start))))
            (_ (let* ((gen (random (1+ (length starts))))
                      (ok (< 0 (random 4)))
                      ;; The data of a run stands for its snapshot.
                      (data (and ok (or (cdr (assq gen starts)) 0))))
                 (push (format "d%d%s" gen (if ok "+" "-")) words)
                 (setq state (tuned-lean-lens--step
                              state (list 'done gen data)))))))
        (push (string-join (nreverse words) " ") cases)
        (let ((table (plist-get state :table))
              (run (plist-get state :run))
              (first (lambda (d) (if d (number-to-string d) "-"))))
          (push (format "%s %s %d"
                        (if table
                            (format "%d:%s" (car table)
                                    (funcall first (cdr table)))
                          "none")
                        (if run
                            (format "%d:%s" (car run) (funcall first (cdr run)))
                          "none")
                        (or (plist-get state :next) 0))
                expected))))
    (tuned-pure-model--compare "lensstep" cases expected)))

;;; Truncate

(defconst tuned-pure-model--truncate-alphabet
  '("a" "b" "c" " " "中" "文")
  "Characters whose display width the Lean model knows exactly.")

(ert-deftest tuned-pure-model-truncate-agrees ()
  "The Lean truncate model and `tuned-jobs--truncate' agree."
  (tuned-pure-model--assert-source 'tuned-jobs)
  (let ((state tuned-pure-model--seed)
        (cases nil)
        (expected nil))
    (cl-labels ((record (width text)
                  (push (format "%d\t%s" width text) cases)
                  (let ((out (tuned-jobs--truncate text width)))
                    (push (format "%s\t%d" out (string-width out)) expected)))
                (random-text (length)
                  (let ((step (tuned-pure-model--string
                               tuned-pure-model--truncate-alphabet
                               length state)))
                    (setq state (cdr step))
                    (car step)))
                (next-random ()
                  (let ((step (tuned-pure-model--next state)))
                    (setq state (cdr step))
                    (car step))))
      ;; The widths the jobs view really asks for: 38 and 82.  Use text
      ;; longer than the target so the cut, not just the guard, is exercised.
      (dolist (width '(38 82))
        (dotimes (index 16)
          (record width (random-text (+ width (* 3 index))))))
      ;; A batch of large widths, with text that reaches past some of them.
      (dotimes (_ 60)
        (let* ((width (mod (next-random) 4096))
               (length (mod (next-random) (min 300 (1+ width)))))
          (record width (random-text length))))
      ;; The boundary sweep, including width 0 with non-empty text.
      (dotimes (index 240)
        (record (mod index 14)
                (random-text (mod (+ (* index 5) 3) 14)))))
    (setq cases (nreverse cases))
    (setq expected (nreverse expected))
    (tuned-pure-model--compare "truncate" cases expected)))

;;; Wrap index

(ert-deftest tuned-pure-model-wrap-agrees ()
  "The Lean wrap model and `tuned-completion--wrap-index' agree."
  (tuned-pure-model--assert-source 'tuned-completion)
  (let ((cases nil)
        (expected nil))
    (cl-loop for count from 1 to 8 do
             (cl-loop for index from 0 below count do
                      (cl-loop for delta from -5 to 5 do
                               (push (format "%d\t%d\t%d" index delta count) cases)
                               (push (number-to-string
                                      (tuned-completion--wrap-index
                                       index delta count))
                                     expected))))
    (setq cases (nreverse cases))
    (setq expected (nreverse expected))
    (tuned-pure-model--compare "wrap" cases expected)))

;;; Completion window

(ert-deftest tuned-pure-model-window-agrees ()
  "The Lean window model and `tuned-completion--window' agree."
  (tuned-pure-model--assert-source 'tuned-completion)
  (let ((cases nil)
        (expected nil))
    (cl-loop for count from 1 to 10 do
             (cl-loop for height from 0 to 12 do
                      (cl-loop for index from 0 below count do
                               (push (format "%d\t%d\t%d" index height count) cases)
                               (let ((geometry
                                      (tuned-completion--window
                                       index height count)))
                                 (push (format "%d\t%d"
                                               (car geometry) (cdr geometry))
                                       expected)))))
    (setq cases (nreverse cases))
    (setq expected (nreverse expected))
    (tuned-pure-model--compare "window" cases expected)))

;;; Overlay menu

(defun tuned-pure-model--random-texts (count alphabet max state)
  "Return (TEXTS . NEXT-STATE): COUNT strings from ALPHABET under MAX long."
  (let (texts)
    (dotimes (_ count)
      (let* ((length (tuned-pure-model--next state))
             (step (tuned-pure-model--string
                    alphabet (mod (/ (car length) 65536) max) (cdr length))))
        (push (car step) texts)
        (setq state (cdr step))))
    (cons (nreverse texts) state)))

(ert-deftest tuned-pure-model-compose-agrees ()
  "The Lean menu line and `tuned-completion--compose' agree."
  (tuned-pure-model--assert-source 'tuned-completion)
  (let ((state tuned-pure-model--seed) cases expected)
    (dotimes (_ 200)
      (let* ((step (tuned-pure-model--random-texts
                    2 '("a" "b" " " "中" "文") 12 state))
             (text (car (car step)))
             (row (cadr (car step))))
        (setq state (cdr step))
        (dotimes (column 9)
          (push (format "%d\t%s\t%s" column row text) cases)
          (push (concat "[" (tuned-completion--compose text column row) "]")
                expected))))
    (tuned-pure-model--compare "compose" (nreverse cases)
                               (nreverse expected))))

(ert-deftest tuned-pure-model-side-agrees ()
  "The Lean placement and `tuned-completion--side' agree."
  (tuned-pure-model--assert-source 'tuned-completion)
  (let (cases expected)
    (cl-loop for wanted from 1 to 8 do
             (cl-loop for row from 0 to 10 do
                      (cl-loop for below from -1 to 10 do
                               (push (format "%d\t%d\t%d" wanted row below) cases)
                               (let ((side (tuned-completion--side
                                            wanted row below)))
                                 (push (format "%d\t%d" (if (car side) 1 0)
                                               (cdr side))
                                       expected)))))
    (tuned-pure-model--compare "side" (nreverse cases) (nreverse expected))))

(ert-deftest tuned-pure-model-expand-agrees ()
  "The Lean tab expansion and `tuned-completion--visible-text' agree.
Some characters are invisible, and the text may start inside a line."
  (tuned-pure-model--assert-source 'tuned-completion)
  (let ((state tuned-pure-model--seed) cases expected)
    (dotimes (index 300)
      (let* ((step (tuned-pure-model--random-texts
                    1 '("a" "b" " " "中" ">") 10 state))
             (text (car (car step)))
             (column (mod index 11))
             (tab (nth (mod index 3) '(2 4 8))))
        (setq state (cdr step))
        (let ((bits (tuned-pure-model--string
                     '("0" "0" "0" "1") (length text) state)))
          (setq state (cdr bits))
          (push (format "%d\t%d\t%s\t%s" column tab (car bits) text) cases)
          (with-temp-buffer
            (setq tab-width tab)
            (insert (make-string column ?x) (string-replace ">" "\t" text))
            (dotimes (i (length text))
              (when (eq (aref (car bits) i) ?1)
                (put-text-property (+ 1 column i) (+ 2 column i) 'invisible t)))
            (push (concat "[" (tuned-completion--visible-text
                               (1+ column) (point-max))
                          "]")
                  expected)))))
    (tuned-pure-model--compare "expand" (nreverse cases) (nreverse expected))))

(defun tuned-pure-model--drawn (overlays)
  "The current buffer as OVERLAYS make it look, lines joined with a bar."
  (let ((position (point-min))
        parts)
    (dolist (overlay (sort (copy-sequence overlays)
                           (lambda (a b) (< (overlay-start a) (overlay-start b)))))
      (push (buffer-substring position (overlay-start overlay)) parts)
      (push (or (overlay-get overlay 'display)
                (overlay-get overlay 'before-string)
                (overlay-get overlay 'after-string))
            parts)
      (setq position (if (overlay-get overlay 'display)
                         (overlay-end overlay)
                       (overlay-start overlay))))
    (push (buffer-substring position (point-max)) parts)
    (string-replace "\n" "|" (substring-no-properties
                              (apply #'concat (nreverse parts))))))

(ert-deftest tuned-pure-model-cover-agrees ()
  "The Lean screen and the overlays of `tuned-completion--draw-overlay' agree.
The menu starts on the line after the first, at the first line's width."
  (tuned-pure-model--assert-source 'tuned-completion)
  (let ((state tuned-pure-model--seed) cases expected)
    (save-window-excursion
      (dotimes (index 120)
        (let* ((column (mod index 7))
               (below (tuned-pure-model--random-texts
                       (1+ (mod index 5)) '("a" " " "中") 9 state))
               (rows (tuned-pure-model--random-texts
                      (1+ (mod (/ index 5) 4)) '("m" "n" "文") 5 (cdr below)))
               (rows-text (mapcar (lambda (row) (concat row "|"))
                                  (car rows))))
          (setq state (cdr rows))
          ;; A bar ends every row here and is not part of it.
          (setq rows-text (mapcar (lambda (row) (string-remove-suffix "|" row))
                                  rows-text))
          (setq rows-text (mapcar (lambda (row) (concat "[" row "]")) rows-text))
          (with-temp-buffer
            (switch-to-buffer (current-buffer))
            (insert (make-string column ?x) "\n" (string-join (car below) "\n"))
            (goto-char (point-min))
            (end-of-line)
            (push (format "%d\t%s\t%s" column (string-join rows-text "|")
                          (string-join (car below) "|"))
                  cases)
            (let ((drawn (tuned-pure-model--drawn
                          (tuned-completion--draw-overlay
                           rows-text nil (point)))))
              (push (substring drawn (1+ column)) expected))))))
    (tuned-pure-model--compare "cover" (nreverse cases) (nreverse expected))))

;;; Binary

(defconst tuned-pure-model--binary-alphabet
  '("a" "b" "\0" "\x01" "\x07" "\x08" "\t" "\n" "\x0b" "\x0c" "\r"
    "\x0e" "\x1f" "中")
  "Characters around the control-character boundary, including NUL.")

(defun tuned-pure-model--control-count (text)
  "Count the characters of TEXT that the binary regexp counts."
  (let ((count 0))
    (mapc (lambda (char)
            (when (or (<= 1 char 7) (= char 11) (<= 14 char 31))
              (cl-incf count)))
          text)
    count))

(ert-deftest tuned-pure-model-binary-agrees ()
  "The Lean binary model and `tuned-dired-preview--binary-text-p' agree."
  (tuned-pure-model--assert-source 'tuned-dired)
  (let ((state tuned-pure-model--seed)
        (cases nil)
        (expected nil))
    (dotimes (index 300)
      (let ((step (tuned-pure-model--string
                   tuned-pure-model--binary-alphabet
                   (mod (* index 11) 41)
                   state)))
        (setq state (cdr step))
        (let* ((text (car step))
               (nul (if (string-search "\0" text) 1 0)))
          (push (format "%d\t%d\t%d"
                        nul (length text) (tuned-pure-model--control-count text))
                cases)
          (push (if (tuned-dired-preview--binary-text-p text) "1" "0")
                expected))))
    (setq cases (nreverse cases))
    (setq expected (nreverse expected))
    (tuned-pure-model--compare "binary" cases expected)))

(ert-deftest tuned-pure-model-dired-reveal-agrees ()
  "The Lean reveal plan and `tuned-dired--reveal-plan' agree."
  (tuned-pure-model--assert-source 'tuned-dired)
  (let (cases expected)
    (dolist (listed '(nil t))
      (dolist (found '(nil t))
        (dolist (center '(nil t))
          (push (format "%d;%d;%d" (if listed 1 0) (if found 1 0)
                        (if center 1 0))
                cases)
          (push (if-let* ((plan (tuned-dired--reveal-plan listed found center)))
                    (symbol-name plan)
                  "-")
                expected))))
    (tuned-pure-model--compare "reveal" cases expected)))

;;; Git blame: padding and the porcelain parser

(ert-deftest tuned-pure-model-gblame-pad-agrees ()
  "The Lean padding model and `tuned-gblame--pad' agree."
  (tuned-pure-model--assert-source 'tuned-git-commands)
  (let ((state tuned-pure-model--seed)
        (cases nil)
        (expected nil))
    (dotimes (index 240)
      (let* ((made (tuned-pure-model--string
                    '("a" "b" " " "-" "x" "0" "中" "文")
                    (mod (* index 7) 31) state))
             (text (car made))
             (width (mod (* index 13) 48)))
        (setq state (cdr made))
        (let ((out (tuned-gblame--pad text width)))
          (push (format "%d\t%s" width text) cases)
          (push (format "%s\t%d" out (string-width out)) expected))))
    (tuned-pure-model--compare "pad" (nreverse cases) (nreverse expected))))

(defun tuned-pure-model--tagbar-edit (state)
  "Make one random edit in the current Org buffer; return the next STATE."
  (let* ((kind (tuned-pure-model--pick
                '(body todo rename add delete deeper nothing) state))
         (state (cdr kind))
         (at (tuned-pure-model--next state))
         (state (cdr at))
         (title (tuned-pure-model--pick '("alpha" "beta" "gamma") state))
         (state (cdr title))
         (headings nil))
    (goto-char (point-min))
    (while (re-search-forward "^\\* " nil t)
      (push (match-beginning 0) headings))
    (goto-char (if headings
                   (nth (mod (car at) (length headings)) headings)
                 (point-max)))
    (pcase (car kind)
      ('add (insert "* " (car title) "\n"))
      ((guard (null headings)) nil)
      ('body (forward-line 1) (insert "text\n"))
      ;; A keyword is not part of the title: the tags only move.
      ('todo (forward-char 2)
             (unless (looking-at-p "TODO ") (insert "TODO ")))
      ('rename (end-of-line) (insert " " (car title)))
      ('delete (delete-region (point) (progn (forward-line 1) (point))))
      ;; The same title at another level has to be drawn again.
      ('deeper (insert "*")))
    state))

(ert-deftest tuned-pure-model-tagbar-refresh-agrees ()
  "Over random edits, the tagbar redraws and moves its tags as the model does,
and reads the same as one drawn from nothing."
  (tuned-pure-model--assert-source 'tuned-tagbar)
  (require 'org)
  (let ((state tuned-pure-model--seed)
        (cases nil)
        (expected nil))
    (dotimes (_ 30)
      (let ((source (generate-new-buffer "tuned-pure-tagbar.org"))
            (tagbar (get-buffer-create tuned-tagbar--buffer-name))
            (inputs nil)
            (seen nil))
        (unwind-protect
            (save-window-excursion
              (delete-other-windows)
              (with-current-buffer source
                (insert "* alpha\n* beta\n")
                (let ((org-inhibit-startup t)) (org-mode)))
              (set-window-buffer (selected-window) source)
              (let ((side (split-window (selected-window) nil 'right)))
                (set-window-buffer side tagbar)
                (with-current-buffer tagbar (tuned-tagbar-mode))
                (let ((tuned-tagbar--source-window (selected-window))
                      (tuned-tagbar--window side))
                  (dotimes (_ 8)
                    (with-current-buffer source
                      (setq state (tuned-pure-model--tagbar-edit state))
                      (let (tags)
                        (goto-char (point-min))
                        (while (re-search-forward
                                "^\\(\\*+\\) \\(?:TODO \\)?\\(.*\\)$" nil t)
                          (push (format "%d/%s:%d"
                                        (length (match-string 1))
                                        (match-string 2)
                                        (match-beginning 0))
                                tags))
                        (push (if tags
                                  (mapconcat #'identity (nreverse tags) ",")
                                "-")
                              inputs)))
                    (let ((tick (with-current-buffer tagbar
                                  (buffer-chars-modified-tick))))
                      (tuned-tagbar--render)
                      (with-current-buffer tagbar
                        (push (format "%d|%s"
                                      (if (= tick (buffer-chars-modified-tick))
                                          0 1)
                                      (mapconcat
                                       (lambda (entry)
                                         (number-to-string
                                          (tuned-tagbar--item-position
                                           (plist-get entry :item))))
                                       tuned-tagbar--entries ","))
                              seen))))
                  ;; The kept text is the text a fresh draw gives.
                  (let ((kept (with-current-buffer tagbar (buffer-string))))
                    (tuned-tagbar-refresh t)
                    (should (equal-including-properties
                             (substring-no-properties kept)
                             (with-current-buffer tagbar
                               (buffer-substring-no-properties
                                (point-min) (point-max)))))))))
          (kill-buffer tagbar)
          (kill-buffer source))
        (push (mapconcat #'identity (nreverse inputs) ";") cases)
        (push (mapconcat #'identity (nreverse seen) ";") expected)))
    (tuned-pure-model--compare "tagbarrefresh"
                               (nreverse cases) (nreverse expected))))

(ert-deftest tuned-pure-model-tagbar-index-agrees ()
  "The index is read again after the refreshes the model says."
  (tuned-pure-model--assert-source 'tuned-tagbar)
  (let ((state tuned-pure-model--seed)
        (cases nil)
        (expected nil))
    (dotimes (_ 60)
      (with-temp-buffer
        (emacs-lisp-mode)
        (let ((imenu-auto-rescan-maxout 20)
              (inputs nil)
              (seen nil)
              (texts nil))
          (dotimes (_ 10)
            (setq state (tuned-pure-model--next state))
            (let* ((draw (/ (car state) 65536))
                   (asked (= 0 (mod (/ draw 7) 5))))
              (setq state (cdr state))
              (pcase (mod draw 4)
                (0 (goto-char (point-max))
                   (insert (format "(defun f%d () 1)\n" (mod draw 1000))))
                (1 (erase-buffer))
                (2 (set-buffer-modified-p nil)))
              (when (and asked tuned-tagbar--index)
                (setcar tuned-tagbar--index nil))
              ;; The model knows a text by the order it was first seen in.
              (let ((tick (buffer-chars-modified-tick)))
                (unless (assq tick texts)
                  (push (cons tick (length texts)) texts))
                (push (format "%d,%d,%d,%d" (cdr (assq tick texts))
                              (if (> (buffer-size) imenu-auto-rescan-maxout)
                                  1 0)
                              (if (buffer-modified-p) 1 0)
                              (if asked 1 0))
                      inputs))
              (tuned-tagbar--imenu-items)
              (push (number-to-string
                     (cdr (assq (car tuned-tagbar--index) texts)))
                    seen)))
          (push (mapconcat #'identity (nreverse inputs) ";") cases)
          (push (mapconcat #'identity (nreverse seen) ";") expected))))
    (tuned-pure-model--compare "tagbarindex"
                               (nreverse cases) (nreverse expected))))

(ert-deftest tuned-pure-model-gblame-leader-agrees ()
  "The same window leads in the model and in the Lisp."
  (tuned-pure-model--assert-source 'tuned-git-commands)
  (let ((state tuned-pure-model--seed)
        (cases nil)
        (expected nil))
    (dotimes (_ 300)
      (let* ((draw (lambda (n)
                     (setq state (cdr (tuned-pure-model--next state)))
                     ;; The low bits repeat after a few draws.
                     (mod (/ state 65536) n)))
             (view (lambda ()
                     (list (funcall draw 2) (funcall draw 2) (funcall draw 2))))
             (seen (and (> (funcall draw 6) 0)
                        (cons (funcall view) (funcall view))))
             (source (funcall view))
             (blame (funcall view))
             (selected (if (= 0 (funcall draw 2)) 'blame 'source))
             (text (lambda (v)
                     (if v (mapconcat #'number-to-string v ",") "-"))))
        (push (mapconcat #'identity
                         (list (funcall text (car seen))
                               (funcall text (cdr seen))
                               (funcall text source)
                               (funcall text blame)
                               (symbol-name selected))
                         "|")
              cases)
        (push (symbol-name (or (tuned-gblame--leader seen source blame selected)
                               '-))
              expected)))
    (tuned-pure-model--compare "blameleader"
                               (nreverse cases) (nreverse expected))))

(ert-deftest tuned-pure-model-gblame-header-agrees ()
  "A window has a header line when the model says so."
  (tuned-pure-model--assert-source 'tuned-git-commands)
  (let ((cases nil)
        (expected nil))
    (dolist (parameter '((unset) (hidden . none) (given . " ")))
      (dolist (own '(nil t))
        (with-temp-buffer
          (when own (setq header-line-format "x"))
          (save-window-excursion
            (set-window-buffer (selected-window) (current-buffer))
            (set-window-parameter nil 'header-line-format (cdr parameter))
            (push (format "%s %d" (car parameter) (if own 1 0)) cases)
            (push (if (tuned-gblame--header-p (selected-window)) "1" "0")
                  expected)
            (set-window-parameter nil 'header-line-format nil)))))
    (tuned-pure-model--compare "blameheader"
                               (nreverse cases) (nreverse expected))))

(ert-deftest tuned-pure-model-panel-settle-agrees ()
  "Over random source windows, the fix leaves what the model says."
  (require 'tuned-panel)
  (tuned-pure-model--assert-source 'tuned-panel)
  (let ((state tuned-pure-model--seed)
        (tool (generate-new-buffer "tuned-pure-tool"))
        (next-tool (generate-new-buffer "tuned-pure-tool-2"))
        (file (generate-new-buffer "tuned-pure-file"))
        (cases nil)
        (expected nil))
    (unwind-protect
        (dotimes (_ 120)
          (let* ((draw (lambda (n)
                         (setq state (cdr (tuned-pure-model--next state)))
                         (mod (/ state 65536) n)))
                 (pick (if (= 0 (funcall draw 2)) 'tool 'other))
                 (specs nil))
            (dotimes (_ (1+ (funcall draw 4)))
              (push (list (= 0 (funcall draw 3))   ; marked
                          (= 0 (funcall draw 6))   ; fills the frame
                          (= 0 (funcall draw 2))   ; shows a tool
                          (= 0 (funcall draw 2)))  ; has a buffer to go back to
                    specs))
            (setq specs (nreverse specs))
            (save-window-excursion
              (delete-other-windows)
              (let ((windows (list (selected-window)))
                    (tuned-panel--maximized nil)
                    (tuned-panel-mode t)
                    (backs nil))
                (dotimes (_ (1- (length specs)))
                  (setq windows (append windows
                                        (list (split-window (car (last windows)) nil
                                                            'right)))))
                (cl-loop for window in windows
                         for (marked filled tooled back) in specs
                         do (set-window-buffer window (if tooled tool file))
                         (set-window-parameter window 'tuned-panel
                                               (and marked 'left))
                         (when (and filled (not tuned-panel--maximized))
                           (setq tuned-panel--maximized window))
                         (when back (push window backs)))
                (cl-letf (((symbol-function 'tuned-panel-buffer-p)
                           (lambda (b) (memq b (list tool next-tool))))
                          ((symbol-function 'tuned-panel--own-previous)
                           (lambda (window _)
                             (and (memq window backs) (list file 1 1))))
                          ((symbol-function 'switch-to-prev-buffer)
                           (lambda (window &rest _)
                             (set-window-buffer
                              window (if (eq pick 'tool) next-tool file))))
                          ((symbol-function 'tuned-panel-show) #'ignore)
                          ((symbol-function 'tuned-panel-window) #'ignore)
                          ((symbol-function 'tuned-panel--side-of) #'ignore))
                  ;; Only one window can fill the frame.
                  (push (format "%s|%s" pick
                                (mapconcat
                                 (lambda (window)
                                   (let ((spec (nth (seq-position windows window)
                                                    specs)))
                                     (format "%d%d%d%d"
                                             (if (nth 0 spec) 1 0)
                                             (if (eq window tuned-panel--maximized) 1 0)
                                             (if (nth 2 spec) 1 0)
                                             (if (nth 3 spec) 1 0))))
                                 windows " "))
                        cases)
                  (tuned-panel--disown)
                  (tuned-panel--fix-source-windows)
                  (push (mapconcat
                         (lambda (window)
                           (format "%d%d%d"
                                   (if (window-parameter window 'tuned-panel) 1 0)
                                   (if (eq window tuned-panel--maximized) 1 0)
                                   (if (memq (window-buffer window)
                                             (list tool next-tool))
                                       1 0)))
                         (seq-filter #'window-live-p windows) " ")
                        expected))
                (dolist (window (window-list nil 'nomini))
                  (set-window-parameter window 'tuned-panel nil))))))
      (mapc #'kill-buffer (list tool next-tool file)))
    (tuned-pure-model--compare "panelsettle"
                               (nreverse cases) (nreverse expected))))

(ert-deftest tuned-pure-model-gblame-complete-agrees ()
  "Missing authors and times are filled as the model fills them."
  (tuned-pure-model--assert-source 'tuned-git-commands)
  (let ((state tuned-pure-model--seed)
        (cases nil)
        (expected nil))
    (dotimes (_ 200)
      (let (records)
        (dotimes (index (1+ (mod (car (tuned-pure-model--next state)) 7)))
          (let* ((hash (tuned-pure-model--pick '("aa" "bb" "cc") state))
                 (kind (tuned-pure-model--pick
                        '(("?" nil) ("Ada" 5) ("Bo" 9)) (cdr hash))))
            (setq state (cdr kind))
            (push (list (1+ index) (car hash)
                        (nth 0 (car kind)) (nth 1 (car kind)))
                  records)))
        (push (string-join
               (mapcar (lambda (record)
                         (format "%d,%s,%s,%s" (nth 0 record) (nth 1 record)
                                 (nth 2 record) (or (nth 3 record) "-")))
                       records)
               ";")
              cases)
        (push (tuned-pure-model--blame-render
               (tuned-gblame--complete (mapcar #'copy-sequence records)))
              expected)))
    (tuned-pure-model--compare "blamecomplete"
                               (nreverse cases) (nreverse expected))))

(defconst tuned-pure-model--blame-lines
  '("abc123 1 1" "deadbeef 2 2 1" "XYZ 3 3" "0123456789abcdef 4 4"
    "a 10 12" "author Ada" "author " "author-time 1700000000"
    "author-time nope" "author-time " "\tcontent" "\t" "plain text"
    "ABC 1 1" "ab 1 2x" "ab 1 x2" "committer Bo" "summary 1 2 3"
    "previous abc123 f.el" "filename f.el" "author-mail <a@b>")
  "Lines around the shape `git blame --line-porcelain` writes.")

(defun tuned-pure-model--blame-render (records)
  "Render RECORDS the way the Lean checker prints them."
  (if (null records)
      "none"
    (mapconcat
     (lambda (record)
       (format "%s,%s,%s,%s"
               (nth 0 record) (nth 1 record)
               (or (nth 2 record) "?")
               (if (nth 3 record) (number-to-string (nth 3 record)) "-")))
     records ";")))

(ert-deftest tuned-pure-model-gblame-parse-agrees ()
  "Every mix of porcelain lines parses to the same records."
  (tuned-pure-model--assert-source 'tuned-git-commands)
  (let ((state tuned-pure-model--seed)
        (cases nil)
        (expected nil))
    ;; Several hand-picked mixes: a complete group, a missing author and
    ;; time, junk before a group, and a header with a fourth field.
    (dolist (lines '(("abc123 1 1" "author Ada" "author-time 1700000000"
                      "\tcontent")
                     ("deadbeef 2 2 1" "\tcontent")
                     ("XYZ 3 3" "\tignored" "abc123 4 4" "author B"
                      "\tbody" "author-time 9" "\tlate")))
      (push (string-join lines "\x1f") cases)
      (push (tuned-pure-model--blame-render
             (tuned-gblame--parse (string-join lines "\n")))
            expected))
    (dotimes (_ 360)
      (let (lines)
        (dotimes (_ (1+ (mod (car (tuned-pure-model--next state)) 7)))
          (let ((step (tuned-pure-model--pick
                       tuned-pure-model--blame-lines state)))
            (push (car step) lines)
            (setq state (cdr step))))
        (setq lines (nreverse lines))
        (push (string-join lines "\x1f") cases)
        (push (tuned-pure-model--blame-render
               (tuned-gblame--parse (string-join lines "\n")))
              expected)))
    (tuned-pure-model--compare "blame" (nreverse cases) (nreverse expected))))

;;; The load path filter

(ert-deftest tuned-pure-model-load-path-filter-agrees ()
  "The directories kept are the ones the model keeps."
  (tuned-pure-model--assert-source 'tuned-early)
  (let ((state tuned-pure-model--seed)
        (cases nil)
        (expected nil))
    (dotimes (_ 200)
      (let (path listed bits)
        (dotimes (index (1+ (mod (car (tuned-pure-model--next state)) 6)))
          (let* ((pick (tuned-pure-model--pick '("00" "01" "10" "11") state))
                 (dir (format "/d%d" index)))
            (setq state (cdr pick))
            (push (car pick) bits)
            (push dir path)
            (when (string-suffix-p "1" (car pick))
              (push dir listed))))
        (setq path (nreverse path)
              bits (nreverse bits))
        (push (string-join bits ",") cases)
        (cl-letf (((symbol-function 'load-path-filter-cache-directory-files)
                   (lambda (dirs &rest _)
                     (seq-filter (lambda (d) (member d listed)) dirs)))
                  ((symbol-function 'tuned-early--stable-directory-p)
                   (lambda (d)
                     (string-prefix-p "1" (nth (string-to-number (substring d 2))
                                               bits)))))
          (push (mapconcat (lambda (d) (substring d 2))
                           (tuned-early--filter-load-path path "x" nil) ",")
                expected))))
    (tuned-pure-model--compare "loadpath" (nreverse cases) (nreverse expected))))

;;; Git status: diffs inserted only when wanted

(defun tuned-pure-model--status-diff (path lines)
  "A one-hunk-or-two diff of PATH with LINES changed lines each."
  (concat (format "diff --git a/%s b/%s\nindex 1..2 100644\n--- a/%s\n+++ b/%s\n"
                  path path path path)
          (mapconcat (lambda (hunk)
                       (concat (format "@@ -%d +%d @@\n" hunk hunk)
                               (mapconcat (lambda (n)
                                            (format "+%s %d %d\n" path hunk n))
                                          (number-sequence 1 lines) "")))
                     (number-sequence 1 (1+ (mod lines 2))) "")))

(defconst tuned-pure-model--status-files
  '("a.c" "b.c" "c.c" "d.c")
  "The files of the status fixture, all unstaged.")

(defun tuned-pure-model--status-render ()
  "Draw the fixture status into the current buffer."
  (let ((diffs (make-hash-table :test #'equal))
        (porcelain "## main\0"))
    (cl-loop for path in tuned-pure-model--status-files
             for lines from 1
             do (setq porcelain (concat porcelain " M " path "\0"))
             (puthash (concat "unstaged:" path)
                      (tuned-pure-model--status-diff path lines) diffs))
    (let ((inhibit-message t))
      (tuned-git-status--render (current-buffer) "" porcelain 0 0 diffs))))

(defun tuned-pure-model--status-files-sections ()
  "The file sections of the current status buffer, top to bottom."
  (sort (seq-filter (lambda (section) (eq (plist-get section :kind) 'file))
                    tuned-git-status--sections)
        (lambda (a b)
          (< (plist-get a :heading-start) (plist-get b :heading-start)))))

(defun tuned-pure-model--status-visible ()
  "The text of the current buffer that no fold hides."
  (let ((pos (point-min))
        parts)
    (while (< pos (point-max))
      (let ((next (next-single-char-property-change pos 'invisible)))
        (unless (invisible-p pos)
          (push (buffer-substring-no-properties pos next) parts))
        (setq pos next)))
    (apply #'concat (nreverse parts))))

(defun tuned-pure-model--status-eager (expanded)
  "What inserting every diff shows, with the EXPANDED table."
  (let ((table (copy-hash-table expanded)))
    (with-temp-buffer
      (tuned-git-status-mode)
      (setq tuned-git-status--expanded table
            tuned-git-status--loaded
            (mapcar (lambda (path) (format "file:unstaged:%s" path))
                    tuned-pure-model--status-files))
      ;; Sections from a previous draw decide nothing here.
      (setq tuned-git-status--sections nil)
      (cl-letf (((symbol-function 'tuned-git-status--wanted-p)
                 (lambda (&rest _) t)))
        (tuned-pure-model--status-render))
      (tuned-pure-model--status-visible))))

(ert-deftest tuned-pure-model-status-lazy-agrees ()
  "Over random folds and refreshes, the same diffs are inserted as in the
model, and the buffer shows what inserting every diff would."
  (tuned-pure-model--assert-source 'tuned-git-status)
  (let ((state tuned-pure-model--seed)
        (cases nil)
        (expected nil))
    (dotimes (_ 60)
      (let (events rows)
        (with-temp-buffer
          (tuned-git-status-mode)
          (tuned-pure-model--status-render)
          (dotimes (_ 8)
            (let* ((pick (tuned-pure-model--pick '(tab tab tab all refresh) state))
                   (number (tuned-pure-model--next (cdr pick)))
                   (index (mod (car number)
                               (length tuned-pure-model--status-files)))
                   (section (nth index (tuned-pure-model--status-files-sections))))
              (setq state (cdr number))
              (pcase (car pick)
                ('tab
                 (goto-char (plist-get section :heading-start))
                 (tuned-git-status-toggle)
                 (push (format "t%d" index) events))
                ('all
                 (goto-char (point-min))
                 (tuned-git-status-toggle-files)
                 (push "a" events))
                ('refresh
                 ;; Point on a file line: nothing has to be brought back.
                 (goto-char (plist-get section :heading-start))
                 (tuned-git-status--save-point)
                 (tuned-pure-model--status-render)
                 (push "r" events)))
              (push (mapconcat
                     (lambda (section)
                       (format "%d%d"
                               (if (tuned-git-status--expanded-p section) 1 0)
                               (if (< (plist-get section :content-start)
                                      (plist-get section :content-end))
                                   1 0)))
                     (tuned-pure-model--status-files-sections) ",")
                    rows)
              (should (equal (tuned-pure-model--status-visible)
                             (tuned-pure-model--status-eager
                              tuned-git-status--expanded))))))
        (push (format "%d|%s" (length tuned-pure-model--status-files)
                      (mapconcat #'identity (nreverse events) ";"))
              cases)
        (push (mapconcat #'identity (nreverse rows) ";") expected)))
    (tuned-pure-model--compare "statuslazy"
                               (nreverse cases) (nreverse expected))))

;;; Org Babel output: the tail and the fixed-width block

(defun tuned-pure-model--text (text function)
  "Call FUNCTION on a buffer holding TEXT and return the result."
  (with-temp-buffer
    (insert text)
    (funcall function (current-buffer))))

(defun tuned-pure-model--org-tail (text count)
  "The checker's rendering of the last COUNT lines of TEXT."
  (let ((lines (tuned-pure-model--text
                text (lambda (buffer)
                       (tuned-org-babel--tail buffer count)))))
    (format "%d|%s" (length lines) (string-join lines "\x1f"))))

(ert-deftest tuned-pure-model-org-tail-agrees ()
  "The Lean tail model and `tuned-org-babel--tail' keep the same lines."
  (tuned-pure-model--assert-source 'tuned-org-babel-async)
  (let ((state tuned-pure-model--seed)
        (line-pool '("a" "b" " " "x y" "-" "" "中"))
        (cases nil)
        (expected nil))
    (dolist (text '("" "\n" "\n\n" "a\n" "a" "a\n\nb\n" "a\nb"))
      (dolist (count '(0 1 2 5))
        (push (format "%d\t%s" count (string-replace "\n" "\\n" text)) cases)
        (push (tuned-pure-model--org-tail text count) expected)))
    (dotimes (_ 180)
      (let (lines)
        (dotimes (_ (mod (car (tuned-pure-model--next state)) 7))
          (let ((step (tuned-pure-model--pick line-pool state)))
            (push (car step) lines)
            (setq state (cdr step))))
        (setq lines (nreverse lines))
        (let* ((count (mod (car (tuned-pure-model--next state)) 8))
               (text (concat (string-join lines "\n")
                             (if (zerop (mod state 2)) "\n" ""))))
          (setq state (cdr (tuned-pure-model--next state)))
          (push (format "%d\t%s" count (string-replace "\n" "\\n" text)) cases)
          (push (tuned-pure-model--org-tail text count) expected))))
    (tuned-pure-model--compare "orgtail" (nreverse cases) (nreverse expected))))

(defun tuned-pure-model--org-format (lines)
  "The checker's rendering of `tuned-org-babel--format-lines' on LINES."
  (format "%d|%s" (length lines)
          (string-replace "\n" "\\n" (tuned-org-babel--format-lines lines))))

(ert-deftest tuned-pure-model-org-format-agrees ()
  "The fixed-width model writes the same text as the Lisp."
  (tuned-pure-model--assert-source 'tuned-org-babel-async)
  (let ((state tuned-pure-model--seed)
        (pool '("a" "b" " " "x y" "-" "" "中"))
        (cases nil)
        (expected nil))
    (dolist (lines '(() ("" ) ("a") ("a" "") ("" "b")))
      (push (format "%d\t%s" (length lines) (string-join lines "\x1f")) cases)
      (push (tuned-pure-model--org-format lines) expected))
    (dotimes (_ 200)
      (let (lines)
        (dotimes (_ (mod (car (tuned-pure-model--next state)) 6))
          (let ((step (tuned-pure-model--pick pool state)))
            (push (car step) lines)
            (setq state (cdr step))))
        (setq lines (nreverse lines))
        (push (format "%d\t%s" (length lines) (string-join lines "\x1f")) cases)
        (push (tuned-pure-model--org-format lines) expected)))
    (tuned-pure-model--compare "orgformat" (nreverse cases) (nreverse expected))))

;;; The worker row shape

(defun tuned-pure-model--worker-token (value)
  "Encode VALUE as the Lean checker's field."
  (if (stringp value)
      (concat "s:" value)
    (format "i:%d" value)))

(ert-deftest tuned-pure-model-worker-row-agrees ()
  "The Lean row validator accepts exactly what the Lisp accepts."
  (tuned-pure-model--assert-source 'tuned-worker)
  (let ((state tuned-pure-model--seed)
        (pool '("/a" "/a/b" "a" "" "x y" 0 1 -2))
        (cases nil)
        (expected nil))
    ;; A valid row and the same row with a relative path; the random draws
    ;; below may not reach a five-field row with the right types.
    (dolist (row '(( "/a" "doc" "/a/b" 1 2)
                   ("a" "doc" "a/b" 1 2)
                   ("a" "doc" "/a/b" 1)
                   ("a" 1 "/a/b" 1 2)
                   ("a" "doc" "/a/b" 1 2 3)))
      (push (format "%d\t%s" (length row)
                    (mapconcat #'tuned-pure-model--worker-token row "\t"))
            cases)
      (push (if (tuned-worker--valid-row-p row) "1" "0") expected))
    (dotimes (_ 360)
      (let (row)
        (dotimes (_ (mod (car (tuned-pure-model--next state)) 7))
          (let ((step (tuned-pure-model--pick pool state)))
            (push (car step) row)
            (setq state (cdr step))))
        (setq row (nreverse row))
        (push (format "%d\t%s" (length row)
                      (mapconcat #'tuned-pure-model--worker-token row "\t"))
              cases)
        (push (if (tuned-worker--valid-row-p row) "1" "0") expected)))
    (tuned-pure-model--compare "workerrow" (nreverse cases) (nreverse expected))))

;;; The mode-line loader under any order of events

(defun tuned-pure-model--loader-state ()
  "This buffer's loader as the model prints it."
  (let ((slot tuned-spinner--slot))
    (format "%s,%d,%d,%d"
            (cond ((null slot) "idle")
                  ((not (plist-get slot :shown-at)) "waiting")
                  ((plist-get slot :hide-timer) "lingering")
                  (t "shown"))
            (if (tuned-spinner-running-p nil #'tuned-spinner--slot-draw) 1 0)
            (if tuned-spinner-mode-line 1 0)
            (if (tuned-spinner-running-p nil #'ignore) 1 0))))

(defun tuned-pure-model--loader-event (event)
  "Do EVENT in this buffer, firing a timer only when it is pending."
  (pcase event
    ("begin" (tuned-spinner-mode-line-start "work" :limit 3))
    ("stop" (tuned-spinner-mode-line-stop))
    ((or "show" "hide")
     (let* ((key (if (equal event "show") :show-timer :hide-timer))
            (timer (plist-get tuned-spinner--slot key)))
       (when (timerp timer)
         (cancel-timer timer)
         (funcall (if (equal event "show")
                      #'tuned-spinner--slot-show
                    #'tuned-spinner--slot-hide)
                  (current-buffer)))))
    ("limit"
     (dotimes (_ 5)
       (tuned-spinner-tick nil #'tuned-spinner--slot-draw)))
    ("directStart" (tuned-spinner-start #'ignore))
    ("directStop" (tuned-spinner-stop nil #'ignore))))

(ert-deftest tuned-pure-model-loader-agrees ()
  "The slot and its clock follow the model after every event."
  (tuned-pure-model--assert-source 'tuned-spinner)
  (let ((state tuned-pure-model--seed)
        ;; Long enough that no timer fires by itself.
        (tuned-spinner-show-delay 1000)
        (tuned-spinner-min-duration 1000)
        (cases nil)
        (expected nil))
    (dotimes (_ 300)
      (with-temp-buffer
        (let (events states)
          (unwind-protect
              (dotimes (_ (1+ (mod (car (tuned-pure-model--next state)) 12)))
                (setq state (cdr (tuned-pure-model--next state)))
                (let ((event (nth (mod (/ state 17) 9)
                                  '("begin" "begin" "stop" "show" "show" "hide"
                                    "limit" "directStart" "directStop"))))
                  (push event events)
                  (tuned-pure-model--loader-event event)
                  (push (tuned-pure-model--loader-state) states)))
            (tuned-spinner--slot-hide (current-buffer))
            (tuned-spinner-stop))
          (push (string-join (nreverse events) ",") cases)
          (push (string-join (nreverse states) ";") expected))))
    (tuned-pure-model--compare "loader" (nreverse cases) (nreverse expected))))

;;; Where the loader lands in the mode line

(ert-deftest tuned-pure-model-modeline-columns-agree ()
  "The columns up to the end of the marks and the loader are the real line's."
  (tuned-pure-model--assert-source 'tuned-modeline)
  (let (cases expected)
    (dolist (width '(1 12 13 23 24 30 40 49 50 60 80 99 100 120 143 144 200))
      (dolist (branch '(0 4 16 17 32 40))
        (dolist (name '(3 12 21 80))
          (pcase-dolist (`(,loader ,busy ,narrow)
                         '((0 nil nil) (12 nil nil) (0 "●" nil)
                           (0 nil t) (12 "●" t)))
            (with-temp-buffer
              (rename-buffer (make-string name ?n) t)
              (insert "a\nb\n")
              (when narrow (narrow-to-region 1 3))
              ;; The narrowing is not a change to save.
              (set-buffer-modified-p nil)
              (let ((tuned-modeline-icons nil)
                    (tuned-modeline-busy busy)
                    (tuned-modeline--branch
                     (and (> branch 0) (make-string branch ?b)))
                    (tuned-spinner-mode-line
                     (and (> loader 0) (make-string loader ?s))))
                (cl-letf (((symbol-function 'window-total-width)
                           (lambda (&rest _) width))
                          ((symbol-function 'mode-line-window-selected-p)
                           (lambda () t)))
                  (let* ((parts (tuned-modeline--render))
                         (block (string-width (nth 0 parts))))
                    (push (format "%d\t%d\t%d\t%d\t0\t%d\t%d\t%d\t0"
                                  width block branch (string-width (buffer-name))
                                  loader (if busy 2 0) (if narrow 7 0))
                          cases)
                    (push (number-to-string
                           (apply #'+ (mapcar #'tuned-modeline--columns
                                              (seq-take parts 5))))
                          expected)))))))))
    (tuned-pure-model--compare "columns" (nreverse cases) (nreverse expected))))

;;; The busy mark of an org buffer that is being indented

(defun tuned-pure-model--load-org-indent-spinner ()
  "Define the org-indent spinner from the configuration, without the rest."
  (with-temp-buffer
    (insert-file-contents
     (expand-file-name "../configs/xueliang-config.el" tuned-pure-model--lean-dir))
    (goto-char (point-min))
    (condition-case nil
        (while t
          (let ((form (read (current-buffer))))
            (when (and (eq (car-safe form) 'defun)
                       (string-prefix-p "xueliang-org-indent"
                                        (symbol-name (cadr form))))
              (eval form t))))
      (end-of-file nil))))

(defun tuned-pure-model--busy-event (event)
  "Do EVENT in this buffer, as the user or the agent of org-indent would."
  (pcase event
    ("enable" (org-indent-mode 1))
    ("disable" (org-indent-mode -1))
    ("major" (fundamental-mode))
    (_ (when (memq (current-buffer) org-indent-agentized-buffers)
         (cl-letf (((symbol-function 'org-indent-add-properties)
                    (lambda (&rest _)
                      (when (equal event "slice") (throw 'interrupt 1)))))
           (org-indent-initialize-buffer (current-buffer) '(0 0 1000)))))))

(ert-deftest tuned-pure-model-busy-mark-agrees ()
  "The spinner runs when the model says so, after every event."
  (require 'org)
  (require 'org-indent)
  (defvar org-indent-agentized-buffers)
  (defvar org-indent-mode-hook)
  (defvar org-indent-agent-timer)
  (tuned-pure-model--load-org-indent-spinner)
  (let ((state tuned-pure-model--seed)
        (org-indent-mode-hook nil)
        (org-indent-agentized-buffers nil)
        (org-indent-agent-timer nil)
        (cases nil)
        (expected nil))
    (unwind-protect
        (progn
          (xueliang-org-indent-spinner-install)
          (dotimes (_ 200)
            (with-temp-buffer
              (let ((org-inhibit-startup t)) (org-mode))
              (insert "* h\ntext\n")
              (let (events states)
                (dotimes (_ (1+ (mod (car (tuned-pure-model--next state)) 12)))
                  (setq state (cdr (tuned-pure-model--next state)))
                  (let ((event (nth (mod (/ state 17) 7)
                                    '("enable" "enable" "disable" "slice"
                                      "slice" "finish" "major"))))
                    (push event events)
                    (tuned-pure-model--busy-event event)
                    (push (format "%d,%d,%d"
                                  (if (bound-and-true-p org-indent-mode) 1 0)
                                  (if (memq (current-buffer)
                                            org-indent-agentized-buffers)
                                      1 0)
                                  (if (tuned-spinner-running-p
                                       nil #'xueliang-org-indent--draw)
                                      1 0))
                          states)))
                (tuned-spinner-stop)
                (org-indent-mode -1)
                (push (string-join (nreverse events) ",") cases)
                (push (string-join (nreverse states) ";") expected)))))
      (advice-remove 'org-indent-initialize-buffer #'xueliang-org-indent--around)
      (when (timerp org-indent-agent-timer)
        (cancel-timer org-indent-agent-timer)))
    (tuned-pure-model--compare "busy" (nreverse cases) (nreverse expected))))

;;; Models that had no differential test

(defun tuned-pure-model--words (alphabet count max-length)
  "Return COUNT strings of up to MAX-LENGTH picks from ALPHABET."
  (let ((state tuned-pure-model--seed)
        out)
    (dotimes (_ count)
      (let (parts)
        (setq state (cdr (tuned-pure-model--next state)))
        (dotimes (_ (mod (/ state 7) (1+ max-length)))
          (let ((step (tuned-pure-model--pick alphabet state)))
            (setq state (cdr (tuned-pure-model--next (cdr step))))
            (push (car step) parts)))
        (push (apply #'concat parts) out)))
    (nreverse out)))

(defun tuned-pure-model--escape (string)
  "STRING with its newlines and tabs written as the checker reads them."
  (string-replace "\t" "\\t" (string-replace "\n" "\\n" string)))

(ert-deftest tuned-pure-model-age-agrees ()
  "The age shown changes unit where the model says."
  (tuned-pure-model--assert-source 'tuned-jobs)
  ;; Halves round by the float's binary value, which the model, in whole
  ;; milliseconds, does not have: stay off them.
  (let* ((times (seq-remove
                 (lambda (ms) (or (= (mod ms 100) 50) (= (mod ms 60000) 30000)
                                  (= (mod ms 360000) 180000)))
                 (append (number-sequence 0 4000 7)
                         '(59949 59951 60000 89999 3569999 3570001 3600000
                                 7200000 90000000)
                         (number-sequence 59000 4000000 9973)))))
    (tuned-pure-model--compare
     "age" (mapcar #'number-to-string times)
     (mapcar (lambda (ms) (tuned-jobs--format-age (/ ms 1000.0))) times))))

(ert-deftest tuned-pure-model-diff-path-agrees ()
  "The path read from a `diff --git' line is the model's."
  (tuned-pure-model--assert-source 'tuned-git-show)
  (let ((rests (seq-remove
                #'string-empty-p
                (append
                (mapcar (lambda (x) (format "a/%s b/%s" x x))
                        (tuned-pure-model--words '("f" " " "/" "b/" "a") 80 6))
                (tuned-pure-model--words '("a/" " b/" "x" " " "y") 200 6)))))
    (tuned-pure-model--compare
     "diffpath" rests
     (mapcar (lambda (rest)
               (let ((path (tuned-git-show--diff-path
                            (list (concat "diff --git " rest)))))
                 (if path (concat "some:" path) "none")))
             rests))))

(ert-deftest tuned-pure-model-trim-tail-agrees ()
  "`tuned-lookup--trim-tail' cuts what the model cuts, on ASCII text."
  (tuned-pure-model--assert-source 'tuned-lookup)
  ;; An empty text is an empty input line, which the checker skips.
  (let ((texts (seq-remove #'string-empty-p
                           (tuned-pure-model--words
                            '("g" "+" "+" "." "," " " "_" "1" "-") 400 8))))
    (tuned-pure-model--compare
     "trimtail" texts
     (mapcar (lambda (text) (format "<%s>" (tuned-lookup--trim-tail text))) texts))))

(defun tuned-pure-model--imenu (state depth counter)
  "Return (INDEX TOKENS STATE COUNTER) of a random imenu index to DEPTH."
  (let (index tokens)
    (setq state (cdr (tuned-pure-model--next state)))
    (dotimes (_ (mod (/ state 11) 4))
      (setq state (cdr (tuned-pure-model--next state)))
      (if (and (> depth 0) (zerop (mod (/ state 5) 3)))
          (pcase-let ((`(,inner ,words ,s ,c)
                       (tuned-pure-model--imenu state (1- depth) counter)))
            (setq state s counter c)
            (when inner
              (push (cons "section" inner) index)
              (setq tokens (append tokens (list "(") words (list ")")))))
        (setq counter (1+ counter))
        (push (cons (number-to-string counter) counter) index)
        (setq tokens (append tokens (list (number-to-string counter))))))
    (list (nreverse index) tokens state counter)))

(ert-deftest tuned-pure-model-tagbar-agrees ()
  "Flattening an imenu index keeps the model's order."
  (tuned-pure-model--assert-source 'tuned-tagbar)
  (let ((state tuned-pure-model--seed)
        (cases nil)
        (expected nil))
    (dotimes (_ 200)
      (pcase-let ((`(,index ,tokens ,s ,_) (tuned-pure-model--imenu state 3 0)))
        (setq state s)
        (push (string-join tokens " ") cases)
        (push (mapconcat (lambda (item) (substring-no-properties (car item)))
                         (tuned-tagbar--flatten-imenu index) ",")
              expected)))
    ;; An empty index renders as an empty line, which the runner drops.
    (let ((pairs (seq-remove (lambda (pair) (string-empty-p (cdr pair)))
                             (cl-mapcar #'cons (nreverse cases) (nreverse expected)))))
      (tuned-pure-model--compare "tagbar" (mapcar #'car pairs) (mapcar #'cdr pairs)))))

(ert-deftest tuned-pure-model-clip-agrees ()
  "The preview keeps the lines the model keeps."
  (tuned-pure-model--assert-source 'tuned-dired)
  (let ((cases nil) (expected nil))
    (dolist (text (tuned-pure-model--words '("a" "\n" "\n" "b c") 120 8))
      (dolist (limit '(0 1 2 4))
        (let* ((tuned-dired-preview-lines limit)
               (out (tuned-dired-preview--clip text)))
          (unless (string-empty-p out)
            (push (format "%d\t%s" limit (tuned-pure-model--escape text)) cases)
            (push (tuned-pure-model--escape out) expected)))))
    (tuned-pure-model--compare "clip" (nreverse cases) (nreverse expected))))

(ert-deftest tuned-pure-model-git-label-agrees ()
  "Each porcelain status character has the model's label."
  (tuned-pure-model--assert-source 'tuned-git-core)
  (let ((chars (number-sequence 32 126)))
    (tuned-pure-model--compare "label" (mapcar #'number-to-string chars)
                               (mapcar #'tuned-git-core--label chars))))

(ert-deftest tuned-pure-model-git-status-agrees ()
  "Porcelain records sort into the model's three lists."
  (tuned-pure-model--assert-source 'tuned-git-core)
  (let ((codes '(" M" "M " "MM" "A " "??" "R " " C" "!!" "D " "UU"))
        (paths '("a" "b c" "d/e" "x"))
        (state tuned-pure-model--seed)
        (cases nil)
        (expected nil))
    (dotimes (_ 250)
      (let (records)
        (setq state (cdr (tuned-pure-model--next state)))
        (dotimes (_ (1+ (mod (/ state 3) 6)))
          (setq state (cdr (tuned-pure-model--next state)))
          (let ((code (nth (mod (/ state 5) (length codes)) codes))
                (path (nth (mod (/ state 97) (length paths)) paths)))
            (push (if (zerop (mod (/ state 13) 6)) path (concat code " " path))
                  records)))
        (setq records (nreverse records))
        (push (string-join records "\x1f") cases)
        (push (mapconcat
               (lambda (entries)
                 (mapconcat (lambda (e) (concat (car e) "=" (cdr e))) entries "\x1f"))
               (tuned-git-core-entries (string-join (cons "## main" records) "\0"))
               "|")
              expected)))
    (tuned-pure-model--compare "status" (nreverse cases) (nreverse expected))))

(ert-deftest tuned-pure-model-git-subject-agrees ()
  "The subject of a log line is the model's."
  (tuned-pure-model--assert-source 'tuned-git-core)
  (let ((lines (append
                (mapcar (lambda (s) (concat "abc1\t\t" s))
                        (tuned-pure-model--words '("(WIP)" " " "fix" "\t" "0a") 60 5))
                (seq-remove #'string-empty-p
                            (tuned-pure-model--words
                             '("a1" "\t" " " "(HEAD)" "g" "F") 300 7)))))
    (tuned-pure-model--compare
     "subject" (mapcar #'tuned-pure-model--escape lines)
     (mapcar (lambda (line)
               (format "<%s>" (string-replace "\t" "\\t"
                                              (tuned-git-core-subject line))))
             lines))))

(ert-deftest tuned-pure-model-split-diff-agrees ()
  "A diff splits into the model's header and hunks."
  (tuned-pure-model--assert-source 'tuned-git-show)
  (let ((texts (mapcar (lambda (text) (concat text "end"))
                       (tuned-pure-model--words
                        '("@@ -1 +1 @@\n" "+a\n" "-b\n" "index 1\n" "@ x\n") 250 7))))
    (tuned-pure-model--compare
     "splitdiff" (mapcar #'tuned-pure-model--escape texts)
     (mapcar (lambda (text)
               (pcase-let ((`(,header ,hunks) (tuned-git-show--split-diff text)))
                 (concat (string-replace "\n" "\x1f" header) "|"
                         (mapconcat (lambda (hunk) (string-join hunk "\x1f"))
                                    hunks "\x1e"))))
             texts))))

(ert-deftest tuned-pure-model-spell-locate-agrees ()
  "A misspelled word is found where the model finds it."
  (tuned-pure-model--assert-source 'tuned-spell)
  (let ((texts (tuned-pure-model--words '("foo" "a" " " "-" "_" "sna" ".") 250 7))
        (cases nil)
        (expected nil))
    (with-temp-buffer
      (dolist (text texts)
        (dolist (word '("foo" "a" "sna"))
          (erase-buffer)
          (insert text)
          (push (format "%s\t%s" text word) cases)
          (let ((found (tuned-spell--locate-words
                        (list word) (current-buffer) (point-min) (point-max))))
            (push (if found (number-to-string (plist-get (car found) :pos)) "none")
                  expected)))))
    (tuned-pure-model--compare "spell" (nreverse cases) (nreverse expected))))

;;; A panel that fills the frame

(defun tuned-pure-model--panel-state (files)
  "The layout as the model prints it; FILES are the numbered file buffers."
  (let* ((windows (window-list nil 'nomini))
         (edit (seq-find (lambda (w) (not (window-parameter w 'window-side)))
                         windows))
         (sides (seq-count (lambda (w) (window-parameter w 'window-side)) windows))
         (number (seq-position files (window-buffer edit))))
    (format "%s,%s"
            (cond ((and tuned-panel--maximized
                        (not (window-live-p tuned-panel--maximized)))
                   "lost")
                  ((tuned-panel--maximized-p) "filled")
                  ((= sides 2) "open")
                  ((= sides 0) "hidden")
                  (t (format "%d-sides" sides)))
            (if number number "tool"))))

(ert-deftest tuned-pure-model-panel-fill-agrees ()
  "Maximize, visit, delete and toggle leave the layout the model leaves."
  (tuned-pure-model--assert-source 'tuned-panel)
  (let ((state tuned-pure-model--seed)
        (cases nil)
        (expected nil))
    (dotimes (_ 120)
      (let ((files (mapcar (lambda (n)
                             (generate-new-buffer (format "panel-fill-%d" n)))
                           '(0 1 2)))
            (dired (generate-new-buffer "*dired-fill*"))
            (git (generate-new-buffer "*git-status: fill*"))
            (tuned-panel--hidden nil) (tuned-panel--reopen nil)
            (tuned-panel--maximized nil) (tuned-panel--maximized-previous nil)
            (tuned-panel--maximized-others nil) (tuned-panel--pins nil)
            (tuned-panel--last nil) (tuned-panel--last-side nil)
            (tuned-panel--moved nil)
            events states)
        (with-current-buffer dired (setq major-mode 'dired-mode))
        (unwind-protect
            (save-window-excursion
              (delete-other-windows)
              ;; The last round may have ended with a panel filling this
              ;; window, which leaves its mark on it.
              (set-window-parameter (selected-window) 'tuned-panel nil)
              (set-window-buffer (selected-window) (car files))
              (tuned-panel-mode 1)
              (unwind-protect
                  (progn
                    (tuned-panel-show dired)
                    (tuned-panel-show git t)
                    (setq state (cdr (tuned-pure-model--next state)))
                    (dotimes (_ (+ 2 (mod (/ state 7) 7)))
                      (setq state (cdr (tuned-pure-model--next state)))
                      (let* ((kind (mod (/ state 11) 7))
                             (event (pcase kind
                                      ((or 0 1) "maximize")
                                      ((or 2 3) "toggle")
                                      (4 "close")
                                      (_ (number-to-string (mod (/ state 101) 3))))))
                        (push event events)
                        (pcase event
                          ("maximize"
                           (when (and (not (and tuned-panel--maximized
                                                (not (window-live-p
                                                      tuned-panel--maximized))))
                                      (tuned-panel-window 'right))
                             (select-window (tuned-panel-window 'right))
                             (tuned-panel-maximize)))
                          ("toggle" (tuned-panel-toggle))
                          ("close"
                           (when (tuned-panel--maximized-p)
                             (let ((full tuned-panel--maximized))
                               (select-window full)
                               (split-window full nil 'below)
                               (delete-window full))))
                          (_
                           (select-window
                            (seq-find (lambda (w)
                                        (not (window-parameter w 'window-side)))
                                      (window-list nil 'nomini)))
                           (switch-to-buffer (nth (string-to-number event) files))))
                        (push (tuned-pure-model--panel-state files) states))))
                (dolist (w (window-list nil 'nomini))
                  (when (and (window-live-p w) (window-parameter w 'window-side))
                    (ignore-errors (delete-window w))))
                (tuned-panel-mode -1)
                (when (timerp tuned-panel--fix-timer)
                  (cancel-timer tuned-panel--fix-timer)
                  (setq tuned-panel--fix-timer nil))))
          (mapc #'kill-buffer (append files (list dired git))))
        (push (string-join (nreverse events) ",") cases)
        (push (string-join (nreverse states) ";") expected)))
    (tuned-pure-model--compare "panelfill" (nreverse cases) (nreverse expected))))

;;; The status buffer's loader label under any order

(ert-deftest tuned-pure-model-git-label-flow-agrees ()
  "Writes, refreshes and renders leave the label the model leaves.
The status buffer, the label and the drain are the real code; Git and its
queue are counted here."
  (tuned-pure-model--assert-source 'tuned-git-status)
  (let* ((root (file-truename (file-name-as-directory
                               (make-temp-file "tuned-git-label-" t))))
         (tuned-spinner-show-delay 1000)
         (tuned-spinner-min-duration 0)
         (tuned-git-status-auto-refresh nil)
         (state tuned-pure-model--seed)
         (writes 0)
         (loading nil)
         (cases nil)
         (expected nil))
    (unwind-protect
        (cl-letf (((symbol-function 'tuned-git-core-enqueue)
                   (lambda (&rest _) (setq writes (1+ writes))))
                  ((symbol-function 'tuned-async-queue-busy-p)
                   (lambda (&rest _) (> writes 0)))
                  ((symbol-function 'tuned-async-queue-length)
                   (lambda (&rest _) (max 0 (1- writes))))
                  ((symbol-function 'tuned-git-status--load)
                   (lambda (&rest _) (setq loading t)))
                  ((symbol-function 'tuned-git-status--root)
                   (lambda (&rest _) root))
                  ((symbol-function 'executable-find)
                   (lambda (&rest _) "git"))
                  ((symbol-function 'display-buffer) #'ignore)
                  ((symbol-function 'get-buffer-window)
                   (lambda (&rest _) t)))
          (dotimes (_ 200)
            (let ((buffer (generate-new-buffer "*git-status: label*"))
                  events states)
              (setq writes 0 loading nil)
              (unwind-protect
                  (with-current-buffer buffer
                    (setq default-directory root)
                    (tuned-git-status-mode)
                    (setq state (cdr (tuned-pure-model--next state)))
                    (dotimes (_ (1+ (mod (/ state 7) 10)))
                      (setq state (cdr (tuned-pure-model--next state)))
                      (let ((event (nth (mod (/ state 11) 4)
                                        '("write" "done" "refresh" "render"))))
                        (push event events)
                        (pcase event
                          ("write" (tuned-git-status--enqueue
                                    (list :root root :action "git")))
                          ("done" (when (> writes 0)
                                    (setq writes (1- writes))
                                    (when (= writes 0)
                                      (tuned-git-status--queue-drained root))))
                          ("refresh" (tuned-git-status t))
                          ("render" (when loading
                                      (setq loading nil)
                                      (tuned-git-status--stop-spinner))))
                        (push (format "%d,%s" writes
                                      (let ((label (plist-get tuned-spinner--slot
                                                              :label)))
                                        (cond
                                         ((null tuned-spinner--slot) "off")
                                         ((member label '("Refreshing" "git status"))
                                          "refreshing")
                                         (t "queue"))))
                              states))))
                (kill-buffer buffer))
              (push (string-join (nreverse events) ",") cases)
              (push (string-join (nreverse states) ";") expected))))
      (delete-directory root t))
    (tuned-pure-model--compare "gitlabel" (nreverse cases) (nreverse expected))))

;;; Results of one `:slot', against real processes

(defun tuned-pure-model--wait (predicate)
  "Run processes until PREDICATE holds, failing after 20 seconds."
  (let ((deadline (+ (float-time) 20)))
    (while (not (funcall predicate))
      (when (> (float-time) deadline)
        (ert-fail "a child Emacs did not finish"))
      (accept-process-output nil 0.01))))

(defun tuned-pure-model--exit-unnoticed (proc)
  "Let PROC exit without running its sentinel, when the platform can tell.
Nothing here waits for output, so no end flow runs.  Where an exit is only
noticed while waiting, the deadline passes and PROC is left as it was: the
next event must behave the same either way."
  (process-send-string proc "\n")
  (let ((deadline (+ (float-time) 0.5)))
    (while (and (process-live-p proc) (< (float-time) deadline)))))

(defun tuned-pure-model--replay (events)
  "Do EVENTS with real tasks in one slot and return the states seen.
Each child Emacs waits for a line, so it ends exactly when told to.  An
event `late' lets the newest task exit just before the event after it."
  (let ((owner (generate-new-buffer " *tuned-results*"))
        (program (expand-file-name invocation-name invocation-directory))
        (tasks nil)                     ; (NUMBER . PROCESS), newest first
        (delivered nil)
        (states nil)
        (next 0))
    (unwind-protect
        (dolist (event events (nreverse states))
          (pcase event
            ("request"
             (when (buffer-live-p owner)
               (let ((number next))
                 (with-current-buffer owner
                   (push (cons number
                               (tuned-async-run
                                :name "tuned-results"
                                :slot 'results
                                :command (list program "-Q" "--batch" "--eval"
                                               "(read-string \"\")")
                                :on-done (lambda (&rest _)
                                           (push number delivered))))
                         tasks))
                 (setq next (1+ next)))))
            ("cancel"
             (when (buffer-live-p owner)
               (tuned-async-cancel 'results owner)))
            ("kill" (kill-buffer owner))
            ("late"
             (when-let* ((task (car tasks))
                         (proc (cdr task))
                         ((process-live-p proc)))
               (tuned-pure-model--exit-unnoticed proc)))
            (_
             (when-let* ((proc (alist-get (string-to-number event) tasks)))
               (if (process-get proc 'tuned-async-finished)
                   ;; A second or stale sentinel call.
                   (tuned-async--exit-sentinel proc "finished\n")
                 (when (process-live-p proc)
                   (ignore-errors (process-send-string proc "\n")))
                 (tuned-pure-model--wait
                  (lambda () (process-get proc 'tuned-async-finished)))))))
          (unless (equal event "late")
            (let* ((proc (and (buffer-live-p owner)
                              (tuned-async-slot-process 'results owner)))
                   (current (and proc (tuned-async-live-p proc)
                                 (car (rassq proc tasks)))))
              (push (format "%s/%s" (or current "-")
                            (mapconcat #'number-to-string delivered "."))
                    states))))
      (dolist (task tasks)
        (tuned-async-abort (cdr task)))
      (when (buffer-live-p owner) (kill-buffer owner)))))

(defun tuned-pure-model--result-events (state)
  "Return (EVENTS . STATE): requests, cancels, ends and a rare kill.
An end flow that the model would not see is never produced: only requests
already made are finished, and `late' comes only before a request, a cancel
or a kill, which supersede the task that exited."
  (let ((made 0) (alive t) events)
    (setq state (cdr (tuned-pure-model--next state)))
    (dotimes (_ (+ 3 (mod (/ state 7) 6)))
      (setq state (cdr (tuned-pure-model--next state)))
      (let ((kind (mod (/ state 11) 12)))
        (cond
         ((< kind 4)
          (when (and alive (> made 0) (zerop (mod (/ state 13) 2)))
            (push "late" events))
          (push "request" events)
          (when alive (setq made (1+ made))))
         ((= kind 4)
          (when (and alive (> made 0) (zerop (mod (/ state 13) 2)))
            (push "late" events))
          (push "cancel" events))
         ((and (= kind 5) alive) (push "kill" events) (setq alive nil))
         ((> made 0)
          (push (number-to-string
                 (- made 1 (if (< kind 9) 0 (mod (/ state 17) made))))
                events)))))
    (cons (nreverse events) state)))

(ert-deftest tuned-pure-model-results-agree ()
  "What `tuned-async' delivers from one slot is what the model delivers."
  (tuned-pure-model--assert-source 'tuned-async)
  (let ((state tuned-pure-model--seed)
        (tuned-async-debug-on-error t)
        ;; An old result, the race with an exit not yet noticed, a cancel
        ;; and a killed buffer, before the random sequences.
        (scripts '(("request" "request" "0" "1" "1")
                   ("request" "late" "request" "0" "1")
                   ("request" "late" "cancel" "0")
                   ("request" "0" "0" "request" "kill" "1")))
        cases expected)
    (dotimes (_ 40)
      (pcase-let ((`(,events . ,s) (tuned-pure-model--result-events state)))
        (setq state s)
        (when events (setq scripts (append scripts (list events))))))
    (dolist (events scripts)
      (let ((model-events (remove "late" events)))
        (when model-events
          (push (string-join model-events ",") cases)
          (push (string-join (tuned-pure-model--replay events) ";") expected))))
    (tuned-pure-model--compare "results" (nreverse cases) (nreverse expected))))

;;; Seeding the worker cache

;;; Which program evaluates a form

(defun tuned-pure-model--async-form (depth)
  "Return a random (FORM . WORDS), WORDS being FORM as the checker reads it."
  (pcase (random (if (> depth 0) 9 5))
    (0 (cons (seq-random-elt '(5 -1.5 "abc" "")) "d"))
    ((or 1 2) (let ((entry (seq-random-elt
                            '((car . "s101100") (funcall . "s101100")
                              (nil . "s110100") (t . "s110100") (:key . "s110100")
                              (zz-tuned-local . "s100000") (zz-tuned-tag . "s100000")))))
                (cons (car entry) (cdr entry))))
    ;; Rare, or no form would ever fit.
    (3 (if (zerop (random 6))
           (seq-random-elt
            (list (cons 'delete-file "s100100") (cons 'load-path "s100100")
                  (cons '%tuned-inner "s100010") (cons 'cl-tuned-none "s100010")
                  (cons 'defun "s100101") (cons (make-symbol "defun") "s000000")
                  (cons (make-symbol "car") "s000000")
                  (cons (make-symbol "zz-tuned-local") "s000000")
                  (cons "é" "x") (cons (propertize "a" 'face 'bold) "x")
                  (cons (make-hash-table) "x")))
         (cons 1 "d")))
    ((or 5 6) (let ((car (tuned-pure-model--async-form (1- depth)))
                    (cdr (tuned-pure-model--async-form (1- depth))))
                (cons (cons (car car) (car cdr))
                      (concat "c " (cdr car) " " (cdr cdr)))))
    ;; A definition, mostly of a new name.
    (7 (let ((name (seq-random-elt
                    (list (cons 'zz-tuned-f "s100000") (cons 'zz-tuned-f "s100000")
                          (cons 'zz-tuned-g "s100000") (cons 'zz-tuned-g "s100000")
                          (cons 'car "s101100") (cons 'delete-file "s100100")
                          (cons 'cl-tuned-none "s100010") (cons nil "s110100")
                          (cons 'defun "s100101") (cons 5 "d")
                          (cons (make-symbol "zz-tuned-f") "s000000"))))
             (rest (tuned-pure-model--async-form (1- depth))))
         (cons `(defun ,(car name) . ,(car rest))
               (concat "c s100101 c " (cdr name) " " (cdr rest)))))
    (8 (let ((parts (cl-loop repeat (random 4)
                             collect (tuned-pure-model--async-form (1- depth)))))
         (cons (vconcat (mapcar #'car parts))
               (mapconcat #'identity
                          (cons (format "v%d" (length parts)) (mapcar #'cdr parts))
                          " "))))
    (_ (cons "text" "d"))))

(ert-deftest tuned-pure-model-async-program-agrees ()
  "A child runs the program the model chooses for its form."
  (require 'tuned-async-evaluate)
  (tuned-pure-model--assert-source 'tuned-async-evaluate)
  (random "async-program")
  (intern "%tuned-inner")
  (let ((program (expand-file-name invocation-name invocation-directory))
        (cases nil) (expected nil))
    (dotimes (_ 3000)
      (let* ((form (tuned-pure-model--async-form 6))
             (option (seq-random-elt (list nil "/nonexistent/lemacs"
                                           program program program program)))
             (init (and (zerop (random 8)) "/profile"))
             (path (and (zerop (random 8)) '("/lib")))
             (budget (seq-random-elt '(1 3 8 1000 1000 1000))))
        (push (format "%d\t%d\t%d\t%s" (if (equal option program) 1 0)
                      (if (or init path) 0 1) budget (cdr form))
              cases)
        (push (if (let ((tuned-async-evaluate-fast-program option))
                    (cl-letf (((symbol-value 'tuned-async-evaluate--fast-budget) budget))
                      (tuned-async-evaluate--choose-program (car form) init path)))
                  "fast" "emacs")
              expected)))
    ;; Both answers have to be common, or the comparison says little.
    (should (> (cl-count "fast" expected :test #'equal) 300))
    (should (> (cl-count "emacs" expected :test #'equal) 300))
    (tuned-pure-model--compare "asyncprogram" (nreverse cases) (nreverse expected))))

(ert-deftest tuned-pure-model-worker-seed-agrees ()
  "`tuned-worker-seed' leaves the same cache as the model, on real files."
  (tuned-pure-model--assert-source 'tuned-worker)
  (let* ((files (list (make-temp-file "tuned-seed-a-")
                      (make-temp-file "tuned-seed-b-")))
         ;; The model knows the files as /0 and /1, on every platform.
         (stamps (mapcar (lambda (file)
                           (tuned-worker--stamp file (make-hash-table :test 'equal)))
                         files))
         (names '("car" "cdr" "cons" "tuned-pure-model-no-such-command"))
         (state tuned-pure-model--seed)
         (cases nil)
         (expected nil))
    (unwind-protect
        (dotimes (_ 200)
          (let ((cache (make-hash-table :test 'eq))
                (cached nil) (rows nil) (model-rows nil))
            (dolist (name '("car" "cdr"))
              (setq state (cdr (tuned-pure-model--next state)))
              (when (zerop (mod (/ state 7) 3))
                (puthash (intern name) (cons nil "old") cache)
                (push (concat name "=old") cached)))
            (dotimes (index (mod (car (tuned-pure-model--next state)) 6))
              (setq state (cdr (tuned-pure-model--next state)))
              (let* ((name (nth (mod (/ state 3) 4) names))
                     (file (mod (/ state 11) 2))
                     (stale (zerop (mod (/ state 13) 4)))
                     (mtime (+ (car (nth file stamps)) (if stale 1 0)))
                     (size (cadr (nth file stamps)))
                     (doc (format "d%d" index)))
                (push (list name doc (nth file files) mtime size) rows)
                (push (format "%s|%s|/%d|%d|%d" name doc file mtime size)
                      model-rows)))
            (push (format "car,cdr,cons\t%s\t%s\t%s\t%s"
                          (mapconcat (lambda (i)
                                       (format "/%d=%d:%d" i (car (nth i stamps))
                                               (cadr (nth i stamps))))
                                     '(0 1) ",")
                          (string-join cached ",")
                          (string-join (nreverse model-rows) ";")
                          (string-join names ","))
                  cases)
            (let ((added (tuned-worker-seed (list :docs (nreverse rows)) cache)))
              (push (format "%d|%s" added
                            (mapconcat
                             (lambda (name)
                               (format "%s=%s" name
                                       (or (cdr (gethash (intern-soft name) cache))
                                           "-")))
                             names ","))
                    expected))))
      (mapc #'delete-file files))
    (tuned-pure-model--compare "workerseed" (nreverse cases) (nreverse expected))))

;;; The help key list

(ert-deftest tuned-pure-model-help-collect-agrees ()
  "`tuned-help--collect' lists the same keys as the model."
  (tuned-pure-model--assert-source 'tuned-help)
  (let ((state tuned-pure-model--seed)
        (cases nil)
        (expected nil))
    (dotimes (_ 250)
      (let (maps model)
        (dotimes (_ (1+ (mod (car (tuned-pure-model--next state)) 3)))
          (setq state (cdr (tuned-pure-model--next state)))
          (let ((map (make-sparse-keymap))
                bindings)
            (dolist (event '(32 63 97 98 103 113 127))
              (setq state (cdr (tuned-pure-model--next state)))
              (let ((kind (mod (/ state 5) 7)))
                ;; A nil binding falls through, so the model has none.
                (when (= kind 5)
                  (define-key map (vector event) nil))
                (when (< kind 5)
                  (define-key map (vector event)
                              (nth kind (list #'forward-char #'backward-char
                                              #'self-insert-command
                                              (make-sparse-keymap)
                                              (lambda () (interactive)))))
                  (push (format "%d:%s" event
                                (nth kind '("forward-char" "backward-char"
                                            "-" "-" "-")))
                        bindings))))
            (push map maps)
            (push (string-join bindings ",") model)))
        (push (format "113,63\t%s" (string-join (nreverse model) ";")) cases)
        (let ((active (nreverse maps)))
          (cl-letf (((symbol-function 'current-active-maps)
                     (lambda (&rest _) active)))
            (let ((entries (tuned-help--collect)))
              (push (if entries
                        (mapconcat (lambda (entry)
                                     (format "%d:%s" (aref (car entry) 0) (cdr entry)))
                                   entries ",")
                      "none")
                    expected))))))
    (tuned-pure-model--compare "helpcollect" (nreverse cases) (nreverse expected))))

(ert-deftest tuned-pure-model-help-printable-agrees ()
  "The printable interval is the same in Lisp and in the model."
  (tuned-pure-model--assert-source 'tuned-help)
  (let (cases expected)
    (dolist (event (number-sequence -3 200))
      (push (number-to-string event) cases)
      (push (if (tuned-help--printable-p event) "1" "0") expected))
    (tuned-pure-model--compare "helpprintable" (nreverse cases) (nreverse expected))))

(defun tuned-pure-model--help-group (group)
  "Encode GROUP as the checker's `title:spec|spec'."
  (format "%s:%s" (car group)
          (mapconcat (lambda (spec)
                       (format "%s,%s,%s"
                               (nth 0 spec) (nth 1 spec) (nth 2 spec)))
                     (cdr group) "|")))

(defun tuned-pure-model--help-render (items)
  "Render the written ITEMS the way the checker prints them."
  (format "%d|%s" (length items)
          (mapconcat (lambda (item)
                       (format "%s,%s,%s,%s"
                               (nth 0 item) (nth 1 item) (nth 2 item) (nth 3 item)))
                     items ";")))

(ert-deftest tuned-pure-model-help-items-agree ()
  "Flattening the written groups keeps the items and their order."
  (tuned-pure-model--assert-source 'tuned-help)
  (let ((state tuned-pure-model--seed)
        (groups '("G" "H" "I"))
        (keys '("a" "b" "C-x" "RET"))
        (descriptions '("do a" "do b" "-" "x y"))
        (commands '("cmd-a" "cmd-b" "cmd-c" "-"))
        (cases nil)
        (expected nil))
    (dotimes (_ 200)
      (let (written)
        (dotimes (_ (mod (car (tuned-pure-model--next state)) 5))
          (let (specs)
            (dotimes (_ (mod (car (tuned-pure-model--next state)) 4))
              (let ((k (tuned-pure-model--pick keys state)))
                (push (car k) specs) (setq state (cdr k)))
              (let ((d (tuned-pure-model--pick descriptions state)))
                (push (car d) specs) (setq state (cdr d)))
              (let ((c (tuned-pure-model--pick commands state)))
                (push (car c) specs) (setq state (cdr c))))
            (setq specs (nreverse specs))
            ;; Group them three at a time, which is how they were pushed.
            (let ((triples nil))
              (while specs
                (push (list (nth 0 specs) (nth 1 specs) (nth 2 specs)) triples)
                (setq specs (nthcdr 3 specs)))
              (let ((g (tuned-pure-model--pick groups state)))
                (push (cons (car g) (nreverse triples)) written)
                (setq state (cdr g))))))
        (setq written (nreverse written))
        (push (format "%d\t%s" (length written)
                      (mapconcat #'tuned-pure-model--help-group written ";"))
              cases)
        (push (tuned-pure-model--help-render
               (tuned-help--written-items written))
              expected)))
    (tuned-pure-model--compare "helpitems" (nreverse cases) (nreverse expected))))

;;; Recent files

(ert-deftest tuned-pure-model-recent-agrees ()
  "The Lean loop and `tuned-home--recent-files' choose the same entries."
  (tuned-pure-model--assert-source 'tuned-home)
  (let ((state tuned-pure-model--seed)
        (recentf-exclude nil)
        (recentf-keep (list (lambda (file) (string-suffix-p "-1" file))))
        (tuned-home--recentf-unclean t)
        (cases nil)
        (expected nil))
    (dotimes (index 200)
      (let* ((step (tuned-pure-model--string
                    '("0" "1") (mod (* index 7) 23) state))
             (flags (car step))
             ;; At least one, and at least one kept entry, so that no
             ;; output line is empty.
             (flags (concat flags "1"))
             (tuned-home-recent-count (1+ (mod index 10)))
             (recentf-list
              (cl-loop for i from 0 below (length flags)
                       collect (format "/nowhere/f%d-%c" i (aref flags i)))))
        (setq state (cdr step))
        (push (format "%d\t%s" tuned-home-recent-count flags) cases)
        (push (mapconcat (lambda (file)
                           (number-to-string
                            (seq-position recentf-list file)))
                         (tuned-home--recent-files)
                         ",")
              expected)))
    (setq cases (nreverse cases))
    (setq expected (nreverse expected))
    (tuned-pure-model--compare "recent" cases expected)))

(defun tuned-pure-model--bits (count)
  "Every list of COUNT booleans."
  (if (zerop count)
      (list nil)
    (cl-loop for rest in (tuned-pure-model--bits (1- count))
             collect (cons nil rest)
             collect (cons t rest))))

(defun tuned-pure-model--row (values)
  "VALUES, booleans, as the checker's tab-separated 0 and 1."
  (mapconcat (lambda (value) (if value "1" "0")) values "\t"))

(ert-deftest tuned-pure-model-term-session-agrees ()
  "Every kind of start is judged as the Lean model judges it."
  (tuned-pure-model--assert-source 'tuned-core)
  (let (cases expected)
    (pcase-dolist (`(,display ,daemon ,batch ,zero ,author)
                   (tuned-pure-model--bits 5))
      (dolist (switch (if zero '("0") '(nil "" "1")))
        (push (tuned-pure-model--row (list display daemon batch zero author))
              cases)
        (cl-letf (((symbol-function 'tuned-author-config-enabled-p)
                   (lambda () author)))
          (push (if (tuned-term-session-p display daemon batch switch) "1" "0")
                expected))))
    (tuned-pure-model--compare "term" (nreverse cases) (nreverse expected))))

(ert-deftest tuned-pure-model-window-role-agrees ()
  "Every mode with every name has the role the model gives it."
  (tuned-pure-model--assert-source 'tuned-windows)
  (let ((modes `(,@(mapcan (lambda (tool) (copy-sequence (nth 1 tool)))
                           tuned-windows--tools)
                 special-mode emacs-lisp-mode lisp-interaction-mode text-mode
                 conf-mode fundamental-mode))
        (names '("*Tagbar*" "*Tagbar*<2>" "*git-status: /r*" "*git-show"
                 "*git-show: a*" "*tuned-dired-preview*" "*tuned-dired: /t*"
                 "*eshell*<2>" "*lookup: git*" "*lookup:git*" "*Help*"
                 "*Help*<2>" "*help*" "*Messages*" "x*Messages*"
                 "*Tuned Jobs*" "*Tuned Jobs" "*tuned-jobs: p*"
                 " *tuned-jobs: p*" "  *tuned-jobs: p*"
                 "*tuned-async-compile*" "*tuned-async-compile"
                 "*tuned-package-install*" "*quickfix \"a\"*" "quickfix"
                 "*Tuned Emacs*" "*tuned emacs*" "a.el"))
        cases expected)
    (dolist (mode modes)
      (dolist (name names)
        (dolist (file '(nil t))
          (with-temp-buffer
            ;; Only the mode's name and parents matter, not its set-up.
            (setq major-mode mode
                  buffer-file-name (and file "/nowhere/a"))
            (push (format "%s\t%s\t%s"
                          (mapconcat #'symbol-name
                                     (derived-mode-all-parents mode) ",")
                          (if file 1 0) name)
                  cases)
            (cl-letf (((symbol-function 'buffer-name) (lambda (&rest _) name)))
              (push (symbol-name (tuned-windows-buffer-role)) expected))
            (set-buffer-modified-p nil)
            (setq buffer-file-name nil)))))
    (tuned-pure-model--compare "role" (nreverse cases) (nreverse expected))))

(ert-deftest tuned-pure-model-center-loader-agrees ()
  "The loader of a blank window is where the model puts it."
  (tuned-pure-model--assert-source 'tuned-spinner)
  (random "center-loader")
  (let (cases expected)
    (dotimes (_ 300)
      (let* ((width (1+ (random 60)))
             (height (1+ (random 40)))
             (text (make-string (random 70) ?x)))
        (push (format "%d\t%d\t%d" width (length text) height) cases)
        (with-temp-buffer
          (cl-letf (((symbol-function 'get-buffer-window) (lambda (&rest _) t))
                    ((symbol-function 'window-body-width) (lambda (&rest _) width))
                    ((symbol-function 'window-body-height)
                     (lambda (&rest _) height)))
            (let ((drawn (overlay-get (tuned-spinner-draw-center nil text)
                                      'before-string)))
              (should (string-match "\\`\\(\n*\\)\\( *\\)x*\\'" drawn))
              (push (format "%d\t%d"
                            (length (match-string 2 drawn))
                            (length (match-string 1 drawn)))
                    expected))))))
    (tuned-pure-model--compare "center" (nreverse cases) (nreverse expected))))

(ert-deftest tuned-pure-model-tmux-move-agrees ()
  "The window keys do what the model does, in the same order."
  (tuned-pure-model--assert-source 'tuned-tmux-terminal)
  (let (cases expected)
    (pcase-dolist (`(,window ,in-tmux ,save) (tuned-pure-model--bits 3))
      ;; `tuned-tmux--move' and `tuned-tmux-next' share the model.
      (dolist (command (list (lambda () (tuned-tmux--move 'left "-L"))
                             #'tuned-tmux-next))
        (let ((actions nil)
              (tuned-tmux-save-on-switch save))
          (cl-letf (((symbol-function 'tuned-tmux-p) (lambda () in-tmux))
                    ((symbol-function 'save-some-buffers)
                     (lambda (&rest _) (push "save" actions)))
                    ((symbol-function 'call-process)
                     (lambda (&rest _) (push "pane" actions) 0)))
            (save-window-excursion
              (delete-other-windows)
              ;; A window on the left, and so a next window too.
              (when window
                (select-window (split-window-right)))
              (let ((before (selected-window)))
                (funcall command)
                (unless (eq before (selected-window))
                  (push "select" actions)))))
          (push (tuned-pure-model--row (list window in-tmux save)) cases)
          (push (concat "move:" (string-join (reverse actions) ",")) expected))))
    (tuned-pure-model--compare "move" (nreverse cases) (nreverse expected))))

(ert-deftest tuned-pure-model-tmux-paste-agrees ()
  "The same clipboard contents count as new in Lisp and in the model."
  (tuned-pure-model--assert-source 'tuned-tmux-terminal)
  (let (cases expected)
    (dolist (status '(0 1))
      (dolist (text '("" "a" "b" "中 文"))
        (dolist (last '(nil "" "a" "中 文"))
          (push (format "%d\t%s\t%s" (if (zerop status) 1 0) text (or last "-"))
                cases)
          (let ((out (tuned-tmux--foreign-text status text last)))
            (push (if out (concat "some:" out) "none") expected)))))
    (tuned-pure-model--compare "paste" (nreverse cases) (nreverse expected))))

(ert-deftest tuned-pure-model-tmux-stale-agrees ()
  "The same buffers are read again in Lisp and in the model."
  (tuned-pure-model--assert-source 'tuned-tmux-terminal)
  (let (cases expected)
    (with-temp-buffer
      (pcase-dolist (`(,file ,modified ,remote ,readable ,current)
                     (tuned-pure-model--bits 5))
        (setq buffer-file-name (and file "/nowhere/file"))
        (cl-letf (((symbol-function 'buffer-modified-p)
                   (lambda (&rest _) modified))
                  ((symbol-function 'file-remote-p) (lambda (&rest _) remote))
                  ((symbol-function 'file-readable-p)
                   (lambda (&rest _) readable))
                  ((symbol-function 'verify-visited-file-modtime)
                   (lambda (&rest _) current)))
          (push (if (tuned-tmux--stale-p (current-buffer)) "1" "0") expected))
        (push (tuned-pure-model--row
               (list file modified remote readable current))
              cases))
      (setq buffer-file-name nil))
    (tuned-pure-model--compare "stale" (nreverse cases) (nreverse expected))))

;; ------------------------------------------------------------
;; The mode line
;; ------------------------------------------------------------

(defvar evil-local-mode)
(defvar evil-state)
(defvar evil-visual-selection)

(defun tuned-pure-model--strings (alphabet count)
  "Return COUNT non-empty random strings over ALPHABET."
  (let ((state tuned-pure-model--seed)
        (strings nil))
    (dotimes (index count)
      (let ((made (tuned-pure-model--string alphabet (1+ (mod index 45)) state)))
        (push (car made) strings)
        (setq state (cdr made))))
    (nreverse strings)))

(ert-deftest tuned-pure-model-modeline-head-agrees ()
  "A HEAD line names the branch the model reads from it."
  (tuned-pure-model--assert-source 'tuned-modeline)
  (let ((cases (append
                '("ref: refs/heads/main" "ref: refs/heads/a/b-c"
                  "ref: refs/heads/x" "0123456789abcdef" "012345" "0123456")
                (tuned-pure-model--strings '("r" "e" "f" ":" " " "/" "a" "0") 60)
                (mapcar (lambda (name) (concat "ref: refs/heads/" name))
                        (tuned-pure-model--strings '("a" "/" "-" "." "%") 60)))))
    (tuned-pure-model--compare
     "head" cases
     (mapcar (lambda (head)
               (let ((branch (tuned-modeline--parse-head head)))
                 (if branch (concat "some:" branch) "none")))
             cases))))

(ert-deftest tuned-pure-model-modeline-escape-agrees ()
  "`%' is doubled as the model doubles it."
  (tuned-pure-model--assert-source 'tuned-modeline)
  (let ((cases (tuned-pure-model--strings '("%" "%" "a" " " "-" "中") 120)))
    (tuned-pure-model--compare
     "escape" cases (mapcar #'tuned-modeline--text cases))))

(ert-deftest tuned-pure-model-modeline-type-name-agrees ()
  "The suffix is taken off a major mode's name as the model takes it."
  (tuned-pure-model--assert-source 'tuned-modeline)
  (let ((cases (append
                '("emacs-lisp-mode" "c-ts-mode" "x-ts" "mode" "a-mode-b")
                (tuned-pure-model--strings '("a" "-ts" "-mode" "-" "t") 100))))
    (tuned-pure-model--compare
     "typename" cases
     ;; An empty result is an empty line on both sides.
     (mapcar #'tuned-modeline--type-name cases))))

(ert-deftest tuned-pure-model-modeline-width-agrees ()
  "A window of each width shows what the model shows."
  (tuned-pure-model--assert-source 'tuned-modeline)
  (let ((branches (tuned-pure-model--strings '("a" "/" "%" "-") 45))
        (tuned-modeline-icons nil)
        ;; A terminal that cannot show `…' would use three dots.
        (truncate-string-ellipsis "…")
        cases expected)
    (with-temp-buffer
      (setq buffer-file-coding-system 'utf-8-unix)
      (dolist (width '(10 49 50 59 60 79 80 99 100 200))
        (dolist (branch branches)
          (setq tuned-modeline--branch branch)
          (let ((info (tuned-modeline--file-info width)))
            (push (format "%d\t%s" width branch) cases)
            (push (format "%s|%s|%s"
                          (tuned-modeline--branch-section nil width)
                          (if (string-search "utf-8" info) "1" "0")
                          (if (string-search "fundamental" info) "1" "0"))
                  expected)))))
    (tuned-pure-model--compare "fit" (nreverse cases) (nreverse expected))))

(ert-deftest tuned-pure-model-modeline-state-agrees ()
  "Every Evil state has the block the model gives it."
  (tuned-pure-model--assert-source 'tuned-modeline)
  (let (cases expected)
    (dolist (state '(nil normal insert visual replace operator motion emacs))
      (dolist (selection '(char line block))
        (let ((evil-local-mode (and state t))
              (evil-state state)
              (evil-visual-selection selection))
          (pcase-let ((`(,kind . ,label) (tuned-modeline--state)))
            (push (format "%s\t%s" (or state "off") selection) cases)
            (push (format "%s\t%s" kind label) expected)))))
    (tuned-pure-model--compare "state" (nreverse cases) (nreverse expected))))

(defun tuned-pure-model--slot-observe (old)
  "The current buffer's mode line as the model prints it; OLD is the default."
  (let* ((wrapped (equal (car-safe mode-line-format)
                         tuned-spinner--mode-line-construct))
         (base (if wrapped (cadr mode-line-format) mode-line-format)))
    (concat (if (local-variable-p 'mode-line-format) "1" "0")
            (if wrapped "1" "0")
            (cond ((equal base tuned-modeline-format) "native")
                  ((equal base '("own")) "own")
                  ((equal base old) "old")
                  (t "?")))))

(defun tuned-pure-model--slot-run (ops)
  "Run OPS on a new buffer and return what it shows after each."
  (let ((old (default-value 'mode-line-format))
        (tuned-spinner-show-delay 1000)
        (seen nil))
    (unwind-protect
        (with-temp-buffer
          (dolist (op ops)
            (pcase op
              ("toggle" (tuned-modeline-mode (if tuned-modeline-mode -1 1)))
              ("start" (tuned-spinner-mode-line-start "x"))
              ("stop" (tuned-spinner-mode-line-stop))
              ("install" (tuned-spinner-mode-line-install))
              ("copy" (unless (local-variable-p 'mode-line-format)
                        (setq-local mode-line-format mode-line-format)))
              ((or "major" "own")
               (tuned-spinner-mode-line-stop)
               (kill-all-local-variables)
               (when (equal op "own")
                 (setq-local mode-line-format '("own")))))
            (push (tuned-pure-model--slot-observe old) seen))
          (tuned-spinner-mode-line-stop))
      (tuned-modeline-mode -1))
    (string-join (nreverse seen) " ")))

(ert-deftest tuned-pure-model-modeline-slot-agrees ()
  "Every order of the mode, loaders and major modes ends as in the model."
  (tuned-pure-model--assert-source 'tuned-modeline)
  (let ((ops '("toggle" "toggle" "toggle" "start" "stop" "install" "copy"
               "major" "own"))
        (state tuned-pure-model--seed)
        cases expected)
    (dotimes (index 400)
      (let (trace)
        (dotimes (_ (1+ (mod index 8)))
          (let ((step (tuned-pure-model--pick ops state)))
            ;; The LCG's low bits cycle quickly: draw twice.
            (push (car step) trace)
            (setq state (cdr (tuned-pure-model--next (cdr step))))))
        (push (string-join trace ",") cases)
        (push (tuned-pure-model--slot-run trace) expected)))
    ;; The loader that was lost when the mode went off.
    (let ((trace '("toggle" "start" "toggle")))
      (push (string-join trace ",") cases)
      (push (tuned-pure-model--slot-run trace) expected))
    (tuned-pure-model--compare "slot" (nreverse cases) (nreverse expected))))

(ert-deftest tuned-pure-model-parity-agrees ()
  "Lisp and the model find the same differences and the same unused excuses."
  (tuned-pure-model--assert-source 'tuned-parity)
  (let ((state tuned-pure-model--seed)
        (values '("f" "g" "-"))
        cases expected)
    (cl-flet ((pick (items)
                (let ((step (tuned-pure-model--pick items state)))
                  (setq state (cdr step))
                  (car step))))
      (dotimes (_ 300)
        (let (first second allowed)
          (dolist (table '(first second))
            (dotimes (_ (pick '(0 1 2 3 5)))
              (let ((entry (cons (cons (pick '("n" "i")) (pick '("a" "b" "SPC x")))
                                 (pick values))))
                (if (eq table 'first) (push entry first) (push entry second)))))
          (dotimes (_ (pick '(0 0 1 2 4)))
            (push (cons (pick values) (pick values)) allowed))
          (push (mapconcat
                 #'identity
                 (append
                  (mapcar (lambda (e) (format "A\t%s\t%s\t%s" (caar e) (cdar e) (cdr e)))
                          first)
                  (mapcar (lambda (e) (format "B\t%s\t%s\t%s" (caar e) (cdar e) (cdr e)))
                          second)
                  (mapcar (lambda (d) (format "X\t%s\t%s" (car d) (cdr d)))
                          allowed))
                 "\n")
                cases)
          (let ((result (tuned-parity-check first second allowed)))
            (dolist (place (car result))
              (push (format "U\t%s\t%s" (car place) (cdr place)) expected))
            (dolist (pair (cdr result))
              (push (format "S\t%s\t%s" (car pair) (cdr pair)) expected))
            (push "end" expected)))))
    (setq cases (nreverse cases))
    ;; One input, the cases separated by lines of "===".
    (should (equal (tuned-pure-model--run
                    "parity" (list (mapconcat #'identity cases "\n===\n")))
                   (nreverse expected)))))

;;; Window choice: real layouts against the proven models

(defun tuned-pure-model--window-buffer (name mode)
  "A buffer called NAME in MODE."
  (let ((buffer (get-buffer-create name)))
    (with-current-buffer buffer
      (unless (derived-mode-p mode)
        (funcall mode)))
    buffer))

(defun tuned-pure-model--one-window ()
  "Leave the frame with one ordinary, undedicated window."
  (let ((ignore-window-parameters t))
    (select-window (seq-find (lambda (window)
                               (not (window-parameter window 'window-side)))
                             (window-list)))
    (dolist (window (window-list))
      (unless (eq window (selected-window))
        (delete-window window))))
  (set-window-dedicated-p (selected-window) nil)
  (set-window-parameter nil 'tuned-panel nil))

(defun tuned-pure-model--open-case (roles buffers main second panel selected room)
  "Build a layout and ask `tuned-dired--target-window' where a file goes.
MAIN is (ROLE . DEDICATED), SECOND a role or nil, PANEL non-nil for a Dired
side window, SELECTED the index of the selected window and ROOM whether a
split can succeed.  ROLES is what the model is told the caller accepts, and
BUFFERS maps a role to a buffer.  Return (LINE . RESULT), or nil."
  (tuned-pure-model--one-window)
  (set-window-buffer nil (cdr (assoc (car main) buffers)))
  (let ((windows (list (list (selected-window) (car main) (cdr main)))))
    (when second
      (let ((window (split-window (selected-window) nil 'right)))
        (set-window-buffer window (cdr (assoc second buffers)))
        (setq windows (append windows (list (list window second nil))))))
    (when panel
      (let ((window (display-buffer-in-side-window
                     (cdr (assoc "dired" buffers))
                     '((side . left) (window-width . 16)))))
        (set-window-dedicated-p window nil)
        (setq windows (append windows (list (list window "dired" nil))))))
    (when (< selected (length windows))
      (set-window-dedicated-p (car (car windows)) (cdr main))
      ;; Use order, which the model's list follows: the selected window first.
      (let* ((current (nth selected windows))
             (order (cons current (remq current windows)))
             (file (tuned-pure-model--window-buffer "model-file.el"
                                                    'emacs-lisp-mode))
             (before (window-list nil 'nomini))
             (split (symbol-function 'tuned-windows--split))
             (parent nil))
        (dolist (entry (reverse order))
          (select-window (car entry)))
        (let* ((target
                (cl-letf (((symbol-function 'tuned-windows--split)
                           (lambda (from direction)
                             (setq parent from)
                             (and room (funcall split from direction)))))
                  (if (memq 'preview roles)
                      (tuned-dired--target-window file t)
                    (tuned-dired--target-window file))))
               (index (lambda (window)
                        (seq-position order window
                                      (lambda (entry w) (eq (car entry) w))))))
          (cons (format
                 "choose\t%s\t%s\t%d"
                 (mapconcat #'symbol-name roles ",")
                 (mapconcat
                  (lambda (entry)
                    (format "%s,%d,%d,%d,0,%d"
                            (nth 1 entry)
                            (if (window-parameter (car entry) 'window-side) 1 0)
                            (if (nth 2 entry) 1 0)
                            (if (eq (car entry) (car current)) 1 0)
                            (if room 1 0)))
                  order ";")
                 (if room 1 0))
                (cond ((memq target before)
                       (format "show %d" (funcall index target)))
                      ;; A lone dedicated window is the frame's root too:
                      ;; splitting it is the model's split of the root.
                      ((and (funcall index parent)
                            (tuned-windows--ordinary-p parent))
                       (format "beside %d" (funcall index parent)))
                      (t "root"))))))))

(ert-deftest tuned-pure-model-open-window-agrees ()
  "Over every small layout a file goes where the proven model says."
  (tuned-pure-model--assert-source 'tuned-windows)
  (let ((buffers
         (list (cons "source" (tuned-pure-model--window-buffer
                               "model-source.el" 'emacs-lisp-mode))
               (cons "preview" (tuned-pure-model--window-buffer
                                "*tuned-dired-preview-model*" 'special-mode))
               (cons "dired" (tuned-pure-model--window-buffer
                              "*tuned-dired: model*" 'special-mode))
               (cons "git-status" (tuned-pure-model--window-buffer
                                   "*git-status: model*" 'special-mode))
               (cons "other" (tuned-pure-model--window-buffer
                              "*model-other*" 'special-mode))))
        (names '("source" "preview" "dired" "git-status" "other"))
        cases expected)
    (unwind-protect
        (dolist (roles '((source) (source preview)))
          (dolist (main names)
            (dolist (dedicated '(nil t))
              (dolist (second (cons nil names))
                (dolist (panel '(nil t))
                  (dotimes (selected 3)
                    (dolist (room '(t nil))
                      (when-let* ((case (tuned-pure-model--open-case
                                         roles buffers (cons main dedicated)
                                         second panel selected room)))
                        (push (car case) cases)
                        (push (cdr case) expected)))))))))
      (tuned-pure-model--one-window))
    (should (> (length cases) 800))
    (tuned-pure-model--compare "open" (nreverse cases) (nreverse expected))))

(ert-deftest tuned-pure-model-panel-adopt-agrees ()
  "Over every small layout the panels show what the proven model says."
  (tuned-pure-model--assert-source 'tuned-panel)
  (let* ((buffers
          (list (cons "file" (tuned-pure-model--window-buffer
                              "model-file.el" 'emacs-lisp-mode))
                (cons "dired" (tuned-pure-model--window-buffer
                               "*tuned-dired: stray*" 'special-mode))
                (cons "status" (tuned-pure-model--window-buffer
                                "*git-status: stray*" 'special-mode))
                (cons "shown-dired" (tuned-pure-model--window-buffer
                                     "*tuned-dired: shown*" 'special-mode))
                (cons "shown-status" (tuned-pure-model--window-buffer
                                      "*git-status: shown*" 'special-mode))))
         (ids '(("*tuned-dired: shown*" . "1") ("*tuned-dired: stray*" . "2")
                ("*git-status: stray*" . "3") ("*git-status: shown*" . "4")))
         (was-on tuned-panel-mode)
         (kinds '("file" "dired" "status"))
         cases expected)
    (unwind-protect
        (progn
          (tuned-panel-mode 1)
          (dolist (left '(nil t))
            (dolist (right '(nil t))
              (dolist (first kinds)
                (dolist (second (cons nil kinds))
                  ;; Point in the first window, the second, or a panel.
                  (dolist (selected '(0 1 nil))
                    (unless (or (and (eql selected 1) (null second))
                                (and (null selected) (not left) (not right)))
                      (tuned-pure-model--one-window)
                      (set-window-buffer nil (cdr (assoc "file" buffers)))
                      (let ((windows (list (selected-window)))
                            (names (delq nil (list first second))))
                        (when second
                          (setq windows
                                (append windows
                                        (list (split-window nil nil 'right)))))
                        (cl-mapc (lambda (window name)
                                   (set-window-buffer window
                                                      (cdr (assoc name buffers)))
                                   (set-window-prev-buffers window nil)
                                   (set-window-next-buffers window nil))
                                 windows names)
                        (let ((panels
                               (delq nil
                                     (list
                                      (and left (tuned-panel-show
                                                 (cdr (assoc "shown-dired"
                                                             buffers))))
                                      (and right (tuned-panel-show
                                                  (cdr (assoc "shown-status"
                                                              buffers))))))))
                          (select-window (if selected
                                             (nth selected windows)
                                           (car panels)))
                          (push (format
                                 "%d\t%d\t%s" (if left 1 0) (if right 1 0)
                                 (mapconcat
                                  (lambda (i)
                                    (format "%s,%d" (nth i names)
                                            (if (eql i selected) 1 0)))
                                  (number-sequence 0 (1- (length names))) ";"))
                                cases)
                          (tuned-panel--fix-source-windows)
                          (push (mapconcat
                                 (lambda (side)
                                   (if-let* ((window (tuned-panel-window side)))
                                       (cdr (assoc (buffer-name
                                                    (window-buffer window))
                                                   ids))
                                     "-"))
                                 '(left right) " ")
                                expected))))))))))
      (tuned-pure-model--one-window)
      (unless was-on (tuned-panel-mode -1))
      (dolist (entry buffers)
        (kill-buffer (cdr entry))))
    (should (> (length cases) 80))
    (tuned-pure-model--compare "adopt" (nreverse cases) (nreverse expected))))

;; A window holds what the user had there when it shows its own earlier
;; buffer; anything else was put in to fill the hole.  The history `scratch'
;; is the untouched *scratch* of a new session: the model counts it as none.
(ert-deftest tuned-pure-model-panel-leftover-agrees ()
  "What is left of the editing windows is what the proven model says."
  (tuned-pure-model--assert-source 'tuned-panel)
  (let ((file (tuned-pure-model--window-buffer "model-file.el"
                                               'emacs-lisp-mode))
        (other (tuned-pure-model--window-buffer "model-before.el"
                                                'emacs-lisp-mode))
        (stray (tuned-pure-model--window-buffer "*tuned-dired: stray*"
                                                'special-mode))
        (was-on tuned-panel-mode)
        (scratch (get-scratch-buffer-create))
        ;; (tool . history)
        (kinds '((nil . t) (t . nil) (t . t) (t . scratch)))
        layouts cases expected)
    (dolist (a kinds)
      (push (list a) layouts)
      (dolist (b kinds)
        (push (list a b) layouts)
        (dolist (c kinds)
          (push (list a b c) layouts))))
    (unwind-protect
        (progn
          (tuned-panel-mode 1)
          (with-current-buffer scratch (erase-buffer))
          (dolist (layout (nreverse layouts))
            (tuned-pure-model--one-window)
            (let ((windows (list (selected-window))))
              (dotimes (_ (1- (length layout)))
                (setq windows
                      (append windows (list (split-window (car (last windows))
                                                          nil 'right)))))
              (cl-mapc (lambda (window spec)
                         (set-window-buffer window (if (car spec) stray file))
                         (set-window-prev-buffers
                          window
                          (and (car spec) (cdr spec)
                               (list (list (if (eq (cdr spec) 'scratch)
                                               scratch
                                             other)
                                           (copy-marker 1)
                                           (copy-marker 1)))))
                         (set-window-next-buffers window nil))
                       windows layout)
              (tuned-panel--fix-source-windows)
              (push (mapconcat (lambda (spec)
                                 (format "%d,%d" (if (car spec) 1 0)
                                         (if (memq (cdr spec) '(nil scratch))
                                             0
                                           1)))
                               layout ";")
                    cases)
              ;; Judged by each window's own history: a buffer Emacs picked
              ;; from its list to fill a hole is a placeholder, file or not.
              (push (mapconcat
                     (lambda (pair)
                       (let ((shown (window-buffer (car pair)))
                             (history (cddr pair)))
                         (cond ((eq shown stray) "stray")
                               ((not (cadr pair))
                                (if (eq shown file) "file" "WRONG"))
                               ((eq history t)
                                (if (eq shown other) "file" "WRONG"))
                               (t "placeholder"))))
                     (seq-filter (lambda (pair) (window-live-p (car pair)))
                                 (cl-mapcar #'cons windows layout))
                     ",")
                    expected))))
      (tuned-pure-model--one-window)
      (unless was-on (tuned-panel-mode -1))
      (mapc #'kill-buffer (list file other stray)))
    (should (> (length cases) 80))
    (tuned-pure-model--compare "left" (nreverse cases) (nreverse expected))))

;;; Quickfix: the real commands against the model

(defun tuned-pure-model--quickfix-window (window)
  "WINDOW as the model writes it: list shown, side, panel."
  (format "%d,%d,%d"
          (if (eq (window-buffer window) (tuned-quickfix--buffer)) 1 0)
          (if (window-parameter window 'window-side) 1 0)
          (if (window-parameter window 'tuned-panel) 1 0)))

(defun tuned-pure-model--quickfix-case (command panel mains side selected file)
  "Build a layout, run COMMAND on it and return (LINE . RESULT), or nil.
MAINS says which editing windows show the list; SIDE is `none', `qf' or
`tool' for the bottom side window, or `maximized' for a panel filling the
frame; PANEL turns `tuned-panel-mode' on; SELECTED is the selected window and
FILE the other buffer."
  (tuned-pure-model--one-window)
  (let ((windows (list (selected-window)))
        (tool (tuned-pure-model--window-buffer "*eshell: model*" 'special-mode)))
    (dotimes (_ (1- (length mains)))
      (setq windows (append windows (list (split-window (car (last windows))
                                                        nil 'right)))))
    (cl-mapc (lambda (window list)
               (set-window-buffer window (if list (tuned-quickfix--buffer) file))
               (set-window-prev-buffers window nil)
               (set-window-next-buffers window nil))
             windows mains)
    (pcase side
      ('maximized
       ;; As SPC w m leaves a panel: it fills the frame.
       (tuned-panel-show (tuned-quickfix--buffer) t)
       (tuned-panel-maximize)
       (setq windows (list (selected-window))))
      ((or 'qf 'tool)
       (let ((buffer (if (eq side 'qf) (tuned-quickfix--buffer) tool)))
         (if panel
             (tuned-panel-show buffer)
           (display-buffer-in-side-window
            buffer '((side . bottom) (slot . 0) (window-height . 6)
                     (dedicated . t)))))))
    (prog1
        (when (< selected (length windows))
          (select-window (nth selected windows))
          (let ((line (format
                       "%s\t%d\t%d\t%s" command (if panel 1 0)
                       (if (and panel (> (length (tuned-panel--buffers 'bottom))
                                         1))
                           1
                         0)
                       (mapconcat #'tuned-pure-model--quickfix-window
                                  (window-list nil 'nomini (selected-window))
                                  ";"))))
            (cons line
                  (condition-case nil
                      (progn
                        (if (equal command "open")
                            (tuned-quickfix-open)
                          (tuned-quickfix-close))
                        (mapconcat
                         #'identity
                         (sort (mapcar #'tuned-pure-model--quickfix-window
                                       (window-list nil 'nomini))
                               #'string<)
                         ";"))
                    (error "error")))))
      (setq tuned-panel--maximized nil
            tuned-panel--maximized-previous nil
            tuned-panel--maximized-others nil
            tuned-panel--reopen nil)
      (kill-buffer tool))))

(ert-deftest tuned-pure-model-quickfix-windows-agree ()
  "Over every small layout :copen and :cclose do what the model says."
  (tuned-pure-model--assert-source 'tuned-quickfix)
  (let ((file (tuned-pure-model--window-buffer "model-file.el"
                                               'emacs-lisp-mode))
        (was-on tuned-panel-mode)
        (tuned-quickfix--current nil)
        cases expected)
    (unwind-protect
        (progn
          (tuned-quickfix--fill (lambda () (insert "x")) "model")
          (dolist (panel '(nil t))
            (tuned-panel-mode (if panel 1 -1))
            (dolist (mains '((nil) (t) (nil nil) (t nil) (nil t) (t t)
                             (nil nil t)))
              (dolist (side (if (and panel (equal mains '(t)))
                                '(none qf tool maximized)
                              '(none qf tool)))
                (dotimes (selected 2)
                  (dolist (command '("open" "close"))
                    (when-let* ((case (tuned-pure-model--quickfix-case
                                       command panel mains side selected file)))
                      (push (car case) cases)
                      (push (cdr case) expected))))))))
      (tuned-pure-model--one-window)
      (tuned-panel-mode (if was-on 1 -1))
      (when (tuned-quickfix--buffer)
        (kill-buffer (tuned-quickfix--buffer)))
      (kill-buffer file))
    (should (> (length cases) 100))
    (tuned-pure-model--compare "qf" (nreverse cases) (nreverse expected))))

(ert-deftest tuned-pure-model-quickfix-name-agrees ()
  "swiper's regexp reads back from the name what the model reads back."
  (tuned-pure-model--assert-source 'tuned-quickfix)
  (let (cases expected)
    (dolist (search '("defun" "" "a\"b" "\"" "\"\"" "foo bar" "中文 \"x\""
                      "*quickfix \"y\"*" "a<2>" "x\"*<2>" "two\nlines" "\n"))
      (dolist (suffix '("" "<2>" "<13>"))
        (let ((name (concat (tuned-quickfix--name search) suffix)))
          (push (string-replace "\n" "\\n" name) cases)
          ;; The regexp `swiper--occur-buffer' callers use on `buffer-name'.
          (push (if (string-match "\"\\(.*\\)\"" name)
                    (concat "some:" (match-string 1 name))
                  "none")
                expected))))
    (tuned-pure-model--compare "qfname" (nreverse cases) (nreverse expected))))

(ert-deftest tuned-pure-model-quickfix-steps-the-list ()
  "]q steps through the list, whatever error buffer is current or was last."
  (tuned-pure-model--assert-source 'tuned-quickfix)
  (let ((tuned-quickfix--current nil)
        (other (get-buffer-create "*model-other-errors*"))
        chosen)
    (unwind-protect
        (let ((list (tuned-quickfix--fill (lambda () (insert "x\n")) "model")))
          (with-current-buffer list
            (setq-local next-error-function
                        (lambda (&rest _) (setq chosen 'list))))
          (with-current-buffer other
            (setq-local next-error-function
                        (lambda (&rest _) (setq chosen 'other))))
          (dolist (command (list #'tuned-quickfix-next
                                 #'tuned-quickfix-previous))
            (dolist (last (list nil other list))
              (let ((next-error-last-buffer last))
                (setq chosen nil)
                (with-current-buffer other
                  (funcall command 1))
                (should (eq chosen 'list))))))
      (when (tuned-quickfix--buffer)
        (kill-buffer (tuned-quickfix--buffer)))
      (kill-buffer other))))

;;; Change signs

(ert-deftest tuned-pure-model-gutter-agrees ()
  "The Lean diff, hunks and signs are those of `tuned-git-gutter--diff'.
A lower-case letter is a line of its own; a capital can only be last and is
that line without its newline.  Small caps make the search give up often."
  (tuned-pure-model--assert-source 'tuned-git-gutter)
  (let ((state tuned-pure-model--seed)
        (cases nil)
        (expected nil)
        (a (generate-new-buffer " *gutter-a*"))
        (b (generate-new-buffer " *gutter-b*")))
    (unwind-protect
        (cl-labels
            ((next (limit)
               (let ((step (tuned-pure-model--next state)))
                 (setq state (cdr step))
                 (mod (/ (car step) 7) limit)))
             (text ()
               (let ((step (tuned-pure-model--string
                            '("a" "b" "c" "d") (next 12) state)))
                 (setq state (cdr step))
                 (concat (car step) (nth (next 4) '("" "" "A" "B")))))
             (fill (buffer code)
               (with-current-buffer buffer
                 (erase-buffer)
                 (let ((case-fold-search nil))
                   (dolist (char (string-to-list code))
                     (if (<= ?a char ?z)
                         (insert char ?\n)
                       (insert (downcase char))))))))
          (dotimes (index 1500)
            (let* ((old (text))
                   ;; Every other case is an edit of the old text, so that
                   ;; long equal heads and tails occur.
                   (new (if (cl-evenp index)
                            (text)
                          (let ((at (next (1+ (length old)))))
                            (concat (downcase (substring old 0 at))
                                    (nth (next 3) '("" "c" "dd"))
                                    (substring old (min (length old) (+ at (next 3))))))))
                   (cap (nth (next 6) '(0 1 2 4 8 400))))
              (fill a old)
              (fill b new)
              (let ((hunks (tuned-git-gutter--diff a b cap)))
                (push (format "%d\t%s\t%s" cap old new) cases)
                (push (concat
                       (mapconcat (lambda (hunk) (mapconcat #'number-to-string hunk ","))
                                  hunks ";")
                       "|"
                       (mapconcat (lambda (sign) (format "%d:%s" (car sign) (cdr sign)))
                                  (tuned-git-gutter--signs hunks (length new))
                                  ","))
                      expected)))))
      (kill-buffer a)
      (kill-buffer b))
    (tuned-pure-model--compare "gutter" (nreverse cases) (nreverse expected))))

;;; Where the Git keys put point

(ert-deftest tuned-pure-model-land-agrees ()
  "The Lean landing model and the status view's aim at a file agree.
A file the status does not list gives `none': point is then at the top."
  (tuned-pure-model--assert-source 'tuned-git-status)
  (let ((state tuned-pure-model--seed)
        (cases nil)
        (expected nil))
    (dotimes (_ 300)
      (let (lists)
        (dotimes (_ 3)
          (let (names)
            (dolist (name '("a" "b" "d/c" "d/"))
              (let ((step (tuned-pure-model--next state)))
                (setq state (cdr step))
                (when (zerop (mod (/ (car step) 7) 3))
                  (push name names))))
            (push (nreverse names) lists)))
        (pcase-let ((`(,untracked ,unstaged ,staged) (nreverse lists))
                    (path (let ((step (tuned-pure-model--pick '("a" "b" "d/c") state)))
                            (setq state (cdr step))
                            (car step))))
          (push (mapconcat #'identity
                           (list path (string-join untracked ",")
                                 (string-join unstaged ",") (string-join staged ","))
                           "\t")
                cases)
          (with-temp-buffer
            (setq tuned-git-status--expanded (make-hash-table :test #'equal))
            (insert "Head:\n")
            (cl-loop for (title status names) in
                     `(("Untracked" untracked ,untracked)
                       ("Unstaged" unstaged ,unstaged)
                       ("Staged" staged ,staged))
                     do (tuned-git-status--insert-files
                         title status
                         (mapcar (lambda (name) (cons "modified" name)) names)
                         (make-hash-table :test #'equal)))
            (tuned-git-status--aim-at-file path)
            (tuned-git-status--apply-folds)
            (tuned-git-status--restore-point)
            (let ((section (tuned-git-status--section-at-point)))
              (push (cond ((eq (plist-get section :kind) 'file)
                           (format "%s:%s" (plist-get section :status)
                                   (plist-get section :path)))
                          ((= (point) (point-min)) "none")
                          (t "a heading"))
                    expected))))))
    (tuned-pure-model--compare "land" (nreverse cases) (nreverse expected))))

(ert-deftest tuned-pure-model-next-hunk-agrees ()
  "The Lean model and `tuned-git-gutter-next-hunk' stop on the same lines."
  (tuned-pure-model--assert-source 'tuned-git-gutter)
  (let ((state tuned-pure-model--seed)
        (cases nil)
        (expected nil))
    (dotimes (_ 400)
      (let (signs point)
        (dotimes (line 12)
          (let ((step (tuned-pure-model--pick '(nil nil add change delete) state)))
            (setq state (cdr step))
            (when (car step)
              (push (cons line (car step)) signs))))
        (setq signs (nreverse signs))
        (let ((step (tuned-pure-model--next state)))
          (setq state (cdr step)
                point (mod (/ (car step) 7) 12)))
        (push (format "%d\t%s" point
                      (mapconcat (lambda (sign)
                                   (format "%d:%c" (car sign)
                                           (aref (symbol-name (cdr sign)) 0)))
                                 signs ","))
              cases)
        (with-temp-buffer
          (dotimes (_ 12) (insert "x\n"))
          (setq tuned-git-gutter--overlays
                (mapcar (lambda (sign)
                          (goto-char (point-min))
                          (forward-line (car sign))
                          (let ((overlay (make-overlay (point) (1+ (point)))))
                            (overlay-put overlay 'tuned-git-gutter-kind (cdr sign))
                            overlay))
                        signs))
          (goto-char (point-min))
          (forward-line point)
          (push (condition-case nil
                    (progn (tuned-git-gutter-next-hunk)
                           (number-to-string (1- (line-number-at-pos))))
                  (user-error "none"))
                expected))))
    (tuned-pure-model--compare "nexthunk" (nreverse cases) (nreverse expected))))

;;; The log drawn while git prints it

(ert-deftest tuned-pure-model-git-log-agrees ()
  "The Lean log screen and `tuned-git-log' draw the same lines through any
order of new runs, chunks of old and new runs, and ends."
  (tuned-pure-model--assert-source 'tuned-git-log)
  (let ((state tuned-pure-model--seed)
        (cases nil)
        (expected nil))
    (cl-flet ((next (limit)
                (let ((step (tuned-pure-model--next state)))
                  (setq state (cdr step))
                  (mod (/ (car step) 7) limit))))
      (dotimes (_ 400)
        (with-temp-buffer
          (tuned-git-log-mode)
          (tuned-git-log--begin)
          (let ((events (list "s")))
            (dotimes (_ (next 14))
              ;; Mostly the current run, sometimes the one before.
              (let ((run (max 0 (- tuned-git-log--run (if (zerop (next 4)) 1 0)))))
                (pcase (next 8)
                  (0 (tuned-git-log--begin) (push "s" events))
                  (1 (tuned-git-log--finish run 0)
                     (push (format "d%d" run) events))
                  (_ (let ((text (let (parts)
                                   (dotimes (_ (next 5))
                                     (push (nth (next 4) '("a" "b" "/" "中"))
                                           parts))
                                   (apply #'concat parts))))
                       (tuned-git-log--chunk run (string-replace "/" "\n" text))
                       (push (format "c%d:%s" run text) events))))))
            (push (string-join (nreverse events) ";") cases)
            (push (concat
                   (string-join
                    (seq-take (cdr (split-string (buffer-string) "\n"))
                              tuned-git-log--count)
                    "|")
                   "#" (if tuned-git-log--finished "true" "false"))
                  expected)))))
    (tuned-pure-model--compare "gitlog" (nreverse cases) (nreverse expected))))

(ert-deftest tuned-pure-model-git-log-place-agrees ()
  "The Lean model of the bottom window and the real windows agree, through any
order of logs shown, another list in the window, and `q'."
  (tuned-pure-model--assert-source 'tuned-git-log)
  (let ((state tuned-pure-model--seed)
        (cases nil)
        (expected nil)
        (tuned-panel-mode nil)
        (edit (get-buffer-create "edit"))
        (names '("log1" "log2" "list")))
    (unwind-protect
        (save-window-excursion
          (dolist (name names)
            (with-current-buffer (get-buffer-create name)
              (unless (equal name "list")
                (tuned-git-log-mode)
                (setq tuned-git-log--file name))))
          (dotimes (_ 120)
            ;; Back to the one editing window: the last case may have left
            ;; the bottom window selected, and it must not be the one kept.
            (select-window (seq-find (lambda (window)
                                       (not (window-parameter window 'window-side)))
                                     (window-list nil 'nomini)))
            (let ((ignore-window-parameters t))
              (delete-other-windows))
            (set-window-dedicated-p nil nil)
            (switch-to-buffer edit)
            (let (events)
              (dotimes (_ 8)
                (let* ((step (tuned-pure-model--pick
                              '("slog1" "slog2" "slist" "q") state))
                       (event (car step))
                       (below (seq-find (lambda (window)
                                          (window-parameter window 'window-side))
                                        (window-list nil 'nomini))))
                  (setq state (cdr step))
                  (pcase event
                    ("q" (when below (quit-window nil below)))
                    ("slist" (display-buffer-in-side-window
                              (get-buffer "list")
                              '((side . bottom) (slot . 0) (dedicated . t))))
                    (_ (tuned-git-log--show (get-buffer (substring event 1)))))
                  (push event events)))
              (push (string-join (nreverse events) ";") cases)
              (push (mapconcat
                     (lambda (window)
                       (format "%s:%s"
                               (if (window-parameter window 'window-side) "v" "e")
                               (buffer-name (window-buffer window))))
                     (window-list nil 'nomini (frame-first-window))
                     "|")
                    expected))))
      (mapc #'kill-buffer (cons edit (mapcar #'get-buffer names))))
    (tuned-pure-model--compare "place" (nreverse cases) (nreverse expected))))

(ert-deftest tuned-pure-model-gutter-waits-agree ()
  "The Lean model and the trace probe begin and end the same waits."
  (tuned-pure-model--assert-source 'tuned-perf-probes)
  (let ((state tuned-pure-model--seed)
        (cases nil)
        (expected nil)
        (buffers (cl-loop for i below 3
                          collect (generate-new-buffer " *waits*"))))
    (unwind-protect
        (dotimes (_ 200)
          (let ((tuned-perf--gutter-waits nil)
                (tuned-perf--recording t)
                (tuned-perf--async-counter 0)
                events log)
            (cl-letf (((symbol-function 'tuned-perf--record)
                       (lambda (phase _name _cat _ts _dur _tid &optional _args id)
                         (push (cons phase id) log)))
                      ((symbol-function 'tuned-perf--elapsed) (lambda () 0)))
              (let ((ids nil))
                (dotimes (_ 10)
                  (let* ((step (tuned-pure-model--pick
                                '("s0" "s1" "s2" "d0" "d1" "d2") state))
                         (event (car step))
                         (number (- (aref event 1) ?0))
                         (buffer (nth number buffers))
                         (before (length log)))
                    (setq state (cdr step))
                    (if (eq (aref event 0) ?s)
                        (tuned-perf--gutter-open buffer)
                      (tuned-perf--gutter-close buffer))
                    (when (and (> (length log) before)
                               (equal (car (car log)) "b"))
                      (push (cons (cdr (car log)) number) ids))
                    (push event events)))
                (push (string-join (nreverse events) ";") cases)
                (push (mapconcat (lambda (entry)
                                   (format "%s%d" (car entry)
                                           (cdr (assoc (cdr entry) ids))))
                                 (reverse log) ";")
                      expected)))))
      (mapc #'kill-buffer buffers))
    (tuned-pure-model--compare "waits" (nreverse cases) (nreverse expected))))

(ert-deftest tuned-pure-model-gutter-timer-agrees ()
  "The Lean model and `tuned-git-gutter--schedule' arm the same delay."
  (tuned-pure-model--assert-source 'tuned-git-gutter)
  (let ((state tuned-pure-model--seed)
        (cases nil)
        (expected nil)
        (tuned-git-gutter-idle-delay 0.1)
        (tuned-git-gutter-fast-delay 0.01)
        (tuned-git-gutter-fast-cost 0.002))
    (dotimes (_ 300)
      (let ((tuned-git-gutter--pending nil)
            (tuned-git-gutter--timer nil)
            (tuned-git-gutter--armed nil)
            events buffers armed)
        (cl-letf (((symbol-function 'run-with-idle-timer)
                   (lambda (time &rest _) (setq armed (float-time time)) 'timer))
                  ((symbol-function 'cancel-timer)
                   (lambda (_) (setq armed nil))))
          (dotimes (_ 8)
            (let* ((step (tuned-pure-model--pick
                          '(nil 500 2000 2001 40000 run) state))
                   (cost (car step)))
              (setq state (cdr step))
              (if (eq cost 'run)
                  (progn (tuned-git-gutter--run)
                         (setq armed nil)
                         (push "r" events))
                (let ((buffer (generate-new-buffer " *timer*")))
                  (push buffer buffers)
                  (with-current-buffer buffer
                    (setq tuned-git-gutter--cost (and cost (/ cost 1e6))))
                  (tuned-git-gutter--schedule buffer)
                  (push (if cost (format "s%d" cost) "sn") events))))))
        (mapc #'kill-buffer buffers)
        (push (string-join (nreverse events) ";") cases)
        (push (if armed (number-to-string (round (* 1000 armed))) "none")
              expected)))
    (tuned-pure-model--compare "timer" (nreverse cases) (nreverse expected))))

(ert-deftest tuned-pure-model-context-agrees ()
  "The Lean walk and the regexp jumps of `tuned-context' find the same blocks,
and name the same definitions."
  (tuned-pure-model--assert-source 'tuned-context)
  (let ((state tuned-pure-model--seed)
        (cases nil)
        (expected nil))
    (cl-flet ((next (limit)
                (let ((step (tuned-pure-model--next state)))
                  (setq state (cdr step))
                  (mod (/ (car step) 7) limit))))
      (dotimes (_ 500)
        (let (lines)
          (dotimes (_ (1+ (next 14)))
            (push (cons (next 6)
                        (nth (next 7) '("d" "d" "o" "o" "blank" "comment" "close")))
                  lines))
          (with-temp-buffer
            (dolist (line lines)
              (insert (make-string (car line) ?\s)
                      (pcase (cdr line)
                        ("d" "def f") ("o" "x = 1") ("blank" "")
                        ("comment" "# def c") ("close" ")"))
                      "\n"))
            (delay-mode-hooks (python-mode))
            ;; Unbalanced brackets would leave the parser in one.
            (set-syntax-table (let ((table (copy-syntax-table (syntax-table))))
                                (modify-syntax-entry ?\) "." table)
                                table))
            (let* ((bound (next 7))
                   (top (point-max))
                   (found (tuned-context--walk top bound))
                   ;; Lines counted from the top upwards.
                   (number (lambda (position)
                             (1- (count-lines position (point-max))))))
              (push (format "%d\t%s" bound
                            (mapconcat (lambda (line)
                                         (format "%d:%s" (car line)
                                                 (if (member (cdr line) '("d" "o"))
                                                     (cdr line)
                                                   "s")))
                                       (reverse lines) ","))
                    cases)
              (push (concat
                     (mapconcat (lambda (p) (number-to-string (funcall number p)))
                                found ",")
                     "|"
                     (mapconcat
                      (lambda (p) (number-to-string (funcall number p)))
                      (reverse (seq-filter
                                (lambda (p)
                                  (goto-char p)
                                  (tuned-context--definition-p
                                   (string-trim (buffer-substring
                                                 p (line-end-position)))))
                                found))
                      ","))
                    expected))))))
    (tuned-pure-model--compare "context" (nreverse cases) (nreverse expected))))

(ert-deftest tuned-pure-model-context-kept-agrees ()
  "The Lean model and `tuned-context' compute a header at the same looks."
  (tuned-pure-model--assert-source 'tuned-context)
  (let ((state tuned-pure-model--seed)
        (cases nil)
        (expected nil))
    (save-window-excursion
      (delete-other-windows)
      (dotimes (_ 200)
        (let ((buffer (generate-new-buffer "kept"))
              (chain (symbol-function 'tuned-context--chain))
              (computed nil)
              events looks)
          (unwind-protect
              (with-current-buffer buffer
                (insert "def f():\n" (string-join (make-list 30 "    x\n")))
                (delay-mode-hooks (python-mode))
                (add-hook 'before-change-functions
                          #'tuned-context--before-change nil t)
                (add-hook 'after-change-functions
                          #'tuned-context--after-change nil t)
                (switch-to-buffer buffer)
                (set-window-parameter nil 'tuned-context nil)
                (cl-letf (((symbol-function 'tuned-context--chain)
                           (lambda (position)
                             (setq computed t)
                             (funcall chain position))))
                  (let ((top (save-excursion (goto-char (point-min))
                                             (line-beginning-position 10))))
                    (dotimes (_ 12)
                      (let* ((step (tuned-pure-model--pick
                                    '("b" "w" "s" "l" "l") state))
                             (event (car step)))
                        (setq state (cdr step))
                        (push event events)
                        (pcase event
                          ("b" (goto-char (point-max)) (insert "    y\n"))
                          ("w" (goto-char (+ top 5)) (insert "z"))
                          ("s" (let ((inhibit-modification-hooks t))
                                 (goto-char (point-max))
                                 (insert "    s\n")))
                          (_ (setq computed nil)
                             (tuned-context--for (selected-window) top)
                             (push (if computed "1" "0") looks))))))))
            (kill-buffer buffer))
          (push (string-join (nreverse events) ";") cases)
          (push (apply #'concat (nreverse looks)) expected))))
    (tuned-pure-model--compare "kept" (nreverse cases) (nreverse expected))))

;;; Lean documentation

(ert-deftest tuned-pure-model-lean-doc-token ()
  "The token at point is the one the model finds."
  (random "lean-doc-token")
  (let ((alphabet "aλαΠ₁ⱼ𝒜é×_\'!?#<;> .[@x1")
        cases expected)
    (dotimes (_ 600)
      (let* ((word (lambda (size)
                     (apply #'string
                            (cl-loop repeat size
                                     collect (aref alphabet
                                                   (random (length alphabet)))))))
             (line (funcall word (1+ (random 12))))
             (tokens (make-hash-table :test #'equal))
             (longest 0)
             names)
        ;; Tokens are mostly cut from the line, so that many are found.
        (dotimes (_ 6)
          (let* ((start (random (length line)))
                 (end (+ start 1 (random (- (length line) start))))
                 (token (substring line start end)))
            (unless (string-search " " token)
              (puthash token t tokens)
              (setq longest (max longest (length token)))
              (push token names))))
        (when names
          (let* ((point (random (1+ (length line))))
                 (span (tuned-lean-doc--token-at tokens longest line point)))
            (push (format "%s\t%d\t%s" (string-join names " ") point line) cases)
            (push (if span (format "%d %d" (car span) (cdr span)) "none")
                  expected)))))
    (tuned-pure-model--compare "leandoctoken" cases expected)))

(ert-deftest tuned-pure-model-lean-doc-entries ()
  "The entries of a token, and their order, are the model's."
  (random "lean-doc-entries")
  (let ((cats ["tactic" "conv" "term" "command" "attr" "basic" "type"
               "decl"])
        cases expected)
    (dotimes (_ 300)
      (let ((rows (cl-loop for n below (1+ (random 8))
                           collect (list (aref cats (random 8))
                                         (if (zerop (random 3)) "b" "a")
                                         (number-to-string n)
                                         (if (zerop (random 4)) "" "d"))))
            (here (aref cats (random 8))))
        (push (format "a\t%s\t%s" here
                      (mapconcat (pcase-lambda (`(,cat ,token ,n ,doc))
                                   (format "%s,%s,%d,%s" cat token
                                           (if (equal doc "") 0 1) n))
                                 rows " "))
              cases)
        (push (string-join
                 (cons "=" (mapcar (lambda (row) (nth 2 row))
                                   (tuned-lean-doc--entries rows "a" here)))
                 " ")
              expected)))
    (tuned-pure-model--compare "leandocentries" cases expected)))

(ert-deftest tuned-pure-model-lean-doc-commands ()
  "Any sequence of commands leaves the model's state."
  (random "lean-doc-commands")
  (let (cases expected)
    (dotimes (_ 400)
      (let (state words)
        (dotimes (_ (1+ (random 14)))
          (let* ((v (random 3))
                 (q (if (zerop (random 2)) "x" "y"))
                 (here (zerop (random 2)))
                 (kind (aref [ask disk press built failed] (random 5))))
            (push (pcase kind
                    ('ask "a")
                    ('disk (format "d:%d:%d" v (if here 1 0)))
                    ('press (format "p:%d:%s" v q))
                    ('built (format "b:%d" v))
                    ('failed (format "f:%d" v)))
                  words)
            (setq state (tuned-lean-doc--step
                         state (pcase kind
                                 ('ask '(ask))
                                 ('disk (list kind v here))
                                 ('press (list kind v q))
                                 (_ (list kind v)))))))
        (push (string-join (reverse words) " ") cases)
        (let ((nums (lambda (l) (mapconcat #'number-to-string l ",")))
              (pair (lambda (p) (if p (format "%d/%s" (car p) (cdr p)) "-")))
              (shown (plist-get state :shown)))
          (push (format "%s;%s;%s;%s;%s"
                        (funcall nums (plist-get state :cached))
                        (funcall nums (plist-get state :building))
                        (funcall pair (plist-get state :waiting))
                        (if shown (apply #'format "%d/%d/%s" shown) "-")
                        (funcall pair (plist-get state :asked)))
                expected))))
    (tuned-pure-model--compare "leandocrun" cases expected)))

(ert-deftest tuned-pure-model-lean-doc-history ()
  "Any sequence of commands leaves the model's history."
  (random "lean-doc-history")
  (let ((has (lambda (v tok)
               (not (or (equal tok "u") (and (= v 1) (equal tok "y"))))))
        cases expected)
    (dotimes (_ 500)
      (let (state words)
        (dotimes (_ (1+ (random 16)))
          (let ((v (random 2))
                (tok (aref ["x" "y" "z" "u"] (random 4)))
                (point (random 9))
                event word)
            (pcase (random 9)
              ((or 0 1) (setq event (list 'ask v tok)
                              word (format "a:%d:%s" v tok)))
              ((or 2 3) (let ((pending (plist-get state :pending)))
                          ;; Mostly the answer that is waited for.
                          (when (and pending (< (random 4) 3))
                            (setq v (car pending) tok (cdr pending))))
                        (setq event (list 'arrive v tok nil)
                              word (format "r:%d:%s" v tok)))
              ((or 4 5 6) (setq event (list 'follow tok point nil)
                                word (format "f:%s:%d" tok point)))
              (7 (setq event '(back) word "b"))
              (_ (if (zerop (random 4))
                     (setq event '(close) word "c")
                   (setq event '(back) word "b"))))
            (push word words)
            (setq state (tuned-lean-doc--nav-step has state event))))
        (push (string-join (reverse words) " ") cases)
        (let ((page (lambda (p) (format "%d/%s/%d" (nth 0 p) (nth 1 p) (nth 2 p))))
              (cur (plist-get state :cur))
              (pending (plist-get state :pending)))
          (push (format "%s;%s;%s"
                        (if cur (funcall page cur) "-")
                        (mapconcat page (plist-get state :back) ",")
                        (if pending
                            (format "%d/%s" (car pending) (cdr pending))
                          "-"))
                expected))))
    (tuned-pure-model--compare "leandocnav" cases expected)))

(ert-deftest tuned-pure-model-lean-doc-fill ()
  "The lines of a page are joined as the model joins them."
  (random "lean-doc-fill")
  (let ((marks [blank fence item heading text text text text deep])
        cases expected)
    (dotimes (_ 500)
      (let ((lines (cl-loop for n below (1+ (random 10))
                            collect (cons (aref marks (random (length marks)))
                                          (format "%d%s" n
                                                  (if (zerop (random 4))
                                                      ":" ""))))))
        (push (mapconcat (lambda (line) (format "%s|%s" (car line) (cdr line)))
                         lines "\t")
              cases)
        (push (string-join
               (cons "=" (mapcar (lambda (block)
                                   (format "%s|%s" (car block)
                                           (string-join (cdr block) "/")))
                                 (tuned-lean-doc--fill lines)))
               "\t")
              expected)))
    (tuned-pure-model--compare "leandocfill" cases expected)))

(ert-deftest tuned-pure-model-lean-doc-prefetch ()
  "Openings among the commands leave the model's state."
  (random "lean-doc-prefetch")
  (let (cases expected)
    (dotimes (_ 500)
      (let (state words)
        (dotimes (_ (1+ (random 14)))
          (let ((v (random 3))
                (q (if (zerop (random 2)) "x" "y"))
                (flag (< (random 3) 2))
                (kind (aref [ask disk press built failed visit visit visit]
                            (random 8))))
            (push (pcase kind
                    ('ask "a")
                    ('disk (format "d:%d:%d" v (if flag 1 0)))
                    ('press (format "p:%d:%s" v q))
                    ('built (format "b:%d" v))
                    ('failed (format "f:%d" v))
                    ('visit (format "v:%d:%d" v (if flag 1 0))))
                  words)
            (setq state (tuned-lean-doc--step
                         state (pcase kind
                                 ('ask '(ask))
                                 ((or 'disk 'visit) (list kind v flag))
                                 ('press (list kind v q))
                                 (_ (list kind v)))))))
        (push (string-join (reverse words) " ") cases)
        (let ((nums (lambda (l) (mapconcat #'number-to-string l ",")))
              (waiting (plist-get state :waiting))
              (shown (plist-get state :shown)))
          (push (format "%s;%s;%s;%s;%s"
                        (funcall nums (plist-get state :cached))
                        (funcall nums (plist-get state :building))
                        (if waiting
                            (format "%d/%s" (car waiting) (cdr waiting))
                          "-")
                        (if shown (apply #'format "%d/%d/%s" shown) "-")
                        (funcall nums (plist-get state :tried)))
                expected))))
    (tuned-pure-model--compare "leandocprefetch" cases expected)))

(ert-deftest tuned-pure-model-lean-doc-web ()
  "The manual's addresses, downloads and shown addresses are the model's."
  (random "lean-doc-web")
  (let ((index (lambda (_release kind)
                 (pcase kind ("k" "A/#k") ("bad" "../x"))))
        ;; Every target, in the order of `webTargets' in TunedCheck.lean.
        (targets (mapcan (lambda (release)
                           (mapcan (lambda (kind)
                                     (list (list release kind nil)
                                           (list release kind t)))
                                   '("k" "bad" "none")))
                         '(nil "1.0.0" "2.0.0")))
        cases expected)
    (dotimes (_ 400)
      (let (state words)
        (dotimes (_ (1+ (random 12)))
          (let ((release (aref [nil "1.0.0" "2.0.0"] (random 3)))
                (kind (aref ["k" "bad" "none"] (random 3)))
                (tactic (zerop (random 2)))
                (what (aref [press press arrived failed] (random 4))))
            (push (pcase what
                    ('press (format "p:%s:%s:%d" (or release "-") kind
                                    (if tactic 1 0)))
                    ('arrived (format "a:%s" (or release "-")))
                    (_ (format "f:%s" (or release "-"))))
                  words)
            (setq state (tuned-lean-doc--web-step
                         index state
                         (if (eq what 'press)
                             (list 'press (list release kind tactic))
                           (list what release))))))
        (push (string-join (reverse words) " ") cases)
        (let ((rel (lambda (r) (or r "-")))
              (waiting (plist-get state :waiting)))
          (push (string-join
                 (list (mapconcat rel (plist-get state :cached) ",")
                       (mapconcat rel (plist-get state :fetching) ",")
                       (if waiting
                           (format "%s/%s" (funcall rel (car waiting))
                                   (cadr waiting))
                         "-")
                       (string-join (plist-get state :opened) ",")
                       (mapconcat
                        (lambda (target)
                          (tuned-lean-doc--shown index state target))
                        targets ","))
                 ";")
                expected))))
    (tuned-pure-model--compare "leandocweb" cases expected)))

(ert-deftest tuned-pure-model-lean-doc-summary ()
  "The note of a paragraph is the model's."
  (random "lean-doc-summary")
  (let ((pieces ["a" "b" " " "." ". " "`" "x" "é" "…"])
        cases expected)
    (dotimes (_ 600)
      (let ((limit (random 12))
            (text (apply #'concat
                         (cl-loop repeat (random 16)
                                  collect (aref pieces (random (length pieces)))))))
        (push (format "%d\t%s" limit text) cases)
        (push (concat "=" (tuned-lean-doc--summary limit text)) expected)))
    (tuned-pure-model--compare "leandocsummary" cases expected)))

(ert-deftest tuned-pure-model-lean-doc-hover ()
  "The note comes, stays and goes as the model says, at every step."
  (tuned-pure-model--assert-source 'tuned-lean-doc)
  (random "lean-doc-hover")
  (let (cases expected)
    (dotimes (_ 600)
      (let (state words states)
        (dotimes (_ (1+ (random 16)))
          (let* ((gen (or (plist-get state :gen) 0))
                 ;; Three places the word may be, and nowhere.
                 (place (let ((p (random 4))) (and (> p 0) p)))
                 (event
                  (pcase (random 9)
                    ((or 0 1) (list 'command place))
                    ((or 2 3 4) (list 'check place))
                    ((or 5 6 7)
                     (list 'rest
                           ;; Mostly the current wait, sometimes a stale one.
                           (if (zerop (random 5)) (max 0 (1- gen)) gen)
                           place))
                    (_ (list 'leave)))))
            (push (pcase event
                    (`(command ,p) (format "c:%s" (or p "-")))
                    (`(check ,p) (format "k:%s" (or p "-")))
                    (`(rest ,g ,p) (format "r:%d:%s" g (or p "-")))
                    (_ "l"))
                  words)
            (setq state (tuned-lean-doc--hover-step state event))
            (push (format "%d;%s;%d;%d"
                          (plist-get state :gen)
                          (or (plist-get state :shown) "-")
                          (if (plist-get state :pending) 1 0)
                          (if (plist-get state :spent) 1 0))
                  states)))
        (push (string-join (reverse words) " ") cases)
        (push (concat "=" (string-join (reverse states) "/")) expected)))
    (tuned-pure-model--compare "leandochover" cases expected)))

(ert-deftest tuned-pure-model-lean-doc-display ()
  "The note is a popup where the model says."
  (tuned-pure-model--assert-source 'tuned-lean-doc)
  (let (cases expected)
    (dolist (style '(echo popup))
      (dolist (graphic '(nil t))
        (dolist (posframe '(nil t))
          (push (format "%d;%d;%d" (if (eq style 'popup) 1 0)
                        (if graphic 1 0) (if posframe 1 0))
                cases)
          (push (if (tuned-lean-doc--uses-popup style graphic posframe) "1" "0")
                expected))))
    (tuned-pure-model--compare "leandocdisplay" cases expected)))

(ert-deftest tuned-pure-model-lean-doc-mute ()
  "A note put away stays away as the model says."
  (tuned-pure-model--assert-source 'tuned-lean-doc)
  (random "lean-doc-mute")
  (let (cases expected)
    (dotimes (_ 300)
      (let* ((pick (lambda () (let ((n (random 4))) (and (> n 0) n))))
             (muted (funcall pick))
             (word (funcall pick))
             (got (tuned-lean-doc--hover-mute muted word)))
        (push (format "%s;%s" (or muted "-") (or word "-")) cases)
        (push (format "%d;%s" (if (car got) 1 0) (or (cdr got) "-"))
              expected)))
    (tuned-pure-model--compare "leandocmute" cases expected)))

(ert-deftest tuned-pure-model-elisp-doc-kind ()
  "What an Emacs Lisp note is about is what the model says."
  (tuned-pure-model--assert-source 'tuned-elisp-doc)
  (let (cases expected)
    ;; Every place with every set of documented kinds.
    (dolist (place '(function call quoted plain))
      (dotimes (bits 8)
        (let ((have (cl-loop for kind in '(function variable face)
                             for i from 0
                             when (/= 0 (logand bits (ash 1 i))) collect kind)))
          (push (format "%s\t%s" place (mapconcat #'symbol-name have ","))
                cases)
          (push (symbol-name (or (tuned-elisp-doc--kind place have) '-))
                expected))))
    (tuned-pure-model--compare "elispkind" (nreverse cases)
                               (nreverse expected))))

(ert-deftest tuned-pure-model-elisp-doc-cut ()
  "The line of an Emacs Lisp note is cut as the model says."
  (tuned-pure-model--assert-source 'tuned-elisp-doc)
  (random "elisp-doc-cut")
  (let ((pieces ["a" "b" " " "." "`" "'" "中" "\n"])
        cases expected)
    (dotimes (_ 500)
      (let ((limit (random 12))
            (text (apply #'concat
                         (cl-loop repeat (random 20)
                                  collect (aref pieces (random (length pieces)))))))
        (push (format "%d\t%s" limit (string-replace "\n" "|" text)) cases)
        (push (concat "=" (tuned-elisp-doc--cut limit text)) expected)))
    (tuned-pure-model--compare "elispcut" (nreverse cases)
                               (nreverse expected))))

(ert-deftest tuned-pure-model-lean-highlight ()
  "The words of a Lean line colored as keywords are the model's."
  (random "lean-highlight")
  (let ((pieces ["simp" "dsimp" "rename_i" "rename" "rfl" "rfl'" "exact"
                 "at" "only" "using" "h" "hn" "x" "Eq" " " " " " " "." ";"
                 "(" ")" "?" "_" "'"])
        (known (append tuned-lean--keywords tuned-lean--tactics))
        cases expected)
    (dotimes (_ 600)
      (let ((text (apply #'concat
                         (cl-loop repeat (1+ (random 10))
                                  collect (aref pieces (random (length pieces)))))))
        ;; The known names the line could hold, for the model's `known'.
        (push (format "%s\t%s"
                      (string-join (seq-filter (lambda (w) (string-search w text))
                                               known)
                                   ",")
                      text)
              cases)
        (push (with-temp-buffer
                (insert text)
                (tuned-lean-mode)
                (font-lock-ensure)
                (let ((pos (point-min)) words)
                  (while (< pos (point-max))
                    (let ((end (next-single-property-change pos 'face nil
                                                            (point-max))))
                      (when (eq (get-text-property pos 'face)
                                'font-lock-keyword-face)
                        (push (buffer-substring-no-properties pos end) words))
                      (setq pos end)))
                  (concat "=" (string-join (nreverse words) ","))))
              expected)))
    (tuned-pure-model--compare "leanhighlight" cases expected)))

;;; Jumping to a declaration of a Lean file

(ert-deftest tuned-pure-model-lean-name-parts ()
  "A name is cut where the model cuts it."
  (tuned-pure-model--assert-source 'tuned-lean)
  (random "lean-name-parts")
  (let ((pieces ["a" "Nat" "." "." "«" "»" "'" "?" "_root_" "ℕ"])
        cases expected)
    (dotimes (_ 600)
      (let ((name (apply #'concat
                         (cl-loop repeat (1+ (random 9))
                                  collect (aref pieces
                                                (random (length pieces)))))))
        (push name cases)
        (push (concat "=" (string-join (tuned-lean--name-parts name) "|"))
              expected)))
    (tuned-pure-model--compare "leanparts" cases expected)))

(defun tuned-pure-model--lean-name (parts)
  "Return a random name of one to PARTS parts."
  (let ((pool ["A" "B" "a" "b" "«c.d»"]))
    (string-join (cl-loop repeat (1+ (random parts))
                          collect (aref pool (random (length pool))))
                 ".")))

(defun tuned-pure-model--lean-token ()
  "Return a random line of a scope case, as `tuned-check leanjump' reads it."
  (pcase (random 9)
    (0 (concat "n:" (tuned-pure-model--lean-name 2)))
    (1 (concat "s:" (tuned-pure-model--lean-name 2)))
    (2 (if (zerop (random 2)) "s" "m"))
    (3 (if (zerop (random 2))
           "e"
         (concat "e:" (tuned-pure-model--lean-name 2))))
    (4 (concat "d:_root_." (tuned-pure-model--lean-name 2)))
    (_ (concat "d:" (tuned-pure-model--lean-name 3)))))

(defun tuned-pure-model--lean-source (token)
  "Return the Lean line that TOKEN stands for."
  (pcase-let ((`(,kind ,name) (split-string token ":")))
    (pcase kind
      ("n" (concat "namespace " name))
      ("s" (if name (concat "section " name) "noncomputable section"))
      ("m" "mutual")
      ("e" (if name (concat "end " name) "end"))
      ("d" (concat "def " name " : Nat := 0")))))

(ert-deftest tuned-pure-model-lean-jump ()
  "Real text is read, scoped and searched as the model does."
  (tuned-pure-model--assert-source 'tuned-lean)
  (random "lean-jump")
  (let (cases expected)
    (dotimes (_ 600)
      (let* ((here (cl-loop repeat (1+ (random 14))
                            collect (tuned-pure-model--lean-token)))
             (there (cl-loop repeat (random 8)
                             collect (tuned-pure-model--lean-token)))
             (k (random (1+ (length here))))
             (query (tuned-pure-model--lean-name 3))
             (declarations
              (lambda (tokens start)
                (with-temp-buffer
                  (set-syntax-table tuned-lean--syntax-table)
                  (dolist (token tokens)
                    (insert (tuned-pure-model--lean-source token) "\n"))
                  ;; The place of a declaration is its line, for the model.
                  (mapcar (lambda (d)
                            (list (car d)
                                  (+ start -1 (line-number-at-pos (nth 1 d)))
                                  (nth 2 d)))
                          (car (tuned-lean--walk (tuned-lean--events)))))))
             (scope
              (with-temp-buffer
                (set-syntax-table tuned-lean--syntax-table)
                (dolist (token (seq-take here k))
                  (insert (tuned-pure-model--lean-source token) "\n"))
                (cdr (tuned-lean--walk (tuned-lean--events)))))
             (found
              (tuned-lean--lookup
               (tuned-lean--name-parts query) scope
               (list (lambda () (funcall declarations here 0))
                     (lambda () (funcall declarations there 1000))))))
        (push (format "%s\t%d\t%s\t%s" (string-join here " ") k query
                      (string-join there " "))
              cases)
        (push (concat "="
                      (mapconcat (lambda (d)
                                   (format "%d:%s" (nth 1 d)
                                           (string-join (car d) ".")))
                                 found ","))
              expected)))
    (tuned-pure-model--compare "leanjump" cases expected)))

;;; The note on a Lean definition

(ert-deftest tuned-pure-model-lean-visible ()
  "What real text opens and shows is what the model does."
  (tuned-pure-model--assert-source 'tuned-lean)
  (random "lean-visible")
  (let (cases expected)
    (dotimes (_ 600)
      (let* ((here (cl-loop repeat (1+ (random 14))
                            collect
                            (if (< (random 4) 1)
                                (concat (if (zerop (random 3)) "i:" "o:")
                                        (tuned-pure-model--lean-name 2)
                                        (if (zerop (random 3))
                                            (concat "," (tuned-pure-model--lean-name 2))
                                          ""))
                              (tuned-pure-model--lean-token))))
             (k (random (1+ (length here))))
             (query (tuned-pure-model--lean-name 2))
             (source
              (lambda (token)
                (pcase-let ((`(,kind ,names) (split-string token ":")))
                  (if (member kind '("o" "i"))
                      (concat "open " (string-replace "," " " names)
                              (if (equal kind "i") " in" ""))
                    (tuned-pure-model--lean-source token))))))
        (with-temp-buffer
          (tuned-lean--use-syntax)
          (dolist (token here)
            (insert (funcall source token) "\n"))
          (let* ((events (tuned-lean--events))
                 (end (progn (goto-char (point-min))
                             (forward-line k)
                             (point)))
                 (before (seq-take-while (lambda (e) (< (car e) end)) events))
                 (scope (cdr (tuned-lean--walk before)))
                 (opened (tuned-lean--opened before))
                 (found (tuned-lean--visible
                         (tuned-lean--name-parts query) scope opened
                         (car (tuned-lean--walk events)))))
            (push (format "%s\t%d\t%s" (string-join here " ") k query) cases)
            (push (concat "="
                          (mapconcat (lambda (d)
                                       (number-to-string
                                        (1- (line-number-at-pos (nth 1 d)))))
                                     found ",")
                          "|"
                          (mapconcat (lambda (n) (string-join n "."))
                                     opened ","))
                  expected)))))
    (tuned-pure-model--compare "leanvisible" cases expected)))

(ert-deftest tuned-pure-model-lean-signature ()
  "The head of a declaration ends where the model ends it."
  (tuned-pure-model--assert-source 'tuned-lean)
  (random "lean-signature")
  (let ((pieces ["def " "x" " " " " ":" "=" ":=" "where" "w" "(" ")" "{" "}"
                 "⟨" "⟩" "[" "]" "|" "~" "~" "_" "'" "ℕ"])
        cases expected)
    (dotimes (_ 600)
      (let ((text (apply #'concat
                         (cl-loop repeat (1+ (random 16))
                                  collect (aref pieces
                                                (random (length pieces)))))))
        (push text cases)
        (push (format "=%d" (tuned-lean--signature-length
                             (string-replace "~" "\n" text)))
              expected)))
    (tuned-pure-model--compare "leansig" cases expected)))

(ert-deftest tuned-pure-model-lean-strings ()
  "Emacs finds a string open where the model does."
  (tuned-pure-model--assert-source 'tuned-lean)
  (random "lean-strings")
  (let ((pieces ["\"" "\"" "'" "'" "\\" "a" " " "(" "'\"'"])
        cases expected)
    (dotimes (_ 600)
      (let ((text (apply #'concat
                         (cl-loop repeat (1+ (random 10))
                                  collect (aref pieces
                                                (random (length pieces)))))))
        (push text cases)
        (push (with-temp-buffer
                (tuned-lean--use-syntax)
                (insert text)
                (if (nth 3 (syntax-ppss (point-max))) "=1" "=0"))
              expected)))
    (tuned-pure-model--compare "leanstring" cases expected)))

(ert-deftest tuned-pure-model-lean-meaning ()
  "Every word means to `C-]' what the model says."
  (tuned-pure-model--assert-source 'tuned-lean)
  (let (cases expected)
    (dotimes (i 64)
      (let ((bits (cl-loop for k below 6 collect (= 1 (logand (ash i (- k)) 1)))))
        (push (mapconcat (lambda (b) (if b "1" "0")) bits "") cases)
        (push (symbol-name (apply #'tuned-lean--meaning bits)) expected)))
    (tuned-pure-model--compare "leanmeaning" cases expected)))

(ert-deftest tuned-pure-model-markdown-math-spans ()
  "Formulas are found where the model finds them."
  (tuned-pure-model--assert-source 'tuned-markdown-math)
  (random "markdown-math-spans")
  (let ((pieces ["$" "$" "$" "$$" "`" "\\" "\\[" "\\]" "\\(" "\\)" " " "a" "1" "\n"])
        cases expected)
    (dotimes (_ 600)
      (let (parts)
        (dotimes (_ (1+ (random 14)))
          (push (aref pieces (random (length pieces))) parts))
        (let ((text (apply #'concat parts)))
          (push (string-replace "\n" "~" text) cases)
          (push (concat "=" (mapconcat (lambda (span)
                                         (mapconcat #'number-to-string span ","))
                                       (tuned-markdown-math--spans text) ";"))
                expected))))
    (tuned-pure-model--compare "mathspans" cases expected)))

(ert-deftest tuned-pure-model-markdown-math-tokens ()
  "A formula is cut into the model's tokens."
  (tuned-pure-model--assert-source 'tuned-markdown-math)
  (random "markdown-math-tokens")
  (let ((pieces ["\\" "sum" "a" "Z" "1" "{" "}" "^" "_" " " "\n" "\t" "数"])
        cases expected)
    (dotimes (_ 600)
      (let (parts)
        (dotimes (_ (1+ (random 10)))
          (push (aref pieces (random (length pieces))) parts))
        (let ((text (apply #'concat parts)))
          (push (string-replace "\n" "~" text) cases)
          (push (concat "=" (mapconcat (lambda (token)
                                         (number-to-string (- (cdr token) (car token))))
                                       (tuned-markdown-math--tokens text) ","))
                expected))))
    (tuned-pure-model--compare "mathtokens" cases expected)))

(ert-deftest tuned-pure-model-markdown-math-cells ()
  "A `cases' body is cut into the model's cells."
  (tuned-pure-model--assert-source 'tuned-markdown-math)
  (random "markdown-math-cells")
  (let ((pieces ["{" "}" "&" "\\\\" "a" "b"])
        cases expected)
    (dotimes (_ 600)
      (let (tokens)
        (dotimes (_ (1+ (random 12)))
          (push (aref pieces (random (length pieces))) tokens))
        (push (string-join tokens " ") cases)
        (let ((cells (tuned-markdown-math--cut tokens)))
          (push (concat "=" (string-join
                             (cons (number-to-string (length (car cells)))
                                   (mapcar (lambda (cell)
                                             (format "%s%d" (car cell)
                                                     (length (cdr cell))))
                                           (cdr cells)))
                             ";"))
                expected))))
    (tuned-pure-model--compare "mathcells" cases expected)))

(ert-deftest tuned-pure-model-markdown-math-root ()
  "The radicand under the bar is the model's."
  (tuned-pure-model--assert-source 'tuned-markdown-math)
  (random "markdown-math-root")
  (let ((pieces ["{" "}" " " "\t" "\n" "a" "\\pi"])
        cases expected)
    (dotimes (_ 600)
      (let (parts)
        (dotimes (_ (1+ (random 8)))
          (push (aref pieces (random (length pieces))) parts))
        (let* ((text (apply #'concat parts))
               (inside (tuned-markdown-math--radicand text)))
          (push (string-replace "\n" "~" text) cases)
          (push (if inside (concat "=+" (string-replace "\n" "~" inside)) "=-")
                expected))))
    (tuned-pure-model--compare "mathroot" cases expected)))

(ert-deftest tuned-pure-model-markdown-math-column ()
  "Two scripts share a column where the model says they may."
  (tuned-pure-model--assert-source 'tuned-markdown-math)
  (random "markdown-math-column")
  (let (cases expected)
    (dotimes (_ 600)
      (let* ((body (apply #'string
                          (cl-loop repeat (1+ (random 10))
                                   collect (aref "ab " (random 3)))))
             (from (random (1+ (length body))))
             (to (+ from (random (1+ (- (length body) from)))))
             (depth (random 3))
             (at from)
             edits words)
        (while (and (< at to) (zerop (random 2)))
          ;; A token is never empty, nor is an edit of the walk.
          (let* ((start (+ at (random (- to at))))
                 (end (+ start 1 (random (- to start))))
                 (kind (random 4))
                 (inside (random 4)))
            (push (list start end
                        (pcase kind (0 "") (1 (list 'stack "a" "b")) (2 "x") (_ "yz"))
                        (make-list inside 1))
                  edits)
            (push (format "%d.%d.%s.%d" start end
                          (pcase kind (0 "_") (1 "*") (2 "x") (_ "yz"))
                          inside)
                  words)
            (setq at end)))
        (push (format "%s|%d|%d|%d|%s" body from to depth
                      (string-join (reverse words) ","))
              cases)
        (let* ((tuned-markdown-math--body body)
               (shown (tuned-markdown-math--column from to edits
                                                   (make-list depth 1))))
          (push (if shown (concat "=+" shown) "=-") expected))))
    (tuned-pure-model--compare "mathcolumn" cases expected)))

(ert-deftest tuned-pure-model-markdown-math-width ()
  "Images are as wide as the model makes them."
  (tuned-pure-model--assert-source 'tuned-markdown-math)
  (random "markdown-math-width")
  (let ((pieces ["a" "1" "=" "-" "∞" "π" "数"])
        cases expected)
    (dotimes (_ 600)
      (let ((size (random 60))
            (sub (apply #'concat (cl-loop repeat (1+ (random 5))
                                          collect (aref pieces (random 7)))))
            (sup (apply #'concat (cl-loop repeat (1+ (random 5))
                                          collect (aref pieces (random 7))))))
        (push (format "%d|%s|%s" size sub sup) cases)
        (push (format "=%d,%d" (tuned-markdown-math--stack-width size sub sup)
                      (tuned-markdown-math--root-width size sub))
              expected)))
    (tuned-pure-model--compare "mathwidth" cases expected)))

(ert-deftest tuned-pure-model-markdown-math-vector ()
  "The arrow of a vector sits where the model puts it."
  (tuned-pure-model--assert-source 'tuned-markdown-math)
  (let (cases expected)
    (dotimes (line 200)
      (push (number-to-string line) cases)
      (push (concat "=" (mapconcat #'number-to-string
                                   (tuned-markdown-math--vector-geometry line) ","))
            expected))
    (tuned-pure-model--compare "mathvector" cases expected)))

(defconst tuned-pure-model--org-lines
  ["#+begin_src markdown" "#+BEGIN_SRC md" "#+begin_src python" "#+begin_example"
   "#+end_src" "#+END_EXAMPLE" "  #+end_src" "text $x$" "" "#+begin_srcmarkdown"
   "#+begin_ src markdown" "\t#+begin_src\tmarkdown -n" "#+begin_src markdownx"
   "#+begin_quote" "#+end_" "# not a block" "#+title: x"]
  "Org lines for the block model, written as an author might.")

(ert-deftest tuned-pure-model-markdown-math-org-kind ()
  "Each Org line is the same kind of block line as in the model."
  (tuned-pure-model--assert-source 'tuned-markdown-math)
  (let (cases expected)
    (seq-doseq (line tuned-pure-model--org-lines)
      (unless (string-empty-p line)
        (push line cases)
        (push (concat "=" (pcase (tuned-markdown-math--org-kind line)
                            ('markdown "m") ('other "o") ('close "c") (_ "p")))
              expected)))
    (tuned-pure-model--compare "orgkind" cases expected)))

(ert-deftest tuned-pure-model-markdown-math-org-marks ()
  "Formulas are read on the lines of markdown blocks the model marks."
  (tuned-pure-model--assert-source 'tuned-markdown-math)
  (random "markdown-math-org")
  (let ((pieces tuned-pure-model--org-lines)
        cases expected)
    (dotimes (_ 600)
      (let ((lines (cl-loop repeat (1+ (random 8))
                            collect (aref pieces (random (length pieces))))))
        (unless (string-empty-p (string-join lines "|"))
          (push (string-join lines "|") cases)
          (push (concat "="
                        (mapconcat (lambda (b) (if b "1" "0"))
                                   (tuned-markdown-math--org-marks nil lines) "")
                        ";"
                        (if (seq-reduce #'tuned-markdown-math--org-step lines nil)
                            "1" "0"))
                expected))))
    (tuned-pure-model--compare "orgmarks" cases expected)))

(ert-deftest tuned-pure-model-markdown-math-aligned ()
  "The columns of `aligned' are laid out as in the model."
  (tuned-pure-model--assert-source 'tuned-markdown-math)
  (random "markdown-math-aligned")
  (let (cases expected)
    (dotimes (_ 600)
      (let* ((rows (cl-loop repeat (1+ (random 5))
                            collect (cl-loop repeat (1+ (random 5))
                                             collect (* 5 (random 12)))))
             (layout (tuned-markdown-math--aligned-layout rows #'identity))
             (starts (car layout))
             (widths (cdr layout))
             (nums (lambda (xs) (mapconcat #'number-to-string xs ","))))
        (push (mapconcat nums rows ";") cases)
        (push (concat "=" (funcall nums starts) "|" (funcall nums widths) "|"
                      (mapconcat
                       (lambda (row)
                         (let ((j -1))
                           (funcall nums
                                    (mapcar (lambda (w)
                                              (setq j (1+ j))
                                              (tuned-markdown-math--cell-x
                                               j (nth j starts) (nth j widths) w))
                                            row))))
                       rows ";"))
              expected)))
    (tuned-pure-model--compare "mathaligned" cases expected)))

(ert-deftest tuned-pure-model-markdown-math-group ()
  "A braced group ends where the model says."
  (tuned-pure-model--assert-source 'tuned-markdown-math)
  (random "markdown-math-group")
  (let ((pieces ["{" "{" "}" "}" "a" "_"])
        cases expected)
    (dotimes (_ 600)
      (let ((tokens (cl-loop repeat (1+ (random 12))
                             collect (aref pieces (random (length pieces))))))
        (push (string-join tokens " ") cases)
        (let ((n (tuned-markdown-math--group-end 0 tokens)))
          (push (concat "=" (if n (number-to-string n) "-")) expected))))
    (tuned-pure-model--compare "mathgroup" cases expected)))

(ert-deftest tuned-pure-model-markdown-math-underbrace ()
  "The picture of an underbrace is laid out as in the model."
  (tuned-pure-model--assert-source 'tuned-markdown-math)
  (random "markdown-math-underbrace")
  (let (cases expected)
    (dotimes (_ 600)
      (let ((line (random 60)) (column (random 30))
            (body (random 800)) (label (random 800)))
        (push (format "%d %d %d %d" line column body label) cases)
        (push (concat "=" (mapconcat #'number-to-string
                                     (tuned-markdown-math--under-geometry
                                      line column body label)
                                     ","))
              expected)))
    (tuned-pure-model--compare "mathunder" cases expected)))

(ert-deftest tuned-pure-model-markdown-math-arrows ()
  "Each arrow command shows the glyph the model lists."
  (tuned-pure-model--assert-source 'tuned-markdown-math)
  (tuned-pure-model--compare
   "matharrow"
   (mapcar #'car tuned-markdown-math--arrows)
   (mapcar (lambda (arrow) (concat "=" (cdr arrow))) tuned-markdown-math--arrows)))

(ert-deftest tuned-pure-model-lean-doc-table ()
  "The table Lean writes explains the basics, and their examples compile."
  (tuned-pure-model--require-lake)
  (let* ((directory (file-name-as-directory (make-temp-file "tuned-doc" t)))
         (table (expand-file-name "table.jsonl" directory)))
    (unwind-protect
        (let ((default-directory tuned-pure-model--lean-dir))
          (should (zerop (call-process "lake" nil nil nil "env" "lean" "--run"
                                       tuned-lean-doc--script table)))
          (let* ((tuned-lean-doc--tables (make-hash-table :test #'equal))
                 (rows (car (tuned-lean-doc--read table)))
                 (blocks 0))
            (dolist (token '(":=" ":" "=>" "|" "def" "theorem" "example"
                             "structure" "inductive" "class" "instance" "where"
                             "fun" "→" "import" "#check"
                             "⊢" "|-" "at" "with" "then" "else" "in" ".."
                             "attribute"))
              (should (equal (car (car (tuned-lean-doc--entries rows token "term")))
                             "basic")))
            ;; `K' on the turnstile finds it, in its two spellings.
            (pcase-let ((`(,_ ,tokens ,longest) (tuned-lean-doc--read table)))
              (dolist (case '(("simp at h ⊢" 10 "⊢") ("simp at h |-" 10 "|-")))
                (let ((span (tuned-lean-doc--token-at
                             tokens longest (car case) (nth 1 case))))
                  (should span)
                  (should (equal (substring (car case) (car span) (cdr span))
                                 (nth 2 case))))))
            (dolist (token '("Nat" "Int" "String" "List" "Array" "Option" "Bool"
                             "Unit" "And" "Or" "Not" "Iff" "Exists" "Prod"
                             "Prop" "Type" "List.range" "List.map" "Nat.succ"))
              (should (tuned-lean-doc--entries rows token "term")))
            (dolist (row rows)
              (when (equal (car row) "basic")
                (let ((start 0))
                  (while (string-match "```lean\n\\(\\(?:.\\|\n\\)*?\\)\n```"
                                       (nth 3 row) start)
                    (setq start (match-end 0)
                          blocks (1+ blocks))
                    (let ((source (expand-file-name
                                   (format "b%d.lean" blocks) directory))
                          (code (match-string 1 (nth 3 row))))
                      (write-region (concat code "\n") nil source)
                      (with-temp-buffer
                        (unless (zerop (call-process "lake" nil t nil
                                                     "env" "lean" source))
                          (ert-fail (format "%s: %s" (nth 1 row)
                                            (buffer-string))))))))))
            (should (> blocks 24))))
      (delete-directory directory t))))

(provide 'tuned-pure-model-tests)
;;; tuned-pure-model-tests.el ends here
