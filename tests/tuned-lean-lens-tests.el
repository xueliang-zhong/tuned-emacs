;;; tuned-lean-lens-tests.el --- tests for F8 in Lean files -*- lexical-binding: t; -*-

;; Run: emacs -Q --batch -L lisp -L tests -l tests/tuned-lean-lens-tests.el -f ert-run-tests-batch-and-exit
;;
;; The Lean process is replaced, except in the last test, which needs a
;; toolchain and is skipped without one.

;;; Code:

(setq load-prefer-newer t)

(require 'ert)
(require 'json)
(require 'cl-lib)
(require 'tuned-lean)
(require 'tuned-lean-lens)
(require 'tuned-spinner)
(require 'tuned-lean-doc)

(defconst tuned-lean-lens-tests--table
  (concat
   "[\"m\",1,1,8,1,15,\"twice 1\",\"1 + 1\"]\n"
   "[\"m\",0,1,8,1,15,\"1 + 1\",\"binop% HAdd.hAdd 1 1\"]\n"
   "[\"m\",1,1,16,1,21,\"a + b\",\"binop% HAdd.hAdd a b\"]\n"
   "[\"m\",1,1,22,1,28,\"`($e)\",\"Bind.bind x\"]\n"
   "[\"t\",\"Lean.Parser.Term.byTactic\",2,14,4,7,\"\\n⊢ P\",\"no goals\"]\n"
   "[\"t\",\"null\",3,2,3,9,\"\\n⊢ P\",\"no goals\"]\n"
   "[\"t\",\"Lean.Parser.Tactic.intro\",3,2,3,9,\"\\n⊢ P\",\"\\nh : A\\n⊢ P\"]\n"
   "[\"t\",\"Lean.Parser.Tactic.exact\",4,2,4,7,\"\\nh : A\\n⊢ P\",\"no goals\"]\n"
   "[\"end\"]\n")
  "A table as the export program writes it.")

(defconst tuned-lean-lens-tests--source
  "def x := twice 1\ntheorem p := by\n  intro h\n  exact h\n"
  "The text the table is of.")

(defmacro tuned-lean-lens-tests--with (runs &rest body)
  "Run BODY in a Lean file; each Lean run is pushed on RUNS instead."
  (declare (indent 1))
  `(let* ((directory (file-name-as-directory (make-temp-file "lens" t)))
          (file (expand-file-name "a.lean" directory))
          (tuned-lean-doc-hover nil)
          (tuned-lean-doc-prefetch nil)
          ,runs)
     (write-region tuned-lean-lens-tests--source nil file nil 'silent)
     (unwind-protect
         (cl-letf (((symbol-function 'tuned-async-run)
                    (lambda (&rest args) (push args ,runs) nil))
                   ((symbol-function 'tuned-async-finally) #'ignore)
                   ((symbol-function 'tuned-lean-lens--program) #'identity))
           (save-window-excursion
             (delete-other-windows)
             (switch-to-buffer (find-file-noselect file))
             ,@body))
       (tuned-lean-lens-close)
       (when-let* ((buffer (find-buffer-visiting file)))
         (with-current-buffer buffer (set-buffer-modified-p nil))
         (kill-buffer buffer))
       (delete-directory directory t))))

(defun tuned-lean-lens-tests--finish (run &optional table code)
  "End RUN, writing TABLE to its output file, with exit CODE."
  ;; Lean writes UTF-8 whatever the system's own encoding is; Emacs would ask
  ;; for one on Windows, and nobody answers in a batch run.
  (let ((coding-system-for-write 'utf-8-unix))
    (write-region (or table tuned-lean-lens-tests--table) nil
                  (car (last (plist-get run :command))) nil 'silent))
  (funcall (plist-get run :on-done) "boom" (or code 0)))

(defun tuned-lean-lens-tests--at (line column)
  "Move to LINE and COLUMN, run the hook and return the window's text."
  (goto-char (point-min))
  (forward-line (1- line))
  (move-to-column column)
  (tuned-lean-lens--follow)
  (with-current-buffer tuned-lean-lens--buffer (buffer-string)))

(ert-deftest tuned-lean-lens-f8-is-bound-in-lean-files ()
  (should (eq (keymap-lookup tuned-lean-mode-map "<f8>") #'tuned-lean-lens))
  (should (eq (keymap-lookup tuned-lean-lens-mode-map "<f8>")
              #'tuned-lean-lens-close)))

(ert-deftest tuned-lean-lens-escape-does-not-close-the-window ()
  "Only q and F8 close the window; ESC is too easy to press by accident."
  (should (eq (keymap-lookup tuned-lean-lens-mode-map "q")
              #'tuned-lean-lens-close))
  (should (eq (keymap-lookup tuned-lean-lens-mode-map "<f8>")
              #'tuned-lean-lens-close))
  (should-not (keymap-lookup tuned-lean-lens-mode-map "<escape>")))

(ert-deftest tuned-lean-lens-incomplete-table-is-refused ()
  (should-not (tuned-lean-lens--parse
               (string-remove-suffix "[\"end\"]\n"
                                     tuned-lean-lens-tests--table))))

(ert-deftest tuned-lean-lens-opens-follows-and-closes ()
  (tuned-lean-lens-tests--with runs
    (tuned-lean-lens)
    (should (= (length (window-list)) 2))
    (should (= (length runs) 1))
    (tuned-lean-lens-tests--finish (car runs))
    (let ((text (tuned-lean-lens-tests--at 1 10)))
      (should (string-match-p "twice 1\n→ 1 \\+ 1\n→ binop%" text)))
    ;; A plain operator and a quotation say nothing of their own.
    (should-not (string-match-p "Bind\\|HAdd\\.hAdd a b"
                                (tuned-lean-lens-tests--at 1 18)))
    (let ((text (tuned-lean-lens-tests--at 3 4)))
      (should (string-match-p "Goals before (line 3)" text))
      (should (string-match-p "Goals after\n  h : A\n" text)))
    (tuned-lean-lens)
    (should (= (length (window-list)) 1))
    (should-not (get-buffer tuned-lean-lens--buffer))))

(ert-deftest tuned-lean-lens-a-finished-proof-shows-only-what-it-proves ()
  "On the line of the statement the whole `by' is no step to compare."
  (tuned-lean-lens-tests--with runs
    (tuned-lean-lens)
    (tuned-lean-lens-tests--finish (car runs))
    (let ((text (tuned-lean-lens-tests--at 2 0)))
      (should (string-match-p "To prove (line 2)\n  ⊢ P" text))
      (should-not (string-match-p "Goals after\\|no goals\\|Expansion" text)))
    ;; A macro elsewhere on the line is not what the cursor is on.
    (should-not (string-match-p "Expansion" (tuned-lean-lens-tests--at 1 0)))))

(ert-deftest tuned-lean-lens-sections-have-their-own-backgrounds ()
  "Before and after are told apart, and a new line from the rest."
  (tuned-lean-lens-tests--with runs
    (tuned-lean-lens)
    (tuned-lean-lens-tests--finish (car runs))
    (tuned-lean-lens-tests--at 3 4)
    (with-current-buffer tuned-lean-lens--buffer
      (let ((faces (lambda (text)
                     (goto-char (point-min))
                     (search-forward text)
                     (ensure-list (get-text-property (1- (point)) 'face)))))
        (should (memq 'tuned-lean-lens-before (funcall faces "Goals before")))
        (should (memq 'tuned-lean-lens-after (funcall faces "Goals after")))
        (let ((new (funcall faces "h : A")))
          ;; The mark of a new line comes over that of its section.
          (should (< (seq-position new 'tuned-lean-lens-new)
                     (seq-position new 'tuned-lean-lens-after))))))
    (cl-letf (((symbol-function 'face-background)
               (lambda (&rest _) "#23233a")))
      (tuned-lean-lens--paint))
    (let ((colors (mapcar (lambda (face) (face-attribute face :background))
                          '(tuned-lean-lens-before tuned-lean-lens-after
                                                   tuned-lean-lens-new))))
      (should (= 3 (length (delete-dups (copy-sequence colors)))))
      (should-not (member "#23233a" colors))
      ;; The line on top has the color of the goals after.
      (should (equal (face-attribute 'tuned-lean-lens-line :background)
                     (face-attribute 'tuned-lean-lens-after :background))))))

(ert-deftest tuned-lean-lens-says-what-a-declaration-lacks ()
  "A proved one needs no line at the top; a hole and an edit do."
  (tuned-lean-lens-tests--with runs
    (tuned-lean-lens)
    (tuned-lean-lens-tests--finish
     (car runs)
     (concat "[\"d\",\"p\",1,2,0,3,9,[\"propext\"]]\n"
             "[\"d\",\"q\",1,4,0,4,9,[\"sorryAx\"]]\n[\"end\"]\n"))
    (should-not (string-match-p "proved\\|✓" (tuned-lean-lens-tests--at 3 4)))
    (should (string-match-p "✗ q is not proved: it rests on sorry"
                            (tuned-lean-lens-tests--at 4 4)))
    ;; A change before its end leaves it unchecked.
    (goto-char (point-min))
    (end-of-line)
    (insert " x")
    (should (string-match-p "save to check p"
                            (tuned-lean-lens-tests--at 3 4)))))

(ert-deftest tuned-lean-lens-announces-the-end-of-a-proof ()
  "After the tactic that ends a theorem, not after one that ends a branch."
  (tuned-lean-lens-tests--with runs
    (tuned-lean-lens)
    (tuned-lean-lens-tests--finish
     (car runs)
     (concat "[\"t\",\"Lean.Parser.Term.byTactic\",2,14,4,7,\"⊢ P\",\"no goals\"]\n"
             "[\"t\",\"T.a\",3,2,3,9,\"⊢ A\",\"no goals\"]\n"
             "[\"t\",\"T.b\",4,2,4,7,\"⊢ B\",\"no goals\"]\n"
             "[\"d\",\"A.B.p\",1,2,0,4,7,[]]\n[\"end\"]\n"))
    (should-not (string-match-p "Proof complete"
                                (tuned-lean-lens-tests--at 3 4)))
    ;; On the statement the `by' ends where the proof does, and is no step.
    (should-not (string-match-p "Proof complete"
                                (tuned-lean-lens-tests--at 2 0)))
    (should (string-match-p "no goals\n\n✓ Proof complete: p\n"
                            (tuned-lean-lens-tests--at 4 4)))))

(ert-deftest tuned-lean-lens-shows-the-line-it-speaks-of ()
  "On top, without its indentation and with the tactic marked."
  (tuned-lean-lens-tests--with runs
    (tuned-lean-lens)
    (tuned-lean-lens-tests--finish (car runs))
    (tuned-lean-lens-tests--at 4 4)
    (with-current-buffer tuned-lean-lens--buffer
      (goto-char (point-min))
      (should (looking-at-p "4  exact h\n"))
      (search-forward "exact")
      (should (memq 'tuned-lean-lens-tactic
                    (ensure-list (get-text-property (match-beginning 0)
                                                    'face))))
      (should-not (memq 'tuned-lean-lens-tactic
                        (ensure-list (get-text-property (point-min) 'face)))))))

(ert-deftest tuned-lean-lens-says-what-the-declaration-says ()
  "Among the hypotheses of a theorem, where there is no tactic: its statement."
  (tuned-lean-lens-tests--with runs
    (tuned-lean-lens)
    (tuned-lean-lens-tests--finish
     (car runs)
     (concat "[\"t\",\"T.a\",3,2,3,9,\"⊢ A\",\"no goals\"]\n"
             "[\"d\",\"A.p\",1,1,0,4,9,[],\"n : Nat\\nh : 0 < n\\n⊢ n ≠ 0\"]\n"
             ;; Lean's own parts of a type come as wide, with longer names.
             "[\"d\",\"A.p.aux\",0,1,0,4,9,[],\"⊢ False\"]\n"
             "[\"end\"]\n"))
    ;; Line 2 has no tactic: the statement, hypotheses before the claim.
    (let ((text (tuned-lean-lens-tests--at 2 3)))
      (should (string-match-p
               "To prove (line 2)\n  n : Nat\n  h : 0 < n\n  ⊢ n ≠ 0" text))
      (should-not (string-match-p "No tactic or macro" text)))
    ;; On a tactic it is the tactic that is shown.
    (should-not (string-match-p "To prove (line 2)"
                                (tuned-lean-lens-tests--at 3 4)))
    ;; An edit above it takes the statement back.
    (goto-char (point-min))
    (insert "x")
    (should-not (string-match-p "To prove (line 2)"
                                (tuned-lean-lens-tests--at 2 3)))))

(ert-deftest tuned-lean-lens-statement-has-its-line-and-its-name ()
  "The line on top, as for a tactic; `To prove' for a theorem, else `Signature'."
  (tuned-lean-lens-tests--with runs
    (tuned-lean-lens)
    (tuned-lean-lens-tests--finish
     (car runs)
     (concat "[\"d\",\"A.p\",1,1,0,4,9,[],\"n : Nat\\n⊢ n = n\"]\n"
             "[\"d\",\"A.f\",0,5,0,5,9,[],\"n : Nat\\n⊢ Nat\"]\n"
             "[\"end\"]\n"))
    (let ((text (tuned-lean-lens-tests--at 2 3)))
      (should (string-match-p "\\`2  theorem p" (substring-no-properties text)))
      (should (string-match-p "To prove (line 2)" text)))
    (let ((text (tuned-lean-lens-tests--at 5 3)))
      (should (string-match-p "Signature (line 5)" text))
      (should-not (string-match-p "To prove" text)))))

(ert-deftest tuned-lean-lens-shows-what-simp-used ()
  "The lemmas Lean suggests go with the tactic that begins there."
  (tuned-lean-lens-tests--with runs
    (tuned-lean-lens)
    (tuned-lean-lens-tests--finish
     (car runs)
     (concat "[\"t\",\"T.simp\",3,2,3,9,\"⊢ A\",\"⊢ B\"]\n"
             "[\"t\",\"T.exact\",4,2,4,7,\"⊢ B\",\"⊢ C\"]\n"
             "[\"s\",3,2,3,6,\"simp only [foo, h, ↓reduceIte]\"]\n"
             "[\"s\",4,2,4,8,\"exact bar\"]\n"
             "[\"end\"]\n"))
    (let ((text (tuned-lean-lens-tests--at 3 4)))
      (should (string-match-p "Simp used\n  simp only \\[foo, h, ↓reduceIte\\]" text)))
    (let ((text (tuned-lean-lens-tests--at 4 4)))
      (should (string-match-p "Suggestion\n  exact bar" text))
      (should-not (string-match-p "simp only" text)))))

(ert-deftest tuned-lean-lens-simp-used-comes-before-goals-after ()
  "What simp used sits between the goals before and after, as rw's steps do."
  (tuned-lean-lens-tests--with runs
    (tuned-lean-lens)
    (tuned-lean-lens-tests--finish
     (car runs)
     (concat "[\"t\",\"T.simp\",3,2,3,9,\"⊢ A\",\"⊢ B\"]\n"
             "[\"s\",3,2,3,6,\"simp only [foo]\"]\n"
             "[\"end\"]\n"))
    (should (string-match-p
             "Goals before[^z-a]*\n\nSimp used\n  simp only \\[foo\\]\n\nGoals after\n  ⊢ B"
             (tuned-lean-lens-tests--at 3 4)))))

(ert-deftest tuned-lean-lens-shows-what-omega-did ()
  "An omega shows its atoms, the facts it used and the impossible sum."
  (tuned-lean-lens-tests--with runs
    (tuned-lean-lens)
    (tuned-lean-lens-tests--finish
     (car runs)
     (concat "[\"t\",\"T.omega\",3,2,3,7,\"⊢ A\",\"no goals\"]\n"
             (json-encode
              (list "s" 3 2 3 7
                      (concat
                       "[omega] analyzing 3 hypotheses:\n    [Nat, n + 2 ≤ 5, ¬n < 4]\n"
                       "[omega] Adding proof of 3 + -1 * x1 ≥ 0\n"
                       "[omega] Adding proof of -3 + 1 * x1 ≥ 0\n"
                       "[omega] Extracted linear arithmetic problem:\n"
                       "    Atoms: [↑n]\n    impossible\n"
                       "[omega] Justification:\n"
                       "    [1] ∈ ∅: combination of:\n"
                       "    • [1] ∈ (-∞, 3]: assumption 0\n"
                       "    • [1] ∈ [3, ∞): assumption 1\n"
                       "[omega] omega found a contradiction, proving False")))
             "\n[\"end\"]\n"))
    (let ((text (tuned-lean-lens-tests--at 3 4)))
      (should (string-match-p
               (concat "Omega\n  Atoms  ↑n\n"
                       "  \\(?:❶\\|(1)\\) -↑n \\+ 3 ≥ 0\n"
                       "  \\(?:❷\\|(2)\\) ↑n - 3 ≥ 0\n"
                       "  Impossible:\n    ↑n ∈ ∅: combination of:\n")
               text))
      (should (string-match-p "↑n ∈ \\[3, ∞): fact \\(?:❷\\|(2)\\)" text)))))

(ert-deftest tuned-lean-lens-omega-reads-lines-lean-broke ()
  "Long atoms and long cases that Lean breaks over lines are read whole."
  (let ((text (tuned-lean-lens--omega-text-of
               (string-join
                '("[omega] analyzing 1 hypotheses:"
                  "[omega] Adding proof of -1 + 1 * x1 + -1 * x2 ≥ 0"
                  "[omega] Case splitting on p ∧"
                  "      q ∨ r"
                  "[omega] ✅️ Assuming fact:"
                  "      p ∧"
                  "        q"
                  "  [omega] Extracted linear arithmetic problem:"
                  "      Atoms: [↑b.capacity,"
                  "        if ↑b.total ≤ ↑b.capacity then ↑b.total else ↑b.capacity]"
                  "      impossible"
                  "  [omega] Justification:"
                  "      [1, -1] ∈ ∅: assumption 0")
                "\n"))))
    ;; Each case says what it assumes, whole.
    (should (string-match-p "^case p ∧ q\n" text))
    ;; Atoms too long for every line stand for x1, x2.
    (should (string-match-p "x1 = ↑b.capacity\n *x2 = if " text))
    (should (string-match-p "\\(?:❶\\|(1)\\) x1 - x2 - 1 ≥ 0" text))
    (should (string-match-p "x1 - x2 ∈ ∅" text))))

(ert-deftest tuned-lean-lens-shows-what-rw-did ()
  "A rewrite shows each rule and the goals after it, inside the tactic."
  (tuned-lean-lens-tests--with runs
    (tuned-lean-lens)
    (tuned-lean-lens-tests--finish
     (car runs)
     (concat "[\"t\",\"T.rw\",3,2,3,20,\"⊢ A\",\"⊢ C\"]\n"
             "[\"r\",3,6,3,7,\"h1\",\"⊢ B\"]\n"
             "[\"r\",3,10,3,18,\"h2\",\"no goals\"]\n"
             "[\"r\",4,2,4,4,\"elsewhere\",\"⊢ Z\"]\n"
             "[\"end\"]\n"))
    (let ((text (tuned-lean-lens-tests--at 3 4)))
      (should (string-match-p
               "Rewrite steps\n  rewrite \\(?:❶\\|(1)\\) h1\n  ⊢ B\n\n  rewrite \\(?:❷\\|(2)\\) h2\n  no goals"
               text))
      (should-not (string-match-p "elsewhere" text)))
    ;; A tactic that holds no step of the table shows none.
    (should-not (string-match-p "Rewrite steps"
                                (tuned-lean-lens-tests--at 4 4)))))

(ert-deftest tuned-lean-lens-rw-steps-skip-unchanged-lines ()
  "A rewrite step shows only the lines the step before lacks."
  (tuned-lean-lens-tests--with runs
    (tuned-lean-lens)
    (tuned-lean-lens-tests--finish
     (car runs)
     (concat "[\"t\",\"T.rw\",3,2,3,20,\"n : Nat\\nh : n = 1\\n⊢ n = 2\",\"no goals\"]\n"
             "[\"r\",3,6,3,7,\"h\",\"n : Nat\\nh : n = 1\\n⊢ 1 = 2\"]\n"
             "[\"end\"]\n"))
    (let ((text (tuned-lean-lens-tests--at 3 4)))
      (should (string-match-p "Rewrite steps\n  rewrite \\(?:❶\\|(1)\\) h\n  ⊢ 1 = 2\n" text))
      (should-not (string-match-p "Rewrite steps\n  rewrite \\(?:❶\\|(1)\\) h\n  n : Nat" text)))))

(ert-deftest tuned-lean-lens-rw-steps-keep-whole-goal-and-blank-line ()
  "A goal over several lines is shown whole, and a blank line ends the steps."
  (tuned-lean-lens-tests--with runs
    (tuned-lean-lens)
    (tuned-lean-lens-tests--finish
     (car runs)
     (concat "[\"t\",\"T.rw\",3,2,3,20,\"n : Nat\\n⊢ f n =\\n      g n\",\"⊢ B\"]\n"
             "[\"r\",3,6,3,7,\"h\",\"n : Nat\\n⊢ f (n + 1) =\\n      g n\"]\n"
             "[\"end\"]\n"))
    (let ((text (tuned-lean-lens-tests--at 3 4)))
      (should (string-match-p
               "Rewrite steps\n  rewrite \\(?:❶\\|(1)\\) h\n  ⊢ f (n \\+ 1) =\n        g n\n\nGoals after"
               text)))))

(defun tuned-lean-lens-tests--hidden-text ()
  "Return the text of the window's buffer that is hidden."
  (with-current-buffer tuned-lean-lens--buffer
    (let ((position (point-min)) hidden)
      (while (< position (point-max))
        (let ((next (next-single-char-property-change position 'invisible)))
          (when (invisible-p position)
            (push (buffer-substring-no-properties position next) hidden))
          (setq position next)))
      (apply #'concat (nreverse hidden)))))

(ert-deftest tuned-lean-lens-tab-folds-a-section ()
  "TAB hides the content of the section at point and keeps its heading; it
stays so as the window is drawn again; S-TAB folds and opens all."
  (tuned-lean-lens-tests--with runs
    (tuned-lean-lens)
    (tuned-lean-lens-tests--finish (car runs))
    (tuned-lean-lens-tests--at 3 4)
    (with-current-buffer tuned-lean-lens--buffer
      ;; On the heading of the goals before.
      (goto-char (point-min))
      (search-forward "Goals before")
      (tuned-lean-lens-toggle)
      (should (equal tuned-lean-lens--folds '(before)))
      (should (string-match-p "⊢ P" (tuned-lean-lens-tests--hidden-text)))
      (should-not (string-match-p "Goals before"
                                  (tuned-lean-lens-tests--hidden-text)))
      ;; Point is on the heading, and TAB again opens it.
      (should (looking-at-p "Goals before"))
      (tuned-lean-lens-toggle)
      (should-not tuned-lean-lens--folds)
      (should (equal (tuned-lean-lens-tests--hidden-text) ""))
      (tuned-lean-lens-toggle)
      (should (equal tuned-lean-lens--folds '(before))))
    ;; Another tactic is drawn: the fold is still there.
    (tuned-lean-lens-tests--at 4 4)
    (with-current-buffer tuned-lean-lens--buffer
      (should (equal tuned-lean-lens--folds '(before)))
      ;; What is hidden now is the goals before the tactic of line 4.
      (should (string-match-p "h : A\n  ⊢ P" (tuned-lean-lens-tests--hidden-text)))
      ;; One is folded: S-TAB opens all; again, it folds all.
      (tuned-lean-lens-toggle-all)
      (should-not tuned-lean-lens--folds)
      (should (equal (tuned-lean-lens-tests--hidden-text) ""))
      (tuned-lean-lens-toggle-all)
      (should (equal (sort (copy-sequence tuned-lean-lens--folds) #'string<)
                     '(after before)))
      (tuned-lean-lens-toggle-all)
      (should-not tuned-lean-lens--folds)
      ;; The words on top are no section.
      (goto-char (point-min))
      (should-error (tuned-lean-lens-toggle) :type 'user-error))))

(ert-deftest tuned-lean-lens-folds-stay-by-what-a-section-says ()
  "A fold outlives the drawing again, and hides only what it was made for: the
goals after a tactic, not the goals to go on from above a blank line."
  (tuned-lean-lens-tests--with runs
    (tuned-lean-lens)
    (tuned-lean-lens-tests--finish
     (car runs)
     (concat "[\"t\",\"T.intro\",3,2,3,9,\"⊢ A\",\"h : A\\n⊢ B\"]\n"
             "[\"t\",\"T.exact\",4,2,4,7,\"h : A\\n⊢ B\",\"no goals\"]\n"
             "[\"end\"]\n"))
    (let ((kinds (lambda ()
                   (with-current-buffer tuned-lean-lens--buffer
                     (mapcar (lambda (s) (nth 2 s)) (tuned-lean-lens--sections)))))
          (hidden (lambda () (tuned-lean-lens-tests--hidden-text))))
      ;; On the tactic of line 3: the goals before and after.
      (tuned-lean-lens-tests--at 3 4)
      (should (equal (funcall kinds) '(before after)))
      ;; Fold the goals after.
      (with-current-buffer tuned-lean-lens--buffer
        (goto-char (point-min))
        (search-forward "Goals after")
        (tuned-lean-lens-toggle))
      (should (string-match-p "h : A" (funcall hidden)))
      ;; The next tactic is drawn: the goals after are still folded.
      (tuned-lean-lens-tests--at 4 4)
      (should (equal (funcall kinds) '(before after)))
      (should (string-match-p "no goals" (funcall hidden)))
      (should-not (string-match-p "⊢ B" (funcall hidden)))
      ;; Above a blank line, where to go on is of its own kind, and is not
      ;; hidden by it.
      (goto-char (point-max))
      (insert "\n  ")
      (tuned-lean-lens--follow)
      (should (memq 'next (funcall kinds)))
      (should-not (memq 'after (funcall kinds)))
      (should-not (string-match-p "no goals" (funcall hidden)))
      ;; No kind is spelled but as a role.
      (should-error (tuned-lean-lens--kind 'afterr "x")))))

(ert-deftest tuned-lean-lens-statement-and-by-are-one-kind ()
  "The statement and the `by' of its proof say the same and fold together."
  (tuned-lean-lens-tests--with runs
    (tuned-lean-lens)
    (tuned-lean-lens-tests--finish
     (car runs)
     (concat "[\"t\",\"Lean.Parser.Term.byTactic\",2,14,4,7,\"n : Nat\\n⊢ P\",\"no goals\"]\n"
             "[\"t\",\"T.exact\",4,2,4,7,\"n : Nat\\n⊢ P\",\"no goals\"]\n"
             "[\"d\",\"A.p\",1,1,0,4,9,[],\"n : Nat\\n⊢ P\"]\n"
             "[\"end\"]\n"))
    (let ((kinds (lambda ()
                   (with-current-buffer tuned-lean-lens--buffer
                     (mapcar (lambda (s) (nth 2 s)) (tuned-lean-lens--sections))))))
      ;; On the `by': what is to be proved.
      (tuned-lean-lens-tests--at 2 14)
      (should (equal (funcall kinds) '(prove)))
      ;; On the statement.
      (tuned-lean-lens-tests--at 2 3)
      (should (equal (funcall kinds) '(prove))))))

(ert-deftest tuned-lean-lens-section-at-point-is-brighter ()
  "The whole section the cursor is in is drawn in its brighter face."
  (tuned-lean-lens-tests--with runs
    (tuned-lean-lens)
    (tuned-lean-lens-tests--finish (car runs))
    (tuned-lean-lens-tests--at 3 4)
    (with-current-buffer tuned-lean-lens--buffer
      (let ((faces (lambda (text)
                     (goto-char (point-min))
                     (search-forward text)
                     (let (found)
                       (dolist (overlay (overlays-at (1- (point))))
                         (when (overlay-get overlay 'face)
                           (push (overlay-get overlay 'face) found)))
                       found))))
        ;; Nothing yet: point is on the line at the top, no section.
        (goto-char (point-min))
        (tuned-lean-lens--highlight)
        (should-not (funcall faces "Goals before"))
        ;; In the goals before, they and their heading are brighter.
        (goto-char (point-min))
        (search-forward "⊢ P")
        (tuned-lean-lens--highlight)
        (should (memq 'tuned-lean-lens-before-current
                      (funcall faces "Goals before")))
        (should (memq 'tuned-lean-lens-before-current (funcall faces "⊢ P")))
        ;; Not the goals after.
        (should-not (memq 'tuned-lean-lens-before-current
                          (funcall faces "Goals after")))
        ;; A new line in the section after has its own brighter face.
        (goto-char (point-min))
        (search-forward "h : A")
        (tuned-lean-lens--highlight)
        (should (memq 'tuned-lean-lens-new-current (funcall faces "h : A")))))))

(ert-deftest tuned-lean-lens-reads-the-hypotheses-of-goals ()
  (should (equal (tuned-lean-lens--hypotheses
                  "case h_1\nw w' : Win\nh : some {a := 1,\n    b := 2} = x\n⊢ w = w'")
                 '((("w" "w'") . "Win") (("h") . "some {a := 1, b := 2} = x"))))
  (should-not (tuned-lean-lens--hypotheses "⊢ a : b"))
  (should-not (tuned-lean-lens--hypotheses "")))

(ert-deftest tuned-lean-lens-says-what-a-hypothesis-is ()
  "A name that is no definition: its type from the goals, else the statement."
  (tuned-lean-lens-tests--with runs
    (tuned-lean-lens)
    (tuned-lean-lens-tests--finish
     (car runs)
     (concat "[\"t\",\"T.intro\",3,2,3,9,\"⊢ P\",\"h : A\\n⊢ P\"]\n"
             "[\"t\",\"T.exact\",4,2,4,7,\"h : A\\n⊢ P\",\"no goals\"]\n"
             "[\"d\",\"A.p\",1,1,0,4,9,[],\"h : Stmt\\n⊢ P\"]\n"
             "[\"end\"]\n"))
    (let ((local (lambda (line column)
                   (goto-char (point-min))
                   (forward-line (1- line))
                   (move-to-column column)
                   (let ((found (tuned-lean-lens-local-at-point)))
                     (and found (plist-get (nth 2 found) :signature))))))
      ;; `exact h': the goals before the tactic have it.
      (should (equal (funcall local 4 8) "h : A"))
      ;; `intro h': its goals have no hypothesis, the statement has.
      (should (equal (funcall local 3 8) "h : Stmt"))
      ;; A name nobody knows says nothing, and a keyword is no name here.
      (should-not (funcall local 2 12))
      ;; A change inside the declaration takes the statement back.
      (goto-char (point-min))
      (insert "x")
      (should-not (funcall local 3 9)))))

(ert-deftest tuned-lean-lens-k-looks-up-lean-documentation ()
  "K in the window asks for the documentation, in the directory of the file
the window speaks of."
  (tuned-lean-lens-tests--with runs
    (tuned-lean-lens)
    (tuned-lean-lens-tests--finish (car runs))
    (tuned-lean-lens-tests--at 3 4)
    (let ((source-directory default-directory)
          asked)
      (with-current-buffer tuned-lean-lens--buffer
        (should (eq (keymap-lookup tuned-lean-lens-mode-map "K")
                    #'tuned-lean-lens-lookup))
        (should (eq evil-lookup-func #'tuned-lean-lens-lookup))
        (setq default-directory "/")
        (cl-letf (((symbol-function 'tuned-lean-doc)
                   (lambda () (setq asked default-directory))))
          (tuned-lean-lens-lookup)))
      (should (equal asked source-directory)))))

(ert-deftest tuned-lean-lens-colors-as-the-source ()
  "Goals are colored as Lean, a new line marked beneath the colors, and long
lines wrap."
  (tuned-lean-lens-tests--with runs
    (tuned-lean-lens)
    (tuned-lean-lens-tests--finish
     (car runs)
     (concat "[\"t\",\"Lean.Parser.Tactic.intro\",3,2,3,9,\"\\n⊢ P\","
             "\"\\nn : Nat\\n⊢ P\"]\n[\"end\"]\n"))
    (tuned-lean-lens-tests--at 3 4)
    (with-current-buffer tuned-lean-lens--buffer
      (should-not truncate-lines)
      (goto-char (point-min))
      (search-forward "Nat")
      (let ((face (ensure-list (get-text-property (1- (point)) 'face))))
        (should (memq 'font-lock-type-face face))
        (should (memq 'tuned-lean-lens-new face))))))

(ert-deftest tuned-lean-lens-keeps-what-precedes-an-edit ()
  "Without a save: the goals above stay, those of a changed tactic go."
  (tuned-lean-lens-tests--with runs
    (tuned-lean-lens)
    (tuned-lean-lens-tests--finish (car runs))
    (goto-char (point-max))
    (insert "  ")
    (tuned-lean-lens--follow)
    (let ((text (with-current-buffer tuned-lean-lens--buffer (buffer-string))))
      (should (string-match-p "Edited since line 5" text))
      (should (string-match-p "Goals after line 4" text)))
    (goto-char (point-min))
    (forward-line 2)
    (end-of-line)
    (insert " k")
    (should (string-match-p "tactic has changed"
                            (tuned-lean-lens-tests--at 3 4)))
    (should (string-match-p "Changed since Lean read"
                            (tuned-lean-lens-tests--at 4 4)))
    (should (= (length runs) 1))
    (save-buffer)
    (should (= (length runs) 2))))

(ert-deftest tuned-lean-lens-new-line-starts-from-the-tactic-above ()
  "A line typed without a save pushes later tactics down; they are not read
from their old line numbers."
  (tuned-lean-lens-tests--with runs
    (tuned-lean-lens)
    (tuned-lean-lens-tests--finish (car runs))
    (goto-char (point-min))
    (forward-line 2)
    (end-of-line)
    (insert "\n  apply f")
    (tuned-lean-lens--follow)
    (let ((text (with-current-buffer tuned-lean-lens--buffer (buffer-string))))
      (should (string-match-p "Goals after line 3\n  h : A\n  ⊢ P" text))
      (should-not (string-match-p "no goals\|exact" text)))))

(ert-deftest tuned-lean-lens-reads-a-visited-file-on-its-own ()
  "In the background, once; F8 then finds the table; a save reads again."
  (tuned-lean-lens-tests--with runs
    (let ((tuned-lean-lens-auto t)
          (buffer (current-buffer)))
      (tuned-lean-lens-auto-read buffer)
      (should (= (length runs) 1))
      (should (= (length (window-list)) 1))
      (should-not (get-buffer tuned-lean-lens--buffer))
      ;; Once only.
      (tuned-lean-lens-auto-read buffer)
      (should (= (length runs) 1))
      (tuned-lean-lens-tests--finish (car runs))
      ;; F8 shows what is there, and reads nothing.
      (tuned-lean-lens)
      (should (= (length runs) 1))
      (should (string-match-p "Goals before" (tuned-lean-lens-tests--at 3 4)))
      ;; Closed, a save still reads it again, the option being on.
      (tuned-lean-lens)
      (should (= (length (window-list)) 1))
      (goto-char (point-max))
      (insert "\n")
      (save-buffer)
      (should (= (length runs) 2)))))

(ert-deftest tuned-lean-lens-option-off-reads-only-where-asked ()
  (tuned-lean-lens-tests--with runs
    (let ((tuned-lean-lens-auto nil))
      (tuned-lean-lens-auto-read (current-buffer))
      (should-not runs)
      (insert "x")
      (save-buffer)
      (should-not runs)
      (tuned-lean-lens)
      (should (= (length runs) 1))
      ;; Closed again, a save reads nothing more.
      (tuned-async-cancel 'tuned-lean-lens)
      (tuned-lean-lens)
      (insert "y")
      (save-buffer)
      (should (= (length runs) 1)))))

(ert-deftest tuned-lean-lens-has-the-loader-while-lean-reads ()
  "The mode line of the buffer shows the loader from the start of a read to
its end, a failed one included; a job of another kind keeps it going."
  (tuned-lean-lens-tests--with runs
    (let ((tuned-lean-lens-auto nil) (events nil) (tuned-lean--jobs nil))
      (cl-letf (((symbol-function 'tuned-spinner-mode-line-start)
                 (lambda (label &rest _) (push (list 'start label) events)))
                ((symbol-function 'tuned-spinner-mode-line-label)
                 (lambda (label) (push (list 'label label) events)))
                ((symbol-function 'tuned-spinner-mode-line-stop)
                 (lambda (&rest _) (push '(stop) events))))
        (tuned-lean-lens)
        (should (equal events '((start "Lean reading"))))
        ;; A second job of the buffer: still one loader.
        (tuned-lean--job-begin (current-buffer) 'table "Lean docs")
        (should (equal (car events) '(label "Lean docs")))
        (tuned-lean-lens-tests--finish (car runs))
        ;; The read is over, the table is still being written.
        (should-not (member '(stop) events))
        (tuned-lean--job-end (current-buffer) 'table)
        (should (equal (car events) '(stop)))
        (should-not tuned-lean--jobs)
        ;; A failed read ends it too.
        (tuned-lean-lens-close)
        (setq events nil
              tuned-lean-lens--state nil)
        (tuned-lean-lens)
        (should (equal events '((start "Lean reading"))))
        (tuned-lean-lens-tests--finish (car runs) "" 1)
        (should (equal (car events) '(stop)))))))

(ert-deftest tuned-lean-lens-window-moves-while-lean-reads ()
  "The loader is drawn on the top line of the window while a read goes on."
  (tuned-lean-lens-tests--with runs
    (let ((tuned-lean-lens-auto nil) (tuned-lean--jobs nil) also)
      (cl-letf (((symbol-function 'tuned-spinner-mode-line-start)
                 (lambda (_label &rest args) (setq also (plist-get args :also))))
                ((symbol-function 'tuned-spinner-mode-line-stop) #'ignore))
        (tuned-lean-lens)
        (should (eq also #'tuned-lean-lens--animate))
        (funcall also "[/]")
        (with-current-buffer tuned-lean-lens--buffer
          (should (string-match-p "\\[/\\] Lean is reading"
                                  (overlay-get tuned-lean-lens--frame 'display))))
        (funcall also "[-]")
        (with-current-buffer tuned-lean-lens--buffer
          (let ((text (overlay-get tuned-lean-lens--frame 'display)))
            (should (string-match-p "\\[-\\]" text))
            ;; The frame is drawn in the hue, on the green of the line.
            (should (plist-get (car (get-text-property 0 'face text))
                               :foreground))
            (should (memq 'tuned-lean-lens-line
                          (get-text-property 0 'face text)))
            (should (eq (overlay-get tuned-lean-lens--frame 'face)
                        'tuned-lean-lens-line))))
        ;; The read ends: the words go, and a late frame draws nothing.
        (tuned-lean-lens-tests--finish (car runs))
        (funcall also "[|]")
        (with-current-buffer tuned-lean-lens--buffer
          (should-not tuned-lean-lens--frame))
        (funcall also nil)))))

(ert-deftest tuned-lean-lens-says-why-lean-failed ()
  (tuned-lean-lens-tests--with runs
    (tuned-lean-lens)
    (tuned-lean-lens-tests--finish (car runs) "" 1)
    (should (string-match-p "could not read the file\nboom"
                            (tuned-lean-lens-tests--at 1 0)))))

(ert-deftest tuned-lean-lens-runs-only-where-asked ()
  "Another Lean file is not run until F8 is pressed in it."
  (tuned-lean-lens-tests--with runs
    (tuned-lean-lens)
    (let ((other (expand-file-name "b.lean" directory)))
      (write-region "#eval 1\n" nil other nil 'silent)
      (switch-to-buffer (find-file-noselect other))
      (unwind-protect
          (progn
            (tuned-lean-lens--follow)
            (should (string-match-p
                     "Press F8"
                     (with-current-buffer tuned-lean-lens--buffer
                       (buffer-string))))
            (should (= (length runs) 1))
            (tuned-lean-lens)
            (should (= (length runs) 2))
            (should (= (length (window-list)) 2)))
        (kill-buffer)))))

(ert-deftest tuned-lean-lens-window-goes-with-its-source ()
  (tuned-lean-lens-tests--with runs
    (tuned-lean-lens)
    (kill-buffer (current-buffer))
    (tuned-lean-lens--follow)
    (should-not (get-buffer tuned-lean-lens--buffer))))

(ert-deftest tuned-lean-lens-reads-a-real-file ()
  "The export program's table, end to end."
  (skip-unless (or (executable-find "lean")
                   (file-executable-p (expand-file-name "~/.elan/bin/lean"))))
  (let ((input (make-temp-file "lens" nil ".lean"))
        (output (make-temp-file "lens" nil ".jsonl"))
        (coding-system-for-write 'utf-8-unix))
    (unwind-protect
        (progn
          (write-region (concat "macro \"twice!\" e:term : term => `($e + $e)\n"
                                "def f (n : Nat) := twice! n\n"
                                "theorem t (p : Prop) (h : p) : p := by\n"
                                "  exact h\n"
                                "theorem u : 1 = 2 := by\n"
                                "  rfl\n"
                                "private theorem hole : 0 = 0 := by sorry\n"
                                "theorem leans : 0 = 0 := hole\n"
                                "namespace Ns\n"
                                "def helper (n : Nat) : Nat := n\n"
                                "theorem uses (n : Nat) (h : helper n = 0) : n = 0 := h\n"
                                "end Ns\n"
                                "theorem sm (a : Nat) : a + 0 = a := by\n"
                                "  simp\n"
                                "theorem rwsteps (a b : Nat) (h : a = b) : a = b := by\n"
                                "  rw [h]\n"
                                "theorem om (n : Nat) (h : n + 2 ≤ 5) : n < 4 := by\n"
                                "  omega\n")
                        nil input nil 'silent)
          (should (eql 0 (call-process
                          (tuned-lean-lens--program "lean") nil nil nil
                          "--run" tuned-lean-lens--script input output)))
          (let* ((table (tuned-lean-lens--read output))
                 (at (lambda (line col)
                       (substring-no-properties
                        (tuned-lean-lens--text table nil (cons line col)
                                               nil line)))))
            (should (string-match-p "twice! n\n→ n \\+ n\n" (funcall at 2 20)))
            (should (string-match-p "h : p\n  ⊢ p\n\nGoals after\n  no goals"
                                    (funcall at 4 4)))
            (should (string-match-p "tactic failed" (funcall at 6 3)))
            (should (string-match-p "✓ Proof complete: t" (funcall at 4 4)))
            (should (string-match-p "✗ u has errors" (funcall at 6 3)))
            (should (string-match-p "hole is not proved" (funcall at 7 0)))
            ;; The statement is printed as inside the namespace, short names.
            (let ((text (funcall at 11 3)))
              (should (string-match-p "To prove (line 11)" text))
              (should (string-match-p "h : helper n = 0" text))
              (should-not (string-match-p "Ns\\.helper" text)))
            ;; What the `simp' used, from Lean.
            (should (string-match-p "Simp used\n  simp only \\[[^]]*Nat.add_zero"
                                    (funcall at 14 3)))
            ;; What the `rw' did, from Lean's information tree.
            (should (string-match-p
                     "Rewrite steps\n  rewrite \\(?:❶\\|(1)\\) h\n  ⊢ b = b\n\nGoals after\n  no goals"
                     (funcall at 16 3)))
            ;; What the `omega' did, from Lean's trace.
            (should (string-match-p "Omega\n  Atoms  ↑n\n" (funcall at 18 3)))
            ;; A hole in a lemma it uses counts.
            (should (string-match-p "leans is not proved" (funcall at 8 0)))))
      (delete-file input)
      (delete-file output))))

(provide 'tuned-lean-lens-tests)
;;; tuned-lean-lens-tests.el ends here
