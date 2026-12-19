;;; tuned-markdown-math-tests.el --- tests for formulas in Markdown -*- lexical-binding: t; -*-

;; Run: emacs -Q --batch -L lisp -L tests -l tests/tuned-markdown-math-tests.el -f ert-run-tests-batch-and-exit
;;
;; `markdown-mode' is not needed: the minor mode is turned on in a plain
;; buffer, and a batch Emacs cannot raise text, so it shows the form of a
;; terminal.

;;; Code:

(require 'ert)
(require 'tuned-markdown-math)
(require 'org)

(defvar markdown-enable-math)

(defun tuned-markdown-math-tests--apply (body raise)
  "Return BODY with the edits of the renderer made in it."
  (dolist (edit (reverse (tuned-markdown-math--render body raise)) body)
    (setq body (concat (substring body 0 (nth 0 edit)) (nth 2 edit)
                       (substring body (nth 1 edit))))))

(ert-deftest tuned-markdown-math-reads-as-mathematics ()
  "Commands show their symbols, and unknown ones stay as written."
  (pcase-dolist (`(,source ,shown)
                 '(("\\operatorname{Fin} n \\to \\mathbb{N}" "Fin n → ℕ")
                   ("\\vert{}d^{-1}(b)\\vert{}" "|d⁻¹(b)|")
                   ("\\{j < i \\mid d(j) = b\\}" "{j < i | d(j) = b}")
                   ("\\frac{a+1}{2} + \\sqrt{x}" "(a+1)/2 + √x")
                   ("\\hat{x} \\unknown{y}" "x̂ \\unknown{y}")
                   ("\\vec{B}" "B")
                   ("\\sum_{k < b} c(k)" "∑_(k < b) c(k)")
                   ("x_i^2" "xᵢ²")
                   ("a \\Longrightarrow b \\longmapsto c" "a ⟹ b ⟼ c")
                   ("\\begin{matrix} 1 \\end{matrix}"
                    "\\begin{matrix} 1 \\end{matrix}")))
    (should (equal (tuned-markdown-math-tests--apply source nil) shown))))

(ert-deftest tuned-markdown-math-raises-and-lowers-scripts ()
  "Where text can be raised, a script keeps its characters and gets a level."
  (should (equal (tuned-markdown-math--render "a_{kb}" t)
                 '((1 2 "" nil) (2 3 "" (-1)) (3 4 "k" (-1)) (4 5 "b" (-1))
                   (5 6 "" (-1)))))
  (should (equal (tuned-markdown-math--render "a^2" t)
                 '((1 2 "" nil) (2 3 "2" (1))))))

(ert-deftest tuned-markdown-math-keeps-nested-scripts-apart ()
  "A script inside a script has both steps, not the inner one only."
  (should (equal (mapcar (lambda (edit) (nth 3 edit))
                         (seq-remove (lambda (edit) (equal (nth 2 edit) ""))
                                     (tuned-markdown-math--render "e^{-x^2}" t)))
                 '((1) (1) (1 1)))))

(ert-deftest tuned-markdown-math-stacks-both-scripts ()
  "A subscript and a superscript of one base share a column."
  (dolist (source '("\\sum_{b=0}^{R-1} x" "\\sum^{R-1}_{b=0} x"))
    (should (equal (seq-find (lambda (edit) (consp (nth 2 edit)))
                             (tuned-markdown-math--render source t))
                   (list 4 16 '(stack "b=0" "R-1") nil))))
  (should (equal (nth 2 (car (last (tuned-markdown-math--render "a_{\\alpha}^2" t))))
                 '(stack "α" "2")))
  ;; A nested script, or no way to raise text: side by side.
  (dolist (edits (list (tuned-markdown-math--render "a_{i_k}^2" t)
                       (tuned-markdown-math--render "a_i^2" nil)))
    (should-not (seq-some (lambda (edit) (consp (nth 2 edit))) edits))))

(ert-deftest tuned-markdown-math-draws-the-arrow-of-a-vector ()
  "An arrow where an image can be drawn, bold letters where it cannot."
  (should (equal (seq-find (lambda (edit) (consp (nth 2 edit)))
                           (tuned-markdown-math--render "\\vec{B}" t))
                 '(5 6 (vector "B") nil)))
  (should (equal (tuned-markdown-math-tests--apply "\\vec{B}" nil) "B")))

(ert-deftest tuned-markdown-math-reads-cases ()
  "A `cases' environment is read as rows of cells."
  (let* ((source "f = \\begin{cases} [] & \\text{当 } r = [] \\\\ c & \\text{当 } c \\neq \\text{'+'} \\end{cases} x")
         (edit (seq-find (lambda (e) (consp (nth 2 e)))
                         (tuned-markdown-math--render source t))))
    (should (equal (nth 2 edit)
                   '(cases (("[]" "当 r = []") ("c" "当 c ≠ '+'")))))
    (should (equal (substring source (nth 1 edit)) " x"))
    (should (equal (tuned-markdown-math--cases-string (nth 1 (nth 2 edit)))
                   "\n  ⎧ []  当 r = []\n  ⎩ c   当 c ≠ '+'\n")))
  ;; No end, or another environment inside: left as written.
  (dolist (source '("\\begin{cases} a"
                    "\\begin{cases} \\begin{cases} a \\end{cases} \\end{cases}"))
    (should-not (seq-some (lambda (e) (eq (car-safe (nth 2 e)) 'cases))
                          (tuned-markdown-math--render
                           (substring source 0 15) t)))))

(ert-deftest tuned-markdown-math-walks-a-script-once ()
  "A script walked a second time does not leave its tokens to be read again."
  (let ((at 0))
    (dolist (edit (tuned-markdown-math--render
                   "_\\begin{cases}_1&\\end{cases}^\\" nil))
      (should (<= at (nth 0 edit) (nth 1 edit)))
      (setq at (nth 1 edit)))))

(ert-deftest tuned-markdown-math-draws-the-bar-of-a-root ()
  "The radicand is drawn under the bar where an image can be drawn."
  (should (equal (tuned-markdown-math--render "1/\\sqrt{2\\pi} x" t)
                 '((2 13 (sqrt "2π") nil))))
  ;; A script, a bare argument or no image: the sign and brackets.
  (should (equal (tuned-markdown-math-tests--apply "\\sqrt{2\\pi}" nil) "√(2π)"))
  (should (equal (tuned-markdown-math-tests--apply "\\sqrt x" t) "√x"))
  (should-not (seq-some (lambda (edit) (consp (nth 2 edit)))
                        (tuned-markdown-math--render "e^{\\sqrt{x+1}}" t))))

(ert-deftest tuned-markdown-math-reads-only-markdown-blocks-in-org ()
  "In Org, a formula is shown inside a markdown block and nowhere else."
  (with-temp-buffer
    (let ((org-mode-hook nil))
      (delay-mode-hooks (org-mode)))
    (insert "Text $a$ here.\n"
            "#+begin_src markdown\n"
            "In $\\alpha$ block.\n"
            "#+end_src\n"
            "#+begin_src sh\n"
            "echo $HOME$PATH\n"
            "#+end_src\n")
    (tuned-markdown-math-mode 1)
    (tuned-markdown-math--fontify (point-min) (point-max))
    (goto-char (point-max))
    (tuned-markdown-math--reveal)
    (should (equal (tuned-markdown-math-tests--screen)
                   (string-replace "$\\alpha$" "α" (buffer-string))))))

(ert-deftest tuned-markdown-math-org-search-is-the-walk ()
  "The backward search gives the state the walk from the top gives."
  (random "markdown-math-org-search")
  (let ((pieces ["#+begin_src markdown" "#+begin_src sh" "#+END_SRC" "text"
                 "#+begin_example" "  #+end_example" "" "#+begin_src md"]))
    (dotimes (_ 200)
      (let ((lines (cl-loop repeat (1+ (random 10))
                            collect (aref pieces (random (length pieces))))))
        (with-temp-buffer
          (insert (string-join lines "\n"))
          (goto-char (point-min))
          (let ((n 0))
            (while (not (eobp))
              (should (eq (tuned-markdown-math--org-inside-p (point))
                          (seq-reduce #'tuned-markdown-math--org-step
                                      (seq-take lines n) nil)))
              (setq n (1+ n))
              (forward-line 1))))))))

(ert-deftest tuned-markdown-math-aligns-the-relations ()
  "The `=' of each row of `aligned' stand in one column, the notes in another."
  (let* ((source "\\begin{aligned} (a + b)^2 &= x && \\text{（定义）} \\\\ &= a^2 + 2ab && \\text{（律）} \\end{aligned}")
         (edit (seq-find (lambda (e) (consp (nth 2 e)))
                         (tuned-markdown-math--render source t))))
    (should (equal (nth 2 edit)
                   '(aligned (("(a + b)²" "= x" "" "（定义）")
                              ("" "= a² + 2ab" "" "（律）")))))
    (should (equal (tuned-markdown-math--aligned-string (nth 1 (nth 2 edit)))
                   "\n  (a + b)² = x           （定义）\n           = a² + 2ab    （律）\n"))))

(ert-deftest tuned-markdown-math-braces-under-a-formula ()
  "An underbrace is drawn with its label, or written after its body."
  (let ((source "\\underbrace{0 \\le \\max(0, h)}_{\\text{左支}} \\wedge x"))
    (should (equal (seq-find (lambda (e) (consp (nth 2 e)))
                             (tuned-markdown-math--render source t))
                   '(0 41 (underbrace "0 ≤ max(0, h)" "左支") nil)))
    (should (equal (tuned-markdown-math-tests--apply source nil)
                   "0 ≤ max(0, h)⏟(左支) ∧ x")))
  (should (equal (tuned-markdown-math-tests--apply "\\underbrace{a{b}c}" nil)
                 "abc⏟"))
  ;; No whole group: left as written.
  (should (equal (tuned-markdown-math-tests--apply "\\underbrace{a" nil)
                 "\\underbrace{a")))

(ert-deftest tuned-markdown-math-takes-an-environment-under-a-sign ()
  "A root or a brace over an environment is walked, not an error."
  (dolist (source '("\\sqrt{\\begin{cases} a \\end{cases}}"
                    "\\underbrace{\\begin{aligned} a \\end{aligned}}_{b}"))
    (should (tuned-markdown-math--render source t))))

(ert-deftest tuned-markdown-math-takes-any-input ()
  "Broken formulas are walked to their end, with edits that do not overlap."
  (random "markdown-math-render")
  (let ((pieces ["\\begin{cases}" "\\end{cases}" "\\begin{aligned}" "\\end{aligned}" "&" "\\\\" "\\underbrace" "\\frac" "\\vec" "\\sum" "\\hat" "\\text" "\\sqrt" "{" "}" "^" "_"
                 "a" "1" " " "\\"]))
    (dotimes (_ 2000)
      (let (parts)
        (dotimes (_ (random 9))
          (push (aref pieces (random (length pieces))) parts))
        (dolist (raise '(nil t))
          (let ((at 0)
                (body (apply #'concat parts)))
            (dolist (edit (tuned-markdown-math--render body raise))
              (should (<= at (nth 0 edit) (nth 1 edit) (length body)))
              (setq at (nth 1 edit)))))))))

(defun tuned-markdown-math-tests--screen ()
  "Return the buffer as its overlays show it."
  (let ((position (point-min))
        parts)
    (while (< position (point-max))
      (let ((overlay (seq-find (lambda (o) (overlay-get o 'display))
                               (overlays-at position))))
        (if overlay
            (progn (push (overlay-get overlay 'display) parts)
                   (setq position (overlay-end overlay)))
          (push (string (char-after position)) parts)
          (setq position (1+ position)))))
    (substring-no-properties (apply #'concat (nreverse parts)))))

(ert-deftest tuned-markdown-math-shows-the-source-under-point ()
  "A formula is rendered, shows its source under point, and can be turned off."
  (with-temp-buffer
    (insert "a $x \\le y$ costs $5 and $10, `$z$`\n")
    (goto-char (point-min))
    (tuned-markdown-math-mode 1)
    (tuned-markdown-math--fontify (point-min) (point-max))
    (let ((rendered "a x ≤ y costs $5 and $10, `$z$`\n"))
      (should (equal (tuned-markdown-math-tests--screen) rendered))
      (goto-char 5)
      (tuned-markdown-math--reveal)
      (should (equal (tuned-markdown-math-tests--screen) (buffer-string)))
      (goto-char (point-max))
      (tuned-markdown-math--reveal)
      (should (equal (tuned-markdown-math-tests--screen) rendered))
      (tuned-markdown-math-mode -1)
      (should-not (overlays-in (point-min) (point-max))))))

(ert-deftest tuned-markdown-math-reads-a-whole-paragraph ()
  "A change on one line of a display formula renders all of it again."
  (with-temp-buffer
    (insert "text\n\n$$\n\\alpha\n$$\n\ntail\n")
    (tuned-markdown-math-mode 1)
    (goto-char (point-min))
    (search-forward "\\alpha")
    (let ((line (line-beginning-position)))
      (goto-char (point-min))
      (tuned-markdown-math--fontify line (1+ line)))
    (should (equal (tuned-markdown-math-tests--screen)
                   "text\n\n\nα\n\n\ntail\n"))))

(provide 'tuned-markdown-math-tests)
;;; tuned-markdown-math-tests.el ends here
