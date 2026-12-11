;;; tuned-org-indent-kit.el --- Org sample generator and comparison for tuned-org-indent -*- lexical-binding: t; -*-
;; Shared by tests/tuned-org-indent-tests.el and tests/tuned-org-indent-bench.el.

(require 'cl-lib)
(require 'org)
(require 'org-indent)
(require 'tuned-org-indent)

(defconst tuned-org-indent-kit--words
  '("alpha" "beta" "gamma" "delta" "emacs" "lisp" "buffer" "window" "overlay"
    "property" "indent" "outline" "agenda" "capture" "refile" "export" "table"
    "latex" "babel" "drawer" "clock" "habit" "link" "target" "macro" "keyword"
    "中文" "日本語" "naïve" "über"))

(defun tuned-org-indent-kit--sentence (n)
  (mapconcat (lambda (_) (nth (random (length tuned-org-indent-kit--words))
                              tuned-org-indent-kit--words))
             (number-sequence 1 n) " "))

(defun tuned-org-indent-kit--section (level)
  "Insert one headline of LEVEL with a varied body."
  (insert (make-string level ?*) " "
          (if (zerop (random 3)) "TODO " "")
          (tuned-org-indent-kit--sentence (+ 2 (random 5)))
          (if (zerop (random 4)) "   :tag1:tag2:" "") "\n")
  (when (zerop (random 3))
    (insert "SCHEDULED: <2026-01-02 Fri>\n"))
  (when (zerop (random 3))
    (insert ":PROPERTIES:\n:ID: " (format "%08x" (random #xffffffff)) "\n:END:\n"))
  (dotimes (_ (+ 1 (random 4)))
    (pcase (random 14)
      ((or 0 1 2)                       ; paragraph, some lines long enough to wrap
       (dotimes (_ (+ 1 (random 4)))
         (insert (tuned-org-indent-kit--sentence (+ 6 (random 25))) "\n"))
       (insert "\n"))
      (3                                ; nested bullet list with checkboxes
       (dotimes (i (+ 2 (random 5)))
         (insert (make-string (* 2 (random 3)) ?\s)
                 (nth (random 3) '("- " "+ " "- [ ] "))
                 (tuned-org-indent-kit--sentence (+ 3 (random 12))) "\n")
         (when (zerop (random 3))
           (insert "  continuation " (tuned-org-indent-kit--sentence 8) "\n"))))
      (4                                ; ordered list and definition list
       (dotimes (i (+ 2 (random 4)))
         (insert (format "%d. " (1+ i)) (tuned-org-indent-kit--sentence 6) "\n")
         (insert "   - " (tuned-org-indent-kit--sentence 3) " :: "
                 (tuned-org-indent-kit--sentence 5) "\n")))
      (5                                ; table
       (insert "| name | value | note |\n|------+-------+------|\n")
       (dotimes (_ (+ 2 (random 6)))
         (insert (format "| %s | %d | %s |\n"
                         (tuned-org-indent-kit--sentence 1) (random 10000)
                         (tuned-org-indent-kit--sentence 2)))))
      (6                                ; source block whose body looks like a list
       (insert "#+begin_src emacs-lisp\n(defun f (x)\n  - not an item\n  1. nor this\n  (+ x 1))\n#+end_src\n"))
      (7                                ; example block
       (insert "#+BEGIN_EXAMPLE\n- looks like an item\n    deep indentation\n#+END_EXAMPLE\n"))
      (8                                ; quote block: lists inside are real
       (insert "#+begin_quote\n" (tuned-org-indent-kit--sentence 7) "\n- item in a quote\n#+end_quote\n"))
      (9                                ; tabs
       (insert "\ttab indented line\n \t- tab list item\n"))
      (10                               ; comment, keyword, fixed width, rule
       (insert "# a comment\n#+CAPTION: " (tuned-org-indent-kit--sentence 3)
               "\n: fixed width\n-----\n"))
      (11                               ; drawer with a list inside
       (insert ":LOGBOOK:\n- State \"DONE\" from \"TODO\" [2026-01-02 Fri 10:00]\n:END:\n"))
      (12                               ; unclosed block: not a block for Org
       (insert "#+begin_src sh\n- plain item\n"))
      (_                                ; blank lines and a link line
       (insert "\n[[https://example.org][" (tuned-org-indent-kit--sentence 2) "]]\n\n")))))

(defun tuned-org-indent-kit-generate (bytes)
  "Insert Org text of about BYTES bytes into the current buffer."
  (random "tuned-org-indent")
  (insert "#+TITLE: Generated sample\n#+STARTUP: indent\n\nIntro before any headline.\n- list before first headline\n\n")
  (let ((level 1))
    (while (< (buffer-size) bytes)
      (setq level (max 1 (min 7 (+ level (- (random 3) 1)))))
      (when (zerop (random 40)) (setq level 1))
      (tuned-org-indent-kit--section level))))

(defun tuned-org-indent-kit-snapshot ()
  "Return a vector of (LINE-PREFIX . WRAP-PREFIX) for every line start."
  (let (acc)
    (save-excursion
      (goto-char (point-min))
      (while (not (eobp))
        (push (cons (get-text-property (point) 'line-prefix)
                    (get-text-property (point) 'wrap-prefix))
              acc)
        (forward-line 1)))
    (vconcat (nreverse acc))))

(defun tuned-org-indent-kit-diff (a b)
  "Return the 1-based line numbers where snapshots A and B differ."
  (let (bad)
    (dotimes (i (max (length a) (length b)))
      (unless (equal-including-properties (aref a i) (aref b i))
        (push (1+ i) bad)))
    (nreverse bad)))

(defun tuned-org-indent-kit-run (indenter)
  "Clear all indentation properties, run INDENTER over the buffer, snapshot."
  (org-indent-remove-properties (point-min) (point-max))
  (funcall indenter)
  (tuned-org-indent-kit-snapshot))

(provide 'tuned-org-indent-kit)
