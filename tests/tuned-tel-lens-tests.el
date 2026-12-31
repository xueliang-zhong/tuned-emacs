;;; tuned-tel-lens-tests.el --- tests for the tel lens -*- lexical-binding: t; -*-

;; Run: emacs -Q --batch -L lisp -L tests -l tests/tuned-tel-lens-tests.el -f ert-run-tests-batch-and-exit

;;; Code:

(setq load-prefer-newer t)

(require 'ert)
(require 'cl-lib)
(require 'tuned-tel-mode)
(require 'tuned-tel-lens)

(defconst tuned-tel-lens-tests--source
  "(defun f (n) n)
(tel-theorem t ((n nat))
  :prop (= n n)
  :by ((rw h)
       (grind)))
"
  "A small Elisp buffer with a proof, for mapping.")

(defun tuned-tel-lens-tests--offset (needle)
  "Return the position of the first NEEDLE in the test source."
  (with-temp-buffer
    (insert tuned-tel-lens-tests--source)
    (goto-char (point-min))
    (search-forward needle)
    (match-beginning 0)))

(defun tuned-tel-lens-tests--origins ()
  "Return a synthetic line map for the test source."
  (let* ((theorem (tuned-tel-lens-tests--offset "(tel-theorem"))
         (rw (tuned-tel-lens-tests--offset "(rw h)"))
         (grind (tuned-tel-lens-tests--offset "(grind)")))
    (list (list theorem nil theorem "theorem" "t" t)
          (list rw nil theorem "theorem" "t" t)
          (list grind nil theorem "theorem" "t" t)
          nil)))

(defconst tuned-tel-lens-tests--table
  (concat
   "[\"d\",\"Elisp.t\",1,2,0,3,9,[\"propext\",\"Classical.choice\",\"Quot.sound\"],"
   "\"n : Nat\\n⊢ n = n\"]\n"
   "[\"t\",\"T.rw\",2,2,2,10,\"n : Nat\\nh : n = n\\n⊢ n = n\",\"no goals\"]\n"
   "[\"t\",\"T.grind\",3,2,3,8,\"n : Nat\\n⊢ n = n\",\"no goals\"]\n"
   "[\"end\"]\n")
  "A table whose lines are the origins above.")

(defun tuned-tel-lens-tests--mapped ()
  "Return the test table mapped into the test source."
  (tuned-tel-lens--map-table
   (tuned-lean-lens--parse tuned-tel-lens-tests--table)
   (tuned-tel-lens-tests--origins)
   tuned-tel-lens-tests--source))

(ert-deftest tuned-tel-lens-f8-is-bound-in-tel-files ()
  (with-temp-buffer
    (insert "(tel-theorem t () :prop (= 1 1) :by (decide))\n")
    (let ((emacs-lisp-mode-hook nil)) (emacs-lisp-mode))
    (tuned-tel-mode 1)
    (should (eq (key-binding [f8]) 'tuned-tel-lens)))
  (should (eq (keymap-lookup tuned-tel-lens-mode-map "q")
              #'tuned-tel-lens-close))
  (should (eq (keymap-lookup tuned-tel-lens-mode-map "<f8>")
              #'tuned-tel-lens-close)))

(ert-deftest tuned-tel-lens-maps-lean-places-to-elisp-places ()
  (let* ((mapped (tuned-tel-lens-tests--mapped))
         (tactics (plist-get mapped :tactics))
         (decls (plist-get mapped :decls))
         (rw (seq-find (lambda (row) (equal (nth 5 row)
                                            "n : Nat\nh : n = n\n⊢ n = n"))
                       tactics))
         (decl (car decls)))
    (should (= 2 (length tactics)))
    (should-not (plist-get mapped :steps))
    (should rw)
    ;; The `(rw h)' form is on line 4, at column 7.
    (should (equal (tuned-tel-lens--tactic-start rw) '(4 . 7)))
    (should (equal (tuned-tel-lens--tactic-stop rw) '(4 . 13)))
    (should (= 1 (length decls)))
    (should (equal (nth 4 decl) "t"))
    (should (nth 5 decl))
    (should (equal (nth 6 decl)
                   '("propext" "Classical.choice" "Quot.sound")))))

(ert-deftest tuned-tel-lens-shows-the-line-and-its-goals ()
  (let* ((mapped (tuned-tel-lens--plain-table
                  (tuned-tel-lens-tests--mapped)))
         (text (tuned-lean-lens--text
                mapped nil '(4 . 8) nil 2
                (lambda (line)
                  (nth (1- line)
                       (split-string tuned-tel-lens-tests--source "\n"))))))
    (should (string-match-p "^4  +:by ((rw h)\n" text))
    (should (string-match-p "Goals before" text))
    (should (string-match-p "h : n = n" text))
    (should (string-match-p "Goals after" text))
    (should (string-match-p "no goals" text))
    ;; The last step of the proof announces it.
    (let ((end (tuned-lean-lens--text
                mapped nil '(5 . 8) nil 2
                (lambda (line)
                  (nth (1- line)
                       (split-string tuned-tel-lens-tests--source "\n"))))))
      (should (string-match-p "Proof complete" end)))))

(ert-deftest tuned-tel-lens-merge-keeps-first-position-and-last-after ()
  (let* ((a1 (list 'tactic 1 0 1 4 "before-a1" "after-a1"))
         (b (list 'tactic 5 0 5 4 "before-b" "after-b"))
         (a2 (list 'tactic 1 0 1 4 "before-a2" "after-a2"))
         (merged (tuned-tel-lens--merge-tactics (list a1 b a2))))
    (should (= 2 (length merged)))
    ;; Same span stays at its first occurrence, before from the first step,
    ;; after from the last.
    (should (equal (tuned-tel-lens--tactic-start (car merged)) '(1 . 0)))
    (should (equal (tuned-tel-lens--tactic-before (car merged)) "before-a1"))
    (should (equal (tuned-tel-lens--tactic-after (car merged)) "after-a2"))
    (should (equal (tuned-tel-lens--tactic-start (cadr merged)) '(5 . 0)))))

(ert-deftest tuned-tel-lens-drops-generated-side-declarations ()
  (let* ((source "(tel-theorem t () :prop (= 1 1) :by (decide))\n")
         (pos 1)
         (origins (list (list pos nil pos "theorem" "t" t)
                        (list pos nil pos "theorem" "t" t)))
         (table (tuned-lean-lens--parse
                 (concat
                  "[\"d\",\"Elisp.t\",1,1,0,1,5,[],\"⊢ 1 = 1\"]\n"
                  "[\"d\",\"Elisp.«tel-side:t:1»\",2,1,0,2,5,[],\"⊢ x\"]\n"
                  "[\"end\"]\n")))
         (mapped (tuned-tel-lens--map-table table origins source)))
    (should (= 1 (length (plist-get mapped :decls))))
    (should (equal (nth 4 (car (plist-get mapped :decls))) "t"))))

(ert-deftest tuned-tel-lens-reads-a-real-file ()
  "The export script and Lean table, end to end."
  (skip-unless (and (tuned-tel-mode--program)
                    (or (executable-find "lake")
                        (file-executable-p (expand-file-name "~/.elan/bin/lake")))))
  (let* ((directory (file-name-as-directory (make-temp-file "tel-lens" t)))
         (file (expand-file-name "a.el" directory)))
    (unwind-protect
        (progn
          (let ((coding-system-for-write 'utf-8-unix))
            (write-region
             (concat "(defun add1 (n) (+ n 1))\n"
                     "(tel-declare add1 ((n nat)) :returns nat)\n"
                     "(tel-theorem add1-zero ((n nat))\n"
                     "  :prop (implies (= n 0) :then (= (add1 n) 1))\n"
                     "  :by ((intro h) (unfold add1) (simp h)))\n")
             nil file nil 'silent))
          (save-window-excursion
            (delete-other-windows)
            (switch-to-buffer (find-file-noselect file))
            (let ((emacs-lisp-mode-hook nil)) (emacs-lisp-mode))
            (tuned-tel-lens)
            (let ((tries 0))
              (while (and (plist-get tuned-tel-lens--state :run)
                          (< tries 600))
                (accept-process-output nil 0.1)
                (setq tries (1+ tries))))
            (should-not tuned-tel-lens--failure)
            (goto-char (point-min))
            (search-forward "(simp")
            (tuned-tel-lens--follow)
            (let ((text (with-current-buffer tuned-tel-lens--buffer
                          (buffer-string))))
              (should (string-match-p "Goals before" text))
              (should (string-match-p "Goals after" text))
              (should (string-match-p "no goals" text)))
            (tuned-tel-lens)))
      (when-let* ((buffer (find-buffer-visiting file)))
        (with-current-buffer buffer (set-buffer-modified-p nil))
        (kill-buffer buffer))
      (delete-directory directory t))))

(provide 'tuned-tel-lens-tests)
;;; tuned-tel-lens-tests.el ends here
