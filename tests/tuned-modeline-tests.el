;;; tuned-modeline-tests.el --- Tests for tuned-modeline -*- lexical-binding: t; -*-
;; Run: emacs --batch -Q -L lisp -l tests/tuned-modeline-tests.el \
;;        -f ert-run-tests-batch-and-exit

(require 'ert)
(require 'cl-lib)
(require 'tuned-modeline)

(defmacro tuned-modeline-test--with-mode (&rest body)
  "Run BODY with `tuned-modeline-mode' on, then turn it off."
  (declare (indent 0))
  `(unwind-protect (progn (tuned-modeline-mode 1) ,@body)
     (tuned-modeline-mode -1)))

(defmacro tuned-modeline-test--with-repository (dir head &rest body)
  "Run BODY with DIR a new directory whose .git/HEAD holds HEAD."
  (declare (indent 2))
  `(let ((,dir (file-name-as-directory (make-temp-file "tuned-modeline" t))))
     (unwind-protect
         (progn
           (make-directory (expand-file-name ".git" ,dir))
           (write-region ,head nil (expand-file-name ".git/HEAD" ,dir) nil 'quiet)
           ,@body)
       (delete-directory ,dir t))))

;; `format-mode-line' returns "" in batch, so the constructs that
;; `tuned-modeline--render' gives are joined here instead.
(defun tuned-modeline-test--text (construct)
  "The strings in CONSTRUCT, its no-break blanks as spaces."
  (cond ((stringp construct) (string-replace "\u00a0" " " construct))
        ((consp construct)
         (concat (tuned-modeline-test--text (car construct))
                 (tuned-modeline-test--text (cdr construct))))
        (t "")))

(ert-deftest tuned-modeline-mode-restores-the-old-mode-line ()
  "Turning the mode off puts the default mode line back."
  (let ((before (default-value 'mode-line-format)))
    (tuned-modeline-test--with-mode
      (should (eq (default-value 'mode-line-format) tuned-modeline-format)))
    (should (eq (default-value 'mode-line-format) before))
    (should-not tuned-spinner-mode-line-native)))

(ert-deftest tuned-modeline-reads-the-branch ()
  "A branch, a detached head and a subdirectory."
  (tuned-modeline-test--with-repository dir "ref: refs/heads/topic/x\n"
    (should (equal (tuned-modeline--read-branch dir) "topic/x"))
    (let ((sub (file-name-as-directory (expand-file-name "a" dir))))
      (make-directory sub)
      (should (equal (tuned-modeline--read-branch sub) "topic/x")))
    ;; The commit message is edited inside the Git directory.
    (should (equal (tuned-modeline--read-branch
                    (file-name-as-directory (expand-file-name ".git" dir)))
                   "topic/x")))
  (tuned-modeline-test--with-repository dir "0123456789abcdef\n"
    (should (equal (tuned-modeline--read-branch dir) "0123456"))))

(ert-deftest tuned-modeline-reads-the-branch-of-a-worktree ()
  "A .git file names the directory that holds HEAD."
  (tuned-modeline-test--with-repository dir "ref: refs/heads/main\n"
    (let ((tree (file-name-as-directory (expand-file-name "tree" dir)))
          (git (expand-file-name ".git/worktrees/tree" dir)))
      (make-directory tree)
      (make-directory git t)
      (write-region "ref: refs/heads/other\n" nil
                    (expand-file-name "HEAD" git) nil 'quiet)
      (write-region "gitdir: ../.git/worktrees/tree\n" nil
                    (expand-file-name ".git" tree) nil 'quiet)
      (should (equal (tuned-modeline--read-branch tree) "other")))))

(ert-deftest tuned-modeline-drawing-reads-no-files ()
  "The branch is read ahead: drawing the mode line does no file I/O."
  (tuned-modeline-test--with-mode
    (with-temp-buffer
      (setq tuned-modeline--branch "main")
      (cl-letf (((symbol-function 'tuned-modeline--file-head)
                 (lambda (&rest _) (error "read during redisplay")))
                ((symbol-function 'tuned-modeline--git-dir)
                 (lambda (&rest _) (error "search during redisplay")))
                ((symbol-function 'mode-line-window-selected-p) #'always))
        (should (tuned-modeline--render))))))

(ert-deftest tuned-modeline-shows-state-branch-name-and-loader ()
  "The selected window's line, with the loader of `tuned-spinner' in it."
  (tuned-modeline-test--with-mode
    (with-temp-buffer
      (rename-buffer "50%-done" t)
      (setq tuned-modeline--branch "main")
      (setq tuned-spinner-mode-line " [|] Pushing ")
      (cl-letf (((symbol-function 'mode-line-window-selected-p) #'always)
                ((symbol-function 'window-total-width) (lambda (&rest _) 120)))
        (let ((text (tuned-modeline-test--text (tuned-modeline--render))))
          (should (string-match-p "EMACS" text))
          (should (string-match-p "main" text))
          ;; A `%' in the name is doubled, so it is not read as a directive.
          (should (string-match-p "50%%-done" text))
          (should (string-match-p "\\[|\\] Pushing" text)))))))

(ert-deftest tuned-modeline-right-part-is-a-plain-list ()
  "The right part starts with a string, narrow or wide.
A mode line list whose car is nil or a symbol is a conditional, which would
show one element of the list and lose the rest."
  (tuned-modeline-test--with-mode
    (dolist (columns '(70 120))
      (with-temp-buffer
        (let (right)
          (cl-letf (((symbol-function 'mode-line-window-selected-p) #'always)
                    ((symbol-function 'window-total-width)
                     (lambda (&rest _) columns))
                    ((symbol-function 'tuned-modeline--align)
                     (lambda (list) (setq right list) nil)))
            (tuned-modeline--render))
          (should (stringp (car right))))))))

(ert-deftest tuned-modeline-unselected-window-is-short ()
  "No state block and no branch, but the loader stays."
  (tuned-modeline-test--with-mode
    (with-temp-buffer
      (setq tuned-modeline--branch "main")
      (setq tuned-spinner-mode-line " [|] Pushing ")
      (cl-letf (((symbol-function 'mode-line-window-selected-p) #'ignore))
        (let ((text (tuned-modeline-test--text (tuned-modeline--render))))
          (should-not (string-match-p "EMACS\\|main" text))
          (should (string-match-p "Pushing" text)))))))

(ert-deftest tuned-modeline-numbers-every-window ()
  "With several windows each line shows its window's number."
  (defvar winum-mode)
  (tuned-modeline-test--with-mode
    (with-temp-buffer
      (rename-buffer "numbered" t)
      (let ((winum-mode t))
        (cl-letf (((symbol-function 'one-window-p) #'ignore)
                  ((symbol-function 'winum-get-number) (lambda (&rest _) 2))
                  ((symbol-function 'char-displayable-p) #'always))
          (dolist (selected '(t nil))
            (cl-letf (((symbol-function 'mode-line-window-selected-p)
                       (lambda () selected)))
              (should (string-match-p
                       (if selected "\\` ❷ EMACS " "\\` ❷ numbered")
                       (tuned-modeline-test--text
                        (tuned-modeline--render)))))))))))

(ert-deftest tuned-modeline-number-falls-back-to-digits ()
  "A character the display lacks, or a number past the last, stays plain."
  (defvar winum-mode)
  (let ((winum-mode t))
    (cl-letf (((symbol-function 'one-window-p) #'ignore))
      (cl-letf (((symbol-function 'winum-get-number) (lambda (&rest _) 2))
                ((symbol-function 'char-displayable-p) #'ignore))
        (should (equal (tuned-modeline--number) "2 ")))
      (cl-letf (((symbol-function 'winum-get-number) (lambda (&rest _) 12)))
        (should (equal (tuned-modeline--number) "12 "))))))

(ert-deftest tuned-modeline-draws-the-only-loader-slot ()
  "A loader adds no second slot, to a new buffer or one wrapped earlier."
  (with-temp-buffer
    ;; Wrapped before the mode is on.
    (tuned-spinner-mode-line-install)
    (should (local-variable-p 'mode-line-format))
    (tuned-modeline-test--with-mode
      (should-not (local-variable-p 'mode-line-format))
      (tuned-spinner-mode-line-install)
      (should-not (local-variable-p 'mode-line-format))
      ;; A mode line of the buffer's own still gets the slot.
      (setq mode-line-format '("own"))
      (tuned-spinner-mode-line-install)
      (should (equal (car mode-line-format)
                     tuned-spinner--mode-line-construct)))))

(ert-deftest tuned-modeline-turning-off-keeps-a-running-loader ()
  "A loader that runs while the mode goes off still has its slot."
  (with-temp-buffer
    (tuned-modeline-test--with-mode
      (setq tuned-spinner-mode-line " [|] Pushing ")
      (should-not (local-variable-p 'mode-line-format)))
    (should (equal (car mode-line-format) tuned-spinner--mode-line-construct))))

(ert-deftest tuned-modeline-shows-only-the-chosen-lighters ()
  "Lighters in `tuned-modeline-minor-modes' are shown while their mode is on."
  (defvar tuned-modeline-test--minor t)
  (let ((minor-mode-alist '((tuned-modeline-test--minor " Ind")))
        (tuned-modeline-minor-modes '(tuned-modeline-test--minor)))
    (should (equal (tuned-modeline--lighters) '(" Ind")))
    (let ((tuned-modeline-test--minor nil))
      (should-not (tuned-modeline--lighters)))))

(ert-deftest tuned-modeline-loader-stays-in-a-narrow-window ()
  "A long branch and name never push the loader past the window's edge."
  (with-temp-buffer
    (rename-buffer (make-string 60 ?n) t)
    (let ((tuned-modeline--branch (make-string 40 ?b))
          (tuned-spinner-mode-line " [=  ] Refreshing "))
      (dolist (width '(40 60 80 120))
        (dolist (selected '(t nil))
          (cl-letf (((symbol-function 'window-total-width)
                     (lambda (&rest _) width))
                    ((symbol-function 'mode-line-window-selected-p)
                     (lambda () selected)))
            (let* ((parts (tuned-modeline--render))
                   (end (apply #'+ (mapcar #'tuned-modeline--columns
                                           (seq-take parts
                                                     (if selected 5 4))))))
              (should (<= end width)))))))))

(ert-deftest tuned-modeline-names-no-minor-mode-by-default ()
  "`org-indent-mode' and the rest stay out of the line."
  (should-not (default-value 'tuned-modeline-minor-modes)))

(ert-deftest tuned-modeline-shows-busy-and-narrow-in-every-window ()
  "Both marks, selected or not, and nothing once the work and narrowing end."
  (with-temp-buffer
    (rename-buffer (make-string 60 ?n) t)
    (insert "a\nb\n")
    (let ((tuned-modeline--branch (make-string 40 ?b)))
      (dolist (selected '(t nil))
        (cl-letf (((symbol-function 'window-total-width) (lambda (&rest _) 40))
                  ((symbol-function 'mode-line-window-selected-p)
                   (lambda () selected)))
          (setq tuned-modeline-busy "●")
          (narrow-to-region 1 3)
          (let* ((parts (tuned-modeline--render))
                 (head (seq-take parts (if selected 4 3))))
            (should (string-match-p " ● Narrow" (tuned-modeline-test--text head)))
            (should (<= (apply #'+ (mapcar #'tuned-modeline--columns head)) 40)))
          (setq tuned-modeline-busy nil)
          (widen)
          (should-not (string-match-p
                       "●\\|Narrow"
                       (tuned-modeline-test--text (tuned-modeline--render)))))))))

(provide 'tuned-modeline-tests)
;;; tuned-modeline-tests.el ends here
