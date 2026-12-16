;;; tuned-context-tests.el --- the enclosing definitions -*- lexical-binding: t; -*-

;; The comparison with the Lean model is `tuned-pure-model-context-agrees'.

;;; Code:

(require 'ert)
(require 'cl-lib)
(require 'subr-x)
(require 'tuned-context)

(defun tuned-context-test--chain (mode text marker)
  "Return the chain at the line holding MARKER in TEXT, in MODE."
  (with-temp-buffer
    (insert text)
    (delay-mode-hooks (funcall mode))
    (goto-char (point-min))
    (search-forward marker)
    (tuned-context--chain (line-beginning-position))))

(ert-deftest tuned-context-reads-lisp-past-docstrings-and-comments ()
  "A docstring line or a comment at column 0 does not end the definition."
  (should (equal (tuned-context-test--chain
                  #'emacs-lisp-mode
                  (concat "(defun outer ()\n  \"Doc.\n(defun not-me ()) here.\"\n"
                          "  (let ((a 1))\n;; comment\n\n    (body)))\n")
                  "(body")
                 '("(defun outer ()"))))

(ert-deftest tuned-context-nests-classes-and-methods ()
  (should (equal (tuned-context-test--chain
                  #'python-mode
                  (concat "class A:\n    x = 1\n\n    def f(self):\n# note\n"
                          "        if x:\n            pass\n")
                  "pass")
                 '("class A:" "def f(self):")))
  (should (equal (tuned-context-test--chain
                  #'c++-mode
                  "class C {\npublic:\n  void m(int x) {\n    x++;\n  }\n};\n"
                  "x++")
                 '("class C {" "void m(int x) {"))))

(ert-deftest tuned-context-reads-c-with-a-brace-on-its-own-line ()
  (should (equal (tuned-context-test--chain
                  #'c-mode
                  (concat "static int\nfoo (int a)\n{\n  for (;;)\n    {\n"
                          "#ifdef X\n      bar (a);\n#endif\n    }\n}\n")
                  "bar")
                 '("foo (int a)")))
  ;; The closing brace belongs to the block it closes.
  (should (equal (tuned-context-test--chain
                  #'c-mode "void f(void)\n{\n  x();\n} /* end */\n" "end")
                 '("void f(void)"))))

(ert-deftest tuned-context-names-nothing-at-the-top-level ()
  "A definition that has ended, and the line being shown, are not named."
  (should-not (tuned-context-test--chain
               #'python-mode "def f():\n    pass\n\nx = 1\n" "x = 1"))
  (should-not (tuned-context-test--chain
               #'python-mode "def f():\n    pass\n" "def f")))

(ert-deftest tuned-context-compares-columns-not-characters ()
  "A tab is one character and eight columns."
  (let ((tab-width 8))
    (should (equal (tuned-context-test--chain
                    #'python-mode "def f():\n  def g():\n\tpass\n" "pass")
                   '("def f():" "def g():")))))

(ert-deftest tuned-context-header-fits-and-escapes-percent ()
  (should (equal (tuned-context--format nil 80) ""))
  (should (equal (substring-no-properties
                  (tuned-context--format '("class A" "def f(a % b)") 80))
                 (concat "class A" (if (char-displayable-p ?›) " › " " > ")
                         "def f(a %% b)")))
  (let ((narrow (tuned-context--format '("class Outer" "def inner()") 16)))
    (should (<= (string-width narrow) 16))
    (should (string-search "def inner()" narrow))
    (should-not (string-search "Outer" narrow))))

(ert-deftest tuned-context-header-keeps-the-syntax-colours ()
  "Keywords and names keep their faces, a line never shown included, and a
doubled `%' keeps the face of the sign."
  (with-temp-buffer
    (insert "def total(rate=\"5%\"):\n    pass\n")
    (delay-mode-hooks (python-mode))
    (font-lock-mode 1)
    ;; Batch Emacs does not turn font lock on by itself.
    (setq font-lock-mode t)
    (goto-char (point-min))
    (forward-line 1)
    (let* ((header (tuned-context--format (tuned-context--chain (point)) 80))
           (keyword (string-search "def" header))
           (name (string-search "total" header))
           (percent (string-search "%%" header)))
      (should (eq (get-text-property keyword 'face header)
                  'font-lock-keyword-face))
      (should (eq (get-text-property name 'face header)
                  'font-lock-function-name-face))
      (should (equal (get-text-property percent 'face header)
                     (get-text-property (1+ percent) 'face header)))
      (should (get-text-property percent 'face header)))))

(ert-deftest tuned-context-header-follows-the-top-line-and-the-text ()
  (save-window-excursion
    (with-temp-buffer
      (insert "def f():\n" (mapconcat #'identity (make-list 60 "    x\n") ""))
      (delay-mode-hooks (python-mode))
      (switch-to-buffer (current-buffer))
      (set-window-start (selected-window) (point-min))
      (should (equal (tuned-context--header) ""))
      (set-window-start (selected-window) (save-excursion
                                            (goto-char (point-min))
                                            (line-beginning-position 10)))
      (should (string-search "def f()" (tuned-context--header)))
      (goto-char (point-min))
      (search-forward "def f")
      (replace-match "def g")
      (set-window-start (selected-window) (save-excursion
                                            (goto-char (point-min))
                                            (line-beginning-position 10)))
      (should (string-search "def g()" (tuned-context--header))))))

(ert-deftest tuned-context-bar-is-mixed-from-the-theme ()
  "The bar lies between the theme's background and its function colour, so a
dark theme gets a dark bar whatever the frame says it is."
  (let (set)
    (cl-letf (((symbol-function 'display-graphic-p) (lambda (&rest _) t))
              ((symbol-function 'face-background) (lambda (&rest _) "#202020"))
              ((symbol-function 'face-foreground) (lambda (&rest _) "#8080ff"))
              ((symbol-function 'color-values)
               (lambda (colour &rest _)
                 (mapcar (lambda (i)
                           (* 257 (string-to-number (substring colour i (+ i 2)) 16)))
                         '(1 3 5))))
              ((symbol-function 'set-face-attribute)
               (lambda (face _ &rest args) (setq set (cons face args)))))
      (tuned-context--set-faces))
    (should (eq (car set) 'tuned-context-bar))
    (should (equal (plist-get (cdr set) :background) "#313148"))
    (should (equal (plist-get (plist-get (cdr set) :underline) :color) "#5e5eb1"))))

(ert-deftest tuned-context-mode-is-for-source-files-only ()
  (let ((file (make-temp-file "tuned-context-" nil ".py"))
        buffer)
    (unwind-protect
        (progn
          (tuned-context-mode 1)
          (setq buffer (find-file-noselect file))
          (should (eq (buffer-local-value 'header-line-format buffer)
                      tuned-context--construct))
          (should (assq 'header-line
                        (buffer-local-value 'face-remapping-alist buffer)))
          (with-temp-buffer
            (delay-mode-hooks (python-mode))
            (tuned-context--setup)
            (should-not header-line-format))
          (tuned-context-mode -1)
          (should-not (buffer-local-value 'header-line-format buffer))
          (should-not (memq 'tuned-context-bar
                            (flatten-tree (buffer-local-value
                                           'face-remapping-alist buffer)))))
      (tuned-context-mode -1)
      (when (buffer-live-p buffer) (kill-buffer buffer))
      (delete-file file))))

;;; Kept through edits below

(ert-deftest tuned-context-typing-below-the-top-line-computes-nothing ()
  "An edit under the first line keeps the header; one on or above it, or one
made with the hooks held off, computes it again."
  (save-window-excursion
    (delete-other-windows)
    (let ((buffer (generate-new-buffer "kept"))
          (computed 0))
      (unwind-protect
          (with-current-buffer buffer
            (insert "def f():\n" (string-join (make-list 30 "    x\n")))
            (delay-mode-hooks (python-mode))
            (add-hook 'before-change-functions
                      #'tuned-context--before-change nil t)
            (add-hook 'after-change-functions
                      #'tuned-context--after-change nil t)
            (switch-to-buffer buffer)
            (let ((top (save-excursion (goto-char (point-min))
                                       (line-beginning-position 10)))
                  (chain (symbol-function 'tuned-context--chain)))
              (cl-letf (((symbol-function 'tuned-context--chain)
                         (lambda (position)
                           (setq computed (1+ computed))
                           (funcall chain position))))
                (cl-flet ((look () (tuned-context--for (selected-window) top)
                            computed))
                  (should (= (look) 1))
                  (goto-char (point-max))
                  (insert "    y\n")
                  (should (= (look) 1))
                  (goto-char (+ top 5))
                  (insert "z")
                  (should (= (look) 2))
                  (goto-char (point-min))
                  (search-forward "def f")
                  (insert "g")
                  (should (= (look) 3))
                  (let ((inhibit-modification-hooks t))
                    (goto-char (point-min))
                    (search-forward "def fg")
                    (insert "h"))
                  (goto-char (point-max))
                  (insert "    w\n")
                  (should (= (look) 4))
                  (should (string-search "def fgh()"
                                         (tuned-context--for
                                          (selected-window) top)))))))
        (kill-buffer buffer)))))

;;; Only when there is something to say

(ert-deftest tuned-context-bar-is-hidden-when-it-names-nothing ()
  "At the top the window keeps its row; inside a definition the bar is shown;
a window that goes on to another buffer gets its own header line back."
  (let ((file (make-temp-file "tuned-context-" nil ".py"))
        (other (generate-new-buffer " *other*"))
        buffer)
    (write-region (concat "def f():\n" (string-join (make-list 60 "    x\n")))
                  nil file nil 'silent)
    (unwind-protect
        (save-window-excursion
          (delete-other-windows)
          (tuned-context-mode 1)
          (setq buffer (find-file-noselect file))
          (switch-to-buffer buffer)
          (let ((window (selected-window))
                (tenth (with-current-buffer buffer
                         (save-excursion (goto-char (point-min))
                                         (line-beginning-position 10)))))
            (tuned-context--fit window (point-min))
            (should (eq (window-parameter window 'header-line-format) 'none))
            (tuned-context--fit window tenth)
            (should-not (window-parameter window 'header-line-format))
            (tuned-context--fit window (point-min))
            (switch-to-buffer other)
            (tuned-context--windows)
            (should-not (window-parameter window 'header-line-format))
            ;; Turning the mode off gives the row back too.
            (switch-to-buffer buffer)
            (tuned-context--fit window (point-min))
            (tuned-context-mode -1)
            (should-not (window-parameter window 'header-line-format))))
      (tuned-context-mode -1)
      (kill-buffer other)
      (when (buffer-live-p buffer) (kill-buffer buffer))
      (delete-file file))))

(ert-deftest tuned-context-leaves-other-header-lines-alone ()
  "A window hidden by someone else stays hidden."
  (save-window-excursion
    (set-window-parameter nil 'header-line-format 'none)
    (unwind-protect
        (progn
          (tuned-context--release (selected-window))
          (should (eq (window-parameter nil 'header-line-format) 'none)))
      (set-window-parameter nil 'header-line-format nil))))

(ert-deftest tuned-context-is-quick-in-a-long-body ()
  "The bottom of a 20000-line definition is looked up inside a frame.  The
bound is loose: this runs on whatever machine."
  (skip-unless (not (eq system-type 'windows-nt)))
  (with-temp-buffer
    (insert "(defun big ()\n")
    (dotimes (i 20000) (insert (format "  (step %d)\n" i)))
    (delay-mode-hooks (emacs-lisp-mode))
    (goto-char (point-max))
    (forward-line -3)
    (let ((top (point)))
      (should (equal (tuned-context--chain top) '("(defun big ()")))
      (let ((times (cl-loop repeat 9
                            collect (let ((start (float-time)))
                                      (tuned-context--chain top)
                                      (- (float-time) start)))))
        (should (< (nth 4 (sort times #'<)) 0.03))))))

(provide 'tuned-context-tests)
;;; tuned-context-tests.el ends here
