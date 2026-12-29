;;; tuned-tel-mode-tests.el --- tests for tel forms in Emacs Lisp -*- lexical-binding: t; -*-

;; The mode reads its own source in several of these: it holds tel forms of
;; every kind it has to know about.

(require 'ert)
(require 'cl-lib)
(require 'imenu)
(add-to-list 'load-path
             (expand-file-name "../lisp" (file-name-directory
                                          (or load-file-name buffer-file-name))))
(require 'tuned-tel-mode)

(defconst tuned-tel-mode-tests--source
  (expand-file-name "../lisp/tuned-tel-mode.el"
                    (file-name-directory (or load-file-name buffer-file-name))))

(defmacro tuned-tel-mode-tests--with (text &rest body)
  "Run BODY in an Emacs Lisp buffer of TEXT with the mode on."
  (declare (indent 1))
  `(with-temp-buffer
     (insert ,text)
     (let ((emacs-lisp-mode-hook nil))
       (emacs-lisp-mode))
     (tuned-tel-mode 1)
     (goto-char (point-min))
     ,@body))

(defconst tuned-tel-mode-tests--text
  "(defun left (nat) nat)
(tel-theorem two ((n nat))
  :prop (exists ((m nat)) (= m n))
  :by ((grind) (hole)))
")

(defun tuned-tel-mode-tests--face (before word)
  "Return the face of WORD where it first follows BEFORE."
  (font-lock-ensure)
  (goto-char (point-min))
  (search-forward (concat before word))
  (get-text-property (- (point) (length word)) 'face))

(ert-deftest tuned-tel-mode-highlights-by-place ()
  (tuned-tel-mode-tests--with tuned-tel-mode-tests--text
    (should (eq (tuned-tel-mode-tests--face "(" "tel-theorem")
                'tuned-tel-mode-form))
    (should (eq (tuned-tel-mode-tests--face "tel-theorem " "two")
                'tuned-tel-mode-name))
    (should (eq (tuned-tel-mode-tests--face "(n " "nat") 'tuned-tel-mode-type))
    (should (eq (tuned-tel-mode-tests--face "" ":prop")
                'tuned-tel-mode-option))
    (should (eq (tuned-tel-mode-tests--face "(" "exists")
                'tuned-tel-mode-operator))
    (should (eq (tuned-tel-mode-tests--face "((" "grind")
                'tuned-tel-mode-tactic))
    (should (eq (tuned-tel-mode-tests--face "(" "hole") 'tuned-tel-mode-hole))
    ;; Outside a tel form nothing changes.
    (should-not (tuned-tel-mode-tests--face "(defun left (" "nat"))))

(ert-deftest tuned-tel-mode-off-takes-its-highlighting-away ()
  (tuned-tel-mode-tests--with tuned-tel-mode-tests--text
    (tuned-tel-mode -1)
    (should-not (eq (tuned-tel-mode-tests--face "((" "grind")
                    'tuned-tel-mode-tactic))
    (should-not (assoc "Theorems" imenu-generic-expression))))

(ert-deftest tuned-tel-mode-imenu-lists-its-own-theorems ()
  (with-temp-buffer
    (insert-file-contents tuned-tel-mode-tests--source)
    (let ((emacs-lisp-mode-hook nil))
      (emacs-lisp-mode))
    (tuned-tel-mode 1)
    (let ((index (funcall imenu-create-index-function)))
      (should (assoc "tel-mode-tactic-only-heads-a-proof"
                     (cdr (assoc "Theorems" index))))
      (should (assoc "tel-role" (cdr (assoc "Tel types" index))))
      (should (assoc "tuned-tel-mode--role" index)))))

(ert-deftest tuned-tel-mode-k-knows-the-tactic-at-point ()
  (tuned-tel-mode-tests--with tuned-tel-mode-tests--text
    (search-forward "(gri")
    (should (equal (tuned-tel-mode--target) "Lean.Parser.Tactic.grind"))
    (goto-char (point-min))
    (search-forward "(n na")
    (should (equal (tuned-tel-mode--target) "Nat"))
    ;; `exists' in a statement is not the tactic, and `left' is a function.
    (goto-char (point-min))
    (search-forward "(exis")
    (should-not (tuned-tel-mode--target))
    (goto-char (point-min))
    (search-forward "lef")
    (should-not (tuned-tel-mode--target))))

(ert-deftest tuned-tel-mode-keys-are-there-only-for-tel ()
  (tuned-tel-mode-tests--with tuned-tel-mode-tests--text
    (should (eq (key-binding [f8]) 'tuned-tel-mode-emit)))
  (tuned-tel-mode-tests--with "(defun f () 1)\n"
    (should-not (eq (key-binding [f8]) 'tuned-tel-mode-emit))))

(ert-deftest tuned-tel-mode-comes-with-files-only ()
  ;; A temporary buffer's name starts with a space, which the mode skips.
  (let ((buffer (generate-new-buffer "tel-files")))
    (unwind-protect
        (with-current-buffer buffer
          (tuned-tel-mode-maybe)
          (should-not tuned-tel-mode)
          (setq buffer-file-name
                (expand-file-name "x.el" temporary-file-directory))
          (let ((tuned-tel-mode-auto nil))
            (tuned-tel-mode-maybe)
            (should-not tuned-tel-mode))
          (tuned-tel-mode-maybe)
          (should tuned-tel-mode)
          (setq buffer-file-name nil))
      (kill-buffer buffer))))

(ert-deftest tuned-tel-mode-emit-shows-the-definition-at-point ()
  (let (command copy-text)
    (cl-letf (((symbol-function 'tuned-async-run)
               (lambda (&rest args)
                 (setq command (plist-get args :command))
                 (setq copy-text (with-temp-buffer
                                   (insert-file-contents
                                    (car (last command)))
                                   (buffer-string)))
                 (funcall (plist-get args :on-done)
                          (concat (car (last command)) ":1:1: error: no\n") 2)))
              ((symbol-function 'tuned-tel-mode--program)
               (lambda () "tel")))
      (tuned-tel-mode-tests--with tuned-tel-mode-tests--text
        (let ((output (tuned-tel-mode--buffer-name (current-buffer)))
              (name (buffer-name)))
          (unwind-protect
              (progn
                (tuned-tel-mode-emit)
                (should (member "emit" command))
                (should (equal copy-text tuned-tel-mode-tests--text))
                (should-not (file-exists-p (car (last command))))
                ;; The errors name the buffer, not the copy.
                (with-current-buffer output
                  (should (string-prefix-p (concat name ":1:1:")
                                           (buffer-string)))))
            (when (get-buffer output) (kill-buffer output))))))))

(ert-deftest tuned-tel-mode-closing-removes-the-window-it-made ()
  (save-window-excursion
    (delete-other-windows)
    (let ((buffer (generate-new-buffer "tel-lean")))
      (unwind-protect
          (let ((window (display-buffer
                         buffer '((display-buffer-in-direction)
                                  (direction . right)))))
            (tuned-tel-mode--close window)
            (should (one-window-p)))
        (kill-buffer buffer)))))

(ert-deftest tuned-tel-mode-lean-name-is-what-tel-emits ()
  (let ((tel (tuned-tel-mode--program)))
    (skip-unless (and tel (not (eq system-type 'windows-nt))))
    (with-temp-buffer
      (let ((process-environment
             (cons (concat "TEL_EMACS=" (expand-file-name invocation-name
                                                          invocation-directory))
                   process-environment)))
        (should (eql 0 (call-process tel nil t nil "emit"
                                     tuned-tel-mode-tests--source))))
      (dolist (name '("tuned-tel-mode--role"
                      "tel-mode-tactic-only-heads-a-proof"))
        (goto-char (point-min))
        (should (re-search-forward
                 (format "^\\(?:theorem\\|def\\) %s[ \n]"
                         (tuned-tel-mode--lean-name name))
                 nil t))))))

(provide 'tuned-tel-mode-tests)
;;; tuned-tel-mode-tests.el ends here
