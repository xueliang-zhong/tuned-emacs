;;; tuned-tel-mode-tests.el --- tests for tel forms in Emacs Lisp -*- lexical-binding: t; -*-

;; The mode reads its own source in several of these: it holds tel forms of
;; every kind it has to know about.

(require 'ert)
(require 'cl-lib)
(require 'imenu)
;; A checkout may hold byte code older than its source.
(setq load-prefer-newer t)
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

(ert-deftest tuned-tel-mode-knows-the-words-inside-a-proof ()
  (tuned-tel-mode-tests--with
      "(tel-theorem two ((n nat))
  :by ((have h (divides 1 n) :by (simp (<- one)))
       (cases z ((inl c0) (grind)) ((inr c1) (grind)))))
"
    (should (eq (tuned-tel-mode-tests--face "((" "inl")
                'tuned-tel-mode-constructor))
    (should (eq (tuned-tel-mode-tests--face "((" "inr")
                'tuned-tel-mode-constructor))
    (should (eq (tuned-tel-mode-tests--face "(" "divides")
                'tuned-tel-mode-operator))
    (should (eq (tuned-tel-mode-tests--face "(" "<-")
                'tuned-tel-mode-option))
    (goto-char (point-min))
    (search-forward "((in")
    (should (equal (tuned-tel-mode--target) '(lean . "Or.inl")))
    (should (string-match-p "left side" (nth 2 (tuned-tel-mode--at))))))

(ert-deftest tuned-tel-mode-knows-the-example-options ()
  ;; Spoken by examples/handshaking.el and examples/triangle-sum.el of
  ;; theorems-in-emacs-lisp.
  (tuned-tel-mode-tests--with
      "(tel-theorem t ((xs (list nat)) (a nat) (b nat) (c nat))
  :prop (implies (= a 0) (= b 0) (= c 0) :then (= (+ a b c) 0))
  :by ((intro ha hb hc)
       (have p :from (parity xs))
       (omega)))
"
    (should (eq (tuned-tel-mode-tests--face "" ":then")
                'tuned-tel-mode-option))
    (should (eq (tuned-tel-mode-tests--face "" ":from")
                'tuned-tel-mode-option))
    (goto-char (point-min))
    (search-forward ":fro")
    (should (string-match-p "earlier fact"
                            (nth 2 (tuned-tel-mode--at))))))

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
    (should (equal (tuned-tel-mode--target)
                   '(lean . "Lean.Parser.Tactic.grind")))
    (goto-char (point-min))
    (search-forward "(n na")
    (should (equal (tuned-tel-mode--target) '(lean . "Nat")))
    ;; `exists' in a statement is not the tactic, and `left' is a function.
    (goto-char (point-min))
    (search-forward "(exis")
    (cl-letf (((symbol-function 'tuned-tel-mode--documents)
               (lambda () '("x"))))
      (should (equal (tuned-tel-mode--target) '(tel . "exists"))))
    (goto-char (point-min))
    (search-forward "lef")
    (should-not (tuned-tel-mode--target))))

(ert-deftest tuned-tel-mode-note-says-what-a-word-is-and-what-k-opens ()
  (cl-letf (((symbol-function 'tuned-tel-mode--documents) (lambda () '("x"))))
    (tuned-tel-mode-tests--with tuned-tel-mode-tests--text
      (search-forward "(gri")
      (pcase-let ((`(,span ,word ,note) (tuned-tel-mode--at)))
        (should (equal (buffer-substring (car span) (cdr span)) "grind"))
        (should (equal word "grind"))
        (should (string-match-p "automation" note))
        (should (string-suffix-p "K: Lean manual" note)))
      (goto-char (point-min))
      (search-forward ":pro")
      (should (string-suffix-p "K: tel's documentation"
                               (nth 2 (tuned-tel-mode--at))))
      (goto-char (point-min))
      (search-forward "lef")
      (should-not (tuned-tel-mode--at)))))

(ert-deftest tuned-tel-mode-note-comes-before-the-elisp-one ()
  (require 'tuned-elisp-doc)
  (tuned-tel-mode-tests--with tuned-tel-mode-tests--text
    (search-forward "((gri")
    (pcase-let ((`(,_ ,name ,note) (tuned-elisp-doc--at)))
      (should (equal (tuned-elisp-doc--body name note) note))
      (should (string-prefix-p "grind" note)))
    (tuned-tel-mode -1)
    (should-not (tuned-elisp-doc--at))))

(ert-deftest tuned-tel-mode-eldoc-gives-way-only-on-words-of-tel ()
  (tuned-tel-mode-tests--with tuned-tel-mode-tests--text
    (setq-local tuned-lean-doc-hover-mode t)
    (search-forward "((gri")
    (should (eq (funcall eldoc-documentation-strategy) t))
    (goto-char (point-min))
    (search-forward "lef")
    (should-not (tuned-tel-mode--quiet-eldoc))
    (search-forward "((gri")
    (tuned-tel-mode -1)
    (should-not (advice-function-member-p #'tuned-tel-mode--quiet-eldoc
                                          eldoc-documentation-strategy))))

(ert-deftest tuned-tel-mode-note-fits-a-line ()
  (dolist (entry (append (tuned-tel-mode--tactic-help)
                         (tuned-tel-mode--constructor-help)
                         (tuned-tel-mode--word-help)))
    (should (< (+ (length (car entry)) (length (cdr entry))) 75))))

(ert-deftest tuned-tel-mode-k-finds-the-row-of-a-table-first ()
  (let ((file (make-temp-file "tel-doc" nil ".md")))
    (unwind-protect
        (progn
          (write-region "Put `(hole)` here.\n| `(hole)` | Show the goal |\n"
                        nil file nil 'silent)
          (with-temp-buffer
            (insert-file-contents file)
            (goto-char (cdr (tuned-tel-mode--find "hole" (list file))))
            (should (looking-at-p "| `(hole)`")))
          (should-not (tuned-tel-mode--find "omega" (list file))))
      (delete-file file))))

(ert-deftest tuned-tel-mode-documents-mention-every-word ()
  (let ((files (tuned-tel-mode--documents)))
    (skip-unless files)
    (should-not
     (seq-remove (lambda (word) (tuned-tel-mode--find word files))
                 (mapcar #'car (append (tuned-tel-mode--tactic-help)
                                       (tuned-tel-mode--word-help)))))))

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
