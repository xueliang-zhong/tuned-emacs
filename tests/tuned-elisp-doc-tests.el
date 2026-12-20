;;; tuned-elisp-doc-tests.el --- tests for the note in Emacs Lisp -*- lexical-binding: t; -*-

;; Run: emacs -Q --batch -L lisp -L tests -l tests/tuned-elisp-doc-tests.el -f ert-run-tests-batch-and-exit

;;; Code:

(setq load-prefer-newer t)

(require 'ert)
(require 'cl-lib)
(require 'tuned-elisp-doc)
(require 'tuned-lean-doc)

(defun tuned-elisp-doc-tests--function (first &optional _second)
  "Return FIRST as it is, with `car' left alone.
A second line that no note shows."
  first)

(defvar tuned-elisp-doc-tests--variable nil
  "A variable of these tests.")

(defmacro tuned-elisp-doc-tests--in (text &rest body)
  "Run BODY in an Emacs Lisp buffer of TEXT, point where TEXT has `¦'."
  (declare (indent 1))
  `(with-temp-buffer
     (delay-mode-hooks (emacs-lisp-mode))
     (insert ,text)
     (goto-char (point-min))
     (search-forward "¦")
     (delete-char -1)
     (syntax-ppss-flush-cache (point-min))
     ,@body))

(defun tuned-elisp-doc-tests--label (text)
  "Return what the note says the symbol at `¦' in TEXT is, or nil."
  (tuned-elisp-doc-tests--in text
    (when-let* ((found (tuned-elisp-doc--at)))
      (car (nth 2 found)))))

(ert-deftest tuned-elisp-doc-note-of-a-function ()
  "The note has the name, the arguments and the first line."
  (tuned-elisp-doc-tests--in "(tuned-elisp-doc-¦tests--function 1)"
    (pcase-let ((`(,span ,name ,note) (tuned-elisp-doc--at)))
      (should (equal (buffer-substring (car span) (cdr span)) name))
      (should (equal name "tuned-elisp-doc-tests--function"))
      (let ((body (tuned-elisp-doc--body name note)))
        (should (string-match-p "function\n" body))
        (should (string-match-p "FIRST &optional" body))
        (should (string-match-p "Return FIRST as it is" body))
        (should-not (string-match-p "second line" body))
        (should (string-match-p "K: the full documentation\\'" body))))))

(ert-deftest tuned-elisp-doc-note-follows-the-place ()
  "The same name is a function or a variable by where it stands."
  ;; `list' as a parameter is not the function `list'.
  (should-not (tuned-elisp-doc-tests--label "(length li¦st)"))
  (should (equal (tuned-elisp-doc-tests--label "(li¦st 1)") "function"))
  (should (equal (tuned-elisp-doc-tests--label "(mapcar #'li¦st x)") "function"))
  (should (equal (tuned-elisp-doc-tests--label "(add-hook 'x 'li¦st)")
                 "function"))
  (should (equal (tuned-elisp-doc-tests--label "(defun li¦st ())") "function"))
  (should (equal (tuned-elisp-doc-tests--label ";; see `li¦st'") "function"))
  (should (equal (tuned-elisp-doc-tests--label
                  "(f tuned-elisp-doc-tests--var¦iable)")
                 "variable"))
  (should (equal (tuned-elisp-doc-tests--label "(f fill-col¦umn)")
                 "user option"))
  (should (equal (tuned-elisp-doc-tests--label "(wh¦en x y)") "macro"))
  (should (equal (tuned-elisp-doc-tests--label "(i¦f x y)") "special form")))

(ert-deftest tuned-elisp-doc-note-only-on-a-documented-symbol ()
  "No note on an unknown name, nor just after a symbol."
  (should-not (tuned-elisp-doc-tests--label "(tuned-no-such-th¦ing)"))
  (should-not (tuned-elisp-doc-tests--label "(car¦)"))
  (should-not (tuned-elisp-doc-tests--label "¦ (car x)")))

(ert-deftest tuned-elisp-doc-symbol-keeps-its-whole-name ()
  "`let*' is not `let', and a full stop is not part of a name."
  (tuned-elisp-doc-tests--in "(le¦t* ())"
    (should (eq (car (tuned-elisp-doc--symbol)) 'let*)))
  (tuned-elisp-doc-tests--in "(strin¦g< a b)"
    (should (eq (car (tuned-elisp-doc--symbol)) 'string<)))
  (tuned-elisp-doc-tests--in ";; Calls ca¦r."
    (should (eq (car (tuned-elisp-doc--symbol)) 'car))))

(ert-deftest tuned-elisp-doc-lookup-describes-the-symbol ()
  "`K' describes a known symbol, and hands the rest to `tuned-lookup'."
  (let (described looked)
    (cl-letf (((symbol-function 'describe-symbol)
               (lambda (symbol)
                 (should help-window-select)
                 (push symbol described)))
              ((symbol-function 'tuned-lookup)
               (lambda (&optional _) (push t looked))))
      (tuned-elisp-doc-tests--in "(le¦t* ())"
        (tuned-elisp-doc-lookup))
      (should (equal described '(let*)))
      (should-not looked)
      (tuned-elisp-doc-tests--in ";; tuned-no-such-wo¦rd"
        (tuned-elisp-doc-lookup))
      (should (equal looked '(t))))))

(ert-deftest tuned-elisp-doc-setup-sets-k-and-waits ()
  "Opening a buffer sets `K' at once and loads the note only when idle."
  (let (timers)
    (cl-letf (((symbol-function 'run-with-idle-timer)
               (lambda (_ _ f &rest args) (push (cons f args) timers))))
      (with-temp-buffer
        (rename-buffer "tuned-elisp-doc-setup.el" t)
        (let ((noninteractive nil))
          (delay-mode-hooks (emacs-lisp-mode))
          (tuned-elisp-doc-setup))
        (should (eq (buffer-local-value 'evil-lookup-func (current-buffer))
                    #'tuned-elisp-doc-lookup))
        (should (equal timers (list (list #'tuned-elisp-doc--enable
                                          (current-buffer)))))
        (should-not tuned-elisp-doc-hover-mode))
      ;; A hidden buffer gets no note.
      (setq timers nil)
      (with-temp-buffer
        (let ((noninteractive nil))
          (tuned-elisp-doc-setup))
        (should-not timers)))))

(ert-deftest tuned-elisp-doc-note-comes-with-a-rest ()
  "The mode shows the note through the Lean popup's machine."
  (tuned-elisp-doc-tests--in "(ca¦r x)"
    (tuned-elisp-doc-hover-mode 1)
    (let ((tuned-lean-doc--hover nil)
          (place 'here)
          shown hidden timers)
      (cl-letf (((symbol-function 'tuned-lean-doc--hover-ok) (lambda () t))
                ((symbol-function 'tuned-lean-doc--hover-place)
                 (lambda (&rest _) place))
                ((symbol-function 'tuned-lean-doc--hover-show)
                 (lambda (name _) (push name shown)))
                ((symbol-function 'tuned-lean-doc--hover-hide)
                 (lambda () (push t hidden)))
                ((symbol-function 'run-with-idle-timer)
                 (lambda (_ _ f &rest args) (push (cons f args) timers) 'timer))
                ((symbol-function 'window-buffer)
                 (let ((buffer (current-buffer)))
                   (lambda (&rest _) buffer)))
                ((symbol-function 'cancel-timer) #'ignore))
        (let ((rest (lambda () (let ((timer (pop timers)))
                                 (apply (car timer) (cdr timer))))))
          (tuned-lean-doc--hover-command)
          (funcall rest)
          (should (equal shown '("car")))
          ;; A scroll moves the word: the note goes, and a rest brings it back.
          (setq place 'elsewhere)
          (tuned-lean-doc--hover-check)
          (should (equal hidden '(t)))
          (funcall rest)
          (should (equal shown '("car" "car")))
          (tuned-elisp-doc-hover-mode -1)
          (should (equal hidden '(t t))))))
    (should-not tuned-lean-doc-hover-mode)
    (should (eq tuned-lean-doc-hover-at-function #'tuned-lean-doc--hover-at))))

(ert-deftest tuned-elisp-doc-note-shows-in-the-echo-area ()
  "The note is one line in the echo area, in a graphic display too."
  (let (said)
    (cl-letf (((symbol-function 'display-graphic-p) (lambda (&rest _) t))
              ((symbol-function 'message)
               (lambda (format &rest args)
                 (let ((text (apply #'format format args)))
                   (push text said)
                   text))))
      (tuned-elisp-doc-tests--in "(ca¦r x)"
        (tuned-elisp-doc-hover-mode 1)
        (should (eq tuned-lean-doc-hover-display 'echo))
        (let (tuned-lean-doc--hover-text)
          (pcase-let ((`(,_ ,name ,note) (tuned-elisp-doc--at)))
            (tuned-lean-doc--hover-show name note))))
      (should (= (length said) 1))
      (should (string-prefix-p "car " (car said)))
      (should-not (string-match-p "\n" (car said))))))

(provide 'tuned-elisp-doc-tests)
;;; tuned-elisp-doc-tests.el ends here
