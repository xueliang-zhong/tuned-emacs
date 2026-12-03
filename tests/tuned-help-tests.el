;;; tuned-help-tests.el --- tests for the ? key and its help menu -*- lexical-binding: t; -*-

;; Run: emacs -Q --batch -L tuned-emacs/lisp -L tuned-emacs/tests \
;;        -l tuned-emacs/tests/tuned-help-tests.el -f ert-run-tests-batch-and-exit

(require 'ert)
(require 'cl-lib)
(require 'tuned-help)

(defun tuned-help-tests--keys (map)
  "The (KEY . COMMAND) pairs `tuned-help--collect' finds with MAP as the buffer's keys."
  (with-temp-buffer
    (use-local-map map)
    (tuned-help--collect)))

(ert-deftest tuned-help-lists-the-buffers-own-commands ()
  "A key bound in the buffer's map is listed with its command."
  (let ((map (make-sparse-keymap)))
    (define-key map "a" #'forward-char)
    (define-key map "x" #'undo)
    (should (equal '(("a" . forward-char) ("x" . undo))
                   (tuned-help-tests--keys map)))))

(ert-deftest tuned-help-leaves-out-the-keys-the-menu-uses ()
  "q and ? are not listed: the menu uses them.  C-g and ESC are not printable."
  (let ((map (make-sparse-keymap)))
    (define-key map "q" #'quit-window)
    (define-key map "?" #'tuned-help)
    (define-key map (kbd "C-g") #'ignore)
    (define-key map (kbd "ESC") #'ignore)
    (define-key map "b" #'backward-char)
    (should (equal '(("b" . backward-char)) (tuned-help-tests--keys map)))))

(ert-deftest tuned-help-skips-self-insert-and-non-commands ()
  "Typing keys and lambdas are not menu entries."
  (let ((map (make-sparse-keymap)))
    (define-key map "z" #'self-insert-command)
    (define-key map "y" (lambda () (interactive) nil))
    (define-key map "k" #'undo)
    (should (equal '(("k" . undo)) (tuned-help-tests--keys map)))))

(ert-deftest tuned-help-first-map-wins ()
  "A buffer's own key beats the shared one bound to the same key."
  (let ((own (make-sparse-keymap))
        (shared (make-sparse-keymap)))
    (define-key own "r" #'revert-buffer)
    (define-key shared "r" #'undo)
    (set-keymap-parent own shared)
    (should (equal '(("r" . revert-buffer)) (tuned-help-tests--keys own)))))

(defun tuned-help-tests--leave-transient ()
  "Forget an open transient.  Batch Emacs has no command loop to quit it."
  (setq transient--prefix nil
        overriding-terminal-local-map nil)
  (transient--stack-zap))

(ert-deftest tuned-help-setup-children-has-a-key-per-entry ()
  "The menu's children: a suffix for each key, all in one column."
  (let ((tuned-help--entries '(("a" . forward-char) ("x" . undo))))
    (let ((children (tuned-help--setup-children nil)))
      (should (= 2 (length children))))))

(ert-deftest tuned-help-menu-renders ()
  "The menu opens for a buffer's keys without an error."
  (let ((tuned-help--entries '(("a" . forward-char) ("x" . undo))))
    (unwind-protect
        (progn (transient-setup 'tuned-help-menu)
               (should (transient-active-prefix)))
      (tuned-help-tests--leave-transient))))

(ert-deftest tuned-help-bind-puts-the-key-in-the-map ()
  "tuned-help-bind binds ? to tuned-help in the map."
  (let ((map (make-sparse-keymap)))
    (tuned-help-bind map)
    (should (eq 'tuned-help (lookup-key map "?")))))

(ert-deftest tuned-help-escape-leaves-a-transient ()
  "A single ESC leaves a transient, as C-g does."
  (should (eq 'transient-quit-one (lookup-key transient-base-map (kbd "<escape>"))))
  (should (eq 'transient-quit-one (lookup-key transient-base-map (kbd "C-g")))))

;;; The written menus

(ert-deftest tuned-help-written-menus-have-sound-keys ()
  "In every written menu, each key is printable, unique and not one the menu uses."
  (dolist (entry tuned-help--menu-specs)
    (let ((seen nil))
      (dolist (group (cdr entry))
        (dolist (spec (cdr group))
          (let ((key (nth 0 spec)))
            (should (stringp key))
            ;; A single printable key, or a control key such as C-k.
            (should (or (= 1 (length key)) (string-match-p "\\`C-.\\'" key)))
            (should-not (member key tuned-help--reserved))
            (should-not (member key seen))
            (push key seen))))
      (should seen))))

(ert-deftest tuned-help-written-menus-name-real-commands ()
  "Each written menu entry names a command, with a description."
  (dolist (entry tuned-help--menu-specs)
    (dolist (group (cdr entry))
      (should (stringp (car group)))
      (dolist (spec (cdr group))
        (should (stringp (nth 1 spec)))
        (should (symbolp (nth 2 spec)))))))

(ert-deftest tuned-help-noise-is-never-listed ()
  "Argument commands are not in the automatic menu."
  (let ((map (make-sparse-keymap)))
    (define-key map "1" #'digit-argument)
    (define-key map "-" #'negative-argument)
    (define-key map "k" #'undo)
    (should (equal '(("k" . undo)) (tuned-help-tests--keys map)))))

(ert-deftest tuned-help-columns-stay-within-the-frame-height ()
  "A written menu is split into columns no taller than the limit, unless one group alone is."
  (dolist (entry tuned-help--menu-specs)
    (dolist (column (tuned-help--columns (cdr entry)))
      (let ((rows (apply #'+ (mapcar (lambda (g) (1+ (length (cdr g)))) column))))
        (should (or (<= rows tuned-help-menu-column-rows)
                    (= 1 (length column))))))))

(ert-deftest tuned-help-columns-keep-every-group-once ()
  "Packing a menu into columns keeps all its groups, in order."
  (let* ((groups (mapcar (lambda (n) (cons (format "G%d" n)
                                          (make-list 10 '("k" "d" ignore))))
                         (number-sequence 1 7)))
         (packed (apply #'append (tuned-help--columns groups))))
    (should (equal groups packed))))

(defvar tuned-help-tests--ran nil)
(defun tuned-help-tests--record ()
  "A test command that records it ran."
  (interactive)
  (setq tuned-help-tests--ran t))

(ert-deftest tuned-help-choose-runs-the-picked-command ()
  "The completion list offers each key and runs the one picked."
  (let ((items (list (list "G" "a" "Record" 'tuned-help-tests--record)
                     (list "G" "b" "Other" 'ignore)))
        (offered nil))
    (setq tuned-help-tests--ran nil)
    (cl-letf (((symbol-function 'completing-read)
               (lambda (_prompt table &rest _)
                 (setq offered (length table))
                 (car (car table)))))
      (tuned-help--choose items))
    (should (= 2 offered))
    (should tuned-help-tests--ran)))

(ert-deftest tuned-help-many-keys-are-completed-not-transient ()
  "Past `tuned-help-menu-max-keys' keys, ? uses the completion list."
  (let ((tuned-help-menu-max-keys 2)
        (tuned-help--entries nil)
        (chosen nil))
    (cl-letf (((symbol-function 'tuned-help--collect)
               (lambda () '(("a" . forward-char) ("b" . backward-char) ("c" . undo))))
              ((symbol-function 'tuned-help--choose)
               (lambda (items) (setq chosen (length items))))
              ((symbol-function 'transient-setup)
               (lambda (&rest _) (setq chosen 'transient))))
      (tuned-help))
    (should (= 3 chosen))))

(provide 'tuned-help-tests)
;;; tuned-help-tests.el ends here
