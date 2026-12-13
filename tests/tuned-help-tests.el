;;; tuned-help-tests.el --- tests for the ? key and its help menu -*- lexical-binding: t; -*-

;; Run: emacs -Q --batch -L tuned-emacs/lisp -L tuned-emacs/tests \
;;        -l tuned-emacs/tests/tuned-help-tests.el -f ert-run-tests-batch-and-exit

(require 'ert)
(require 'cl-lib)
(require 'tuned-help)

(define-derived-mode tuned-help-tests-mode fundamental-mode "Help-Test"
  "A mode with a written help list, for the tests.")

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

(ert-deftest tuned-help-bind-puts-the-key-in-the-map ()
  "tuned-help-bind binds ? to tuned-help in the map."
  (let ((map (make-sparse-keymap)))
    (tuned-help-bind map)
    (should (eq 'tuned-help (lookup-key map "?")))))

;;; The written menus

(ert-deftest tuned-help-written-menus-have-sound-keys ()
  "In every written menu, each key is printable, unique and not one the menu uses."
  (dolist (entry tuned-help--menu-specs)
    (let ((seen nil))
      (dolist (group (cdr entry))
        (dolist (spec (cdr group))
          (let ((key (nth 0 spec)))
            (should (stringp key))
            ;; A single printable key, a control key such as C-k, or RET or TAB.
            (should (or (= 1 (length key)) (string-match-p "\\`C-.\\'" key)
                        (member key tuned-help--named-keys)))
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
        ;; A string, or a function that gives one when ? is pressed.
        (should (or (stringp (nth 1 spec)) (functionp (nth 1 spec))))
        (should (stringp (tuned-help--spec-description (nth 1 spec))))
        (should (symbolp (nth 2 spec)))))))

(ert-deftest tuned-help-description-can-follow-where-the-key-is-used ()
  "A description given as a function is read when ? is pressed."
  (let* ((where "left")
         (items (tuned-help--written-items
                 `(("G" ("h" ,(lambda () (concat "on the " where)) ignore))))))
    (should (equal "on the left" (nth 2 (car items))))
    (setq where "right")
    (should (equal "on the right"
                   (nth 2 (car (tuned-help--written-items
                                `(("G" ("h" ,(lambda () (concat "on the " where)) ignore))))))))))

(ert-deftest tuned-help-noise-is-never-listed ()
  "Argument commands are not in the automatic menu."
  (let ((map (make-sparse-keymap)))
    (define-key map "1" #'digit-argument)
    (define-key map "-" #'negative-argument)
    (define-key map "k" #'undo)
    (should (equal '(("k" . undo)) (tuned-help-tests--keys map)))))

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
                 (setq offered (length (all-completions "" table)))
                 (car (all-completions "" table)))))
      (tuned-help--choose items))
    (should (= 2 offered))
    (should tuned-help-tests--ran)))

(ert-deftest tuned-help-completion-keeps-the-written-order ()
  "The labels are offered in the order the groups were written, not sorted."
  (let ((items (list (list "Zeta" "z" "Last key" 'ignore)
                     (list "Alpha" "a" "First key" 'ignore)))
        (offered nil))
    (cl-letf (((symbol-function 'completing-read)
               (lambda (_prompt table &rest _)
                 (setq offered (all-completions "" table))
                 (car offered))))
      (tuned-help--choose items))
    (should (string-match-p "Zeta" (car offered)))
    (should (string-match-p "Alpha" (cadr offered)))))

(ert-deftest tuned-help-lists-written-keys-for-a-written-mode ()
  "A mode with a written list offers exactly its written keys."
  (let ((tuned-help--menu-specs
         '((tuned-help-tests-mode ("G" ("a" "First" ignore) ("x" "Second" ignore))))))
    (with-temp-buffer
      (tuned-help-tests-mode)
      (let ((offered nil))
        (cl-letf (((symbol-function 'completing-read)
                   (lambda (_p table &rest _) (setq offered (all-completions "" table))
                     (car offered))))
          (tuned-help))
        (should (= 2 (length offered)))))))

;;; ? in every tuned-emacs buffer

(defun tuned-help-tests--tuned-modes ()
  "The (MODE . FEATURE) pairs of the major modes defined in tuned-emacs/lisp.
Found by reading the sources, so a new mode is checked without a list to
keep up to date."
  (let ((dir (file-name-directory (locate-library "tuned-help")))
        modes)
    (dolist (file (directory-files dir t "\\`tuned-.*\\.el\\'"))
      (with-temp-buffer
        (insert-file-contents file)
        (while (re-search-forward
                "^(define-derived-mode \\(tuned-[-a-z]+-mode\\)" nil t)
          (push (cons (intern (match-string 1)) (intern (file-name-base file)))
                modes))))
    (nreverse modes)))

(ert-deftest tuned-help-every-tuned-mode-binds-the-help-key ()
  "? opens the help in the buffer of every tuned-emacs major mode.
Home is the exception: its ? is the \"Universal Key Bindings Help\" link,
bound in its buffer."
  (let ((modes (tuned-help-tests--tuned-modes)))
    (should (assq 'tuned-dired-mode modes))
    (dolist (entry modes)
      (require (cdr entry))
      (let ((mode (car entry)))
        (if (eq mode 'tuned-home-mode)
            (should (equal '("?" "Universal Key Bindings Help"
                             tuned-describe-all-key-bindings)
                           (assoc "?" (symbol-value 'tuned-home--start-actions))))
          (should (eq 'tuned-help
                      (keymap-lookup (symbol-value (intern (format "%s-map" mode)))
                                     "?"))))))))

(ert-deftest tuned-help-does-not-list-a-shadowed-command ()
  "A buffer's prefix or lambda hides the shared map's command for that key."
  (dolist (local-binding (list (make-sparse-keymap) (lambda () (interactive))))
    (with-temp-buffer
      (let ((local (make-sparse-keymap))
            (shared (make-sparse-keymap)))
        (define-key local "g" local-binding)
        (define-key shared "g" #'forward-char)
        (define-key shared "j" #'forward-line)
        (use-local-map (make-composed-keymap local shared))
        (let ((entries (tuned-help--collect)))
          (should-not (assoc "g" entries))
          (should (eq (cdr (assoc "j" entries)) #'forward-line)))))))

(provide 'tuned-help-tests)
;;; tuned-help-tests.el ends here
