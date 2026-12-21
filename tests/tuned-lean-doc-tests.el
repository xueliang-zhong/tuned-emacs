;;; tuned-lean-doc-tests.el --- tests for K in Lean files -*- lexical-binding: t; -*-

;; Run: emacs -Q --batch -L lisp -L tests -l tests/tuned-lean-doc-tests.el -f ert-run-tests-batch-and-exit
;;
;; No Lean toolchain is needed: the processes are replaced.

;;; Code:

(setq load-prefer-newer t)

(require 'ert)
(require 'cl-lib)
(require 'tuned-lean)
(require 'tuned-lean-doc)

(defmacro tuned-lean-doc-tests--with (runs &rest body)
  "Run BODY with a fresh state and table directory.
Each process started is pushed on RUNS as its plist instead."
  (declare (indent 1))
  `(let ((tuned-lean-doc-directory
          (file-name-as-directory (make-temp-file "tuned-lean-doc" t)))
         (tuned-lean-doc--tables (make-hash-table :test #'equal))
         (tuned-lean-doc--state nil)
         (tuned-lean-doc--request 0)
         (tuned-lean-doc--history nil)
         (tuned-lean-doc--web nil)
         (tuned-lean-doc--manuals (make-hash-table :test #'equal))
         ,runs)
     (unwind-protect
         (cl-letf (((symbol-function 'tuned-async-run)
                    (lambda (&rest args) (push args ,runs) nil))
                   ((symbol-function 'tuned-lean-doc--program)
                    (lambda () "lean"))
                   ((symbol-function 'tuned-lean-doc--version)
                    (lambda (prefix) prefix)))
           ,@body)
       (dolist (buffer (buffer-list))
         (when (string-prefix-p "*lookup: lean " (buffer-name buffer))
           (kill-buffer buffer)))
       (delete-directory tuned-lean-doc-directory t))))

(defun tuned-lean-doc-tests--finish (run output &optional code)
  "End the process RUN with OUTPUT and exit CODE."
  (funcall (plist-get run :on-done) output (or code 0)))

(defun tuned-lean-doc-tests--write (run)
  "Do what the export process RUN does, then end it."
  (with-temp-file (car (last (plist-get run :command)))
    (insert "[\"term\",\"have\",\"T.have\",\"Term have.\"]\n"
            "[\"tactic\",\"have\",\"Tac.have\",\"Tactic have.\"]\n"
            "[\"command\",\"#check\",\"C.check\",\"\"]\n"))
  (tuned-lean-doc-tests--finish run ""))

(ert-deftest tuned-lean-doc-k-is-bound-in-lean-files ()
  "`K' in a Lean buffer is `tuned-lean-doc'."
  (with-temp-buffer
    (tuned-lean-mode)
    (should (eq evil-lookup-func #'tuned-lean-doc))))

(ert-deftest tuned-lean-doc-first-k-writes-the-table-then-shows ()
  "The table is written once, and the entry of the place comes first."
  (tuned-lean-doc-tests--with runs
    (with-temp-buffer
      (insert "theorem t : True := by\n  have h := 1")
      (search-backward "ave")
      (tuned-lean-doc)
      (tuned-lean-doc-tests--finish (pop runs) "/toolchain\n")
      (tuned-lean-doc-tests--write (pop runs)))
    (with-current-buffer "*lookup: lean have*"
      (goto-char (point-min))
      (should (looking-at "tactic  have"))
      (should (search-forward "Term have." nil t)))
    ;; The second time only the toolchain is asked for.
    (with-temp-buffer
      (insert "have")
      (backward-char)
      (tuned-lean-doc)
      (tuned-lean-doc-tests--finish (pop runs) "/toolchain\n")
      (should-not runs))))

(ert-deftest tuned-lean-doc-only-the-last-k-is-answered ()
  "An older `K' whose toolchain comes late is dropped."
  (tuned-lean-doc-tests--with runs
    (with-temp-buffer
      (insert "have")
      (backward-char)
      (tuned-lean-doc)
      (tuned-lean-doc)
      (tuned-lean-doc-tests--finish (cadr runs) "/old\n")
      (should (= (length runs) 2)))))

(ert-deftest tuned-lean-doc-a-failed-table-is-written-again ()
  "A failed export leaves no file and does not stop the next one."
  (tuned-lean-doc-tests--with runs
    (with-temp-buffer
      (insert "have")
      (backward-char)
      (tuned-lean-doc)
      (tuned-lean-doc-tests--finish (pop runs) "/toolchain\n")
      (tuned-lean-doc-tests--finish (pop runs) "boom" 1)
      (should-not (directory-files tuned-lean-doc-directory nil "[^.]"))
      (tuned-lean-doc)
      (tuned-lean-doc-tests--finish (pop runs) "/toolchain\n")
      (should (member "--run" (plist-get (car runs) :command))))))

(ert-deftest tuned-lean-doc-guesses-the-category ()
  "The category at point orders the entries."
  (with-temp-buffer
    (insert "def f := g\ntheorem t : p := by\n  exact h\n@[simp] def g := 1\n")
    (tuned-lean-mode)
    (pcase-dolist (`(,text . ,category)
                   '(("def" . "command") ("g\n" . "term") ("exact" . "tactic")
                     ("simp" . "attr")))
      (goto-char (point-min))
      (search-forward text)
      (goto-char (match-beginning 0))
      (should (equal (tuned-lean-doc--category) category)))))

(ert-deftest tuned-lean-doc-colors-markdown ()
  "Code gets Lean colors and loses its marks."
  (let ((text (tuned-lean-doc--markdown
               "Use `by` or\n* **one**\n## Head\n```lean\ndef f := 1\n```")))
    (should (equal (substring-no-properties text)
                   "Use by or\n• one\nHead\n    def f := 1"))
    (should (memq 'font-lock-keyword-face
                  (ensure-list (get-text-property
                                (string-search "by" text) 'face text))))
    (should (memq 'font-lock-keyword-face
                  (ensure-list (get-text-property
                                (string-search "def" text) 'face text))))))

(ert-deftest tuned-lean-doc-page-wraps-long-lines ()
  "The page wraps even where the default is to truncate."
  (tuned-lean-doc-tests--with runs
    (let ((old (default-value 'truncate-lines)))
      (unwind-protect
          (progn
            (setq-default truncate-lines t)
            (with-temp-buffer
              (insert "have")
              (backward-char)
              (tuned-lean-doc)
              (tuned-lean-doc-tests--finish (pop runs) "/toolchain\n")
              (tuned-lean-doc-tests--write (pop runs)))
            (with-current-buffer "*lookup: lean have*"
              (should-not truncate-lines)
              (should word-wrap)))
        (setq-default truncate-lines old)))))

(defun tuned-lean-doc-tests--open (runs-symbol)
  "Press `K' on `have' and finish the processes pushed on RUNS-SYMBOL."
  (with-temp-buffer
    (insert "have")
    (backward-char)
    (tuned-lean-doc)
    (tuned-lean-doc-tests--finish (pop (symbol-value runs-symbol))
                                  "/toolchain\n")
    (when (symbol-value runs-symbol)
      (tuned-lean-doc-tests--write (pop (symbol-value runs-symbol))))))

(defvar tuned-lean-doc-tests--runs nil)

(ert-deftest tuned-lean-doc-k-on-a-page-follows-and-goes-back ()
  "`K' on a word of a page opens it in the same buffer; back returns."
  (tuned-lean-doc-tests--with runs
    (setq tuned-lean-doc-tests--runs nil)
    (cl-letf (((symbol-function 'tuned-async-run)
               (lambda (&rest args) (push args tuned-lean-doc-tests--runs) nil)))
      (tuned-lean-doc-tests--open 'tuned-lean-doc-tests--runs))
    (with-temp-file (tuned-lean-doc--file "/toolchain")
      (insert "[\"tactic\",\"have\",\"T.have\",\"See simp here.\"]\n"
              "[\"tactic\",\"simp\",\"T.simp\",\"Simplify.\"]\n"))
    (clrhash tuned-lean-doc--tables)
    (tuned-lean-doc--render)
    (let ((buffer (get-buffer "*lookup: lean have*")))
      (with-current-buffer buffer
        (search-forward "sim")
        (let ((point (point)))
          (tuned-lean-doc-follow)
          (should (equal (buffer-name) "*lookup: lean simp*"))
          (should (string-search "Simplify." (buffer-string)))
          ;; A word without documentation changes nothing.
          (goto-char (point-min))
          (search-forward "Simpl")
          (tuned-lean-doc-follow)
          (should (equal (buffer-name) "*lookup: lean simp*"))
          (should (= (length (plist-get tuned-lean-doc--history :back)) 1))
          (tuned-lean-doc-back)
          (should (equal (buffer-name) "*lookup: lean have*"))
          (should (= (point) point))
          (should-error (tuned-lean-doc-back) :type 'user-error))))))

(ert-deftest tuned-lean-doc-page-keys ()
  "`K' and \\`C-o' are bound on a page."
  (should (eq (keymap-lookup tuned-lean-doc-mode-map "K")
              #'tuned-lean-doc-follow))
  (should (eq (keymap-lookup tuned-lean-doc-mode-map "C-o")
              #'tuned-lean-doc-back)))

(ert-deftest tuned-lean-doc-lowers-subscripts ()
  "A subscript letter is drawn as a plain one and stays in the text."
  (with-temp-buffer
    (insert "hₙ h₁")
    (tuned-lean-doc--lower-subscripts)
    (should (equal (buffer-string) "hₙ h₁"))
    (should (member "n" (get-text-property 2 'display)))
    (should-not (get-text-property 5 'display))))

(ert-deftest tuned-lean-doc-joins-hard-wrapped-lines ()
  "A paragraph and an item are one line each; code and colons are kept."
  (should (equal (substring-no-properties
                  (tuned-lean-doc--markdown
                   (concat "Use `a\nb` to simplify the\nmain goal.\n\n"
                           "* one\n  more\n* two\nExample:\nhere\n"
                           "```\nx\ny\n```")))
                 (concat "Use a b to simplify the main goal.\n\n"
                         "• one more\n• two Example:\nhere\n    x\n    y"))))

(ert-deftest tuned-lean-doc-a-touched-script-keeps-the-table ()
  "A checkout changes the time of the export program, not the table's name."
  (let ((tuned-lean-doc--script (make-temp-file "tuned-export")))
    (unwind-protect
        (let ((name (tuned-lean-doc--file "v")))
          (set-file-times tuned-lean-doc--script 0)
          (should (equal (tuned-lean-doc--file "v") name))
          (write-region "x" nil tuned-lean-doc--script)
          (should-not (equal (tuned-lean-doc--file "v") name)))
      (delete-file tuned-lean-doc--script))))

(defmacro tuned-lean-doc-tests--with-elan (home &rest body)
  "Run BODY with HOME, an elan directory with the toolchain v1 installed."
  (declare (indent 1))
  `(let ((,home (file-name-as-directory (make-temp-file "tuned-elan" t)))
         (process-environment (copy-sequence process-environment)))
     (unwind-protect
         (let ((lean (tuned-lean-doc--lean
                      (expand-file-name
                       "toolchains/leanprover--lean4---v1" ,home))))
           (setenv "ELAN_HOME" ,home)
           (setenv "ELAN_TOOLCHAIN")
           (make-directory (file-name-directory lean) t)
           (write-region "" nil lean)
           ,@body)
       (delete-directory ,home t))))

(ert-deftest tuned-lean-doc-finds-the-installed-toolchain ()
  "Only an installed toolchain is named, and no program is run."
  (tuned-lean-doc-tests--with-elan home
    (let ((project (file-name-as-directory
                    (expand-file-name "project/sub" home)))
          (settings (expand-file-name "settings.toml" home))
          (prefix (expand-file-name "toolchains/leanprover--lean4---v1" home)))
      (make-directory project t)
      (should-not (tuned-lean-doc--installed-prefix project))
      (write-region "default_toolchain = \"leanprover/lean4:v1\"\n" nil settings)
      (should (equal (tuned-lean-doc--installed-prefix project) prefix))
      ;; A project that wants one which is not here is left alone.
      (write-region "leanprover/lean4:v2\n" nil
                    (expand-file-name "../lean-toolchain" project))
      (should-not (tuned-lean-doc--installed-prefix project))
      (write-region "leanprover/lean4:v1\n" nil
                    (expand-file-name "../lean-toolchain" project))
      (should (equal (tuned-lean-doc--installed-prefix project) prefix))
      (write-region (format "[overrides]\n\"%s\" = \"x\"\n"
                            (directory-file-name project))
                    nil settings)
      (should-not (tuned-lean-doc--installed-prefix project)))))

(ert-deftest tuned-lean-doc-writes-the-table-ahead-once ()
  "Opening writes the table quietly, once, with the toolchain's own `lean'."
  (tuned-lean-doc-tests--with runs
    (tuned-lean-doc-tests--with-elan home
      (write-region "leanprover/lean4:v1\n" nil
                    (expand-file-name "lean-toolchain" home))
      (cl-letf (((symbol-function 'tuned-lean-doc--version) #'identity))
        (tuned-lean-doc-prefetch home)
        (tuned-lean-doc-prefetch home)
        (should (= (length runs) 1))
        (should (file-in-directory-p (car (plist-get (car runs) :command))
                                     home))
        (tuned-lean-doc-tests--finish (pop runs) "boom" 1)
        (tuned-lean-doc-prefetch home)
        (should-not runs)))))

(ert-deftest tuned-lean-doc-only-a-visible-file-asks-for-the-table ()
  "A buffer without a file schedules nothing."
  (let (scheduled)
    (cl-letf (((symbol-function 'run-with-idle-timer)
               (lambda (&rest args) (push args scheduled))))
      (let ((noninteractive nil))
        (with-temp-buffer
          (tuned-lean-mode)
          (should-not scheduled)
          (setq buffer-file-name
                (expand-file-name "a.lean" temporary-file-directory))
          (tuned-lean-mode)
          (dolist (function '(tuned-lean-doc-prefetch
                              tuned-lean-lens-auto-read))
            (should (seq-find (lambda (args) (eq (nth 2 args) function))
                              scheduled)))
          (set-buffer-modified-p nil))))))

(ert-deftest tuned-lean-doc-release-of-a-toolchain ()
  "Only a released toolchain has its own manual."
  (should (equal (tuned-lean-doc--release
                  "/h/toolchains/leanprover--lean4---v4.36.0 12")
                 "4.36.0"))
  (should (equal (tuned-lean-doc--release
                  "/h/toolchains/leanprover--lean4---v4.37.0-rc1 12")
                 "4.37.0-rc1"))
  (should-not (tuned-lean-doc--release
               "/h/toolchains/leanprover--lean4---nightly-2026-12-01 12")))

(ert-deftest tuned-lean-doc-o-opens-the-manual ()
  "The index is downloaded once, then entries open at their place."
  (tuned-lean-doc-tests--with runs
    (let (opened)
      (cl-letf (((symbol-function 'browse-url)
                 (lambda (url &rest _) (push url opened)))
                ((symbol-function 'executable-find) (lambda (name &rest _) name)))
        (let ((target '("4.36.0" "T.simp" t))
              (root "https://lean-lang.org/doc/reference/4.36.0/"))
          (tuned-lean-doc--open target)
          (tuned-lean-doc--open target)
          (should (= (length runs) 1))
          (should-not opened)
          (with-temp-file (nth 3 (plist-get (car runs) :command))
            (insert "{\"Verso.Genre.Manual.doc.tactic\":{\"contents\":"
                    "{\"T.simp\":[{\"address\":\"/T/\",\"id\":\"simp\"}]}}}"))
          (tuned-lean-doc-tests--finish (pop runs) "")
          (should (equal opened (list (concat root "T/#simp"))))
          ;; The next one needs no download, also in a new session.
          (setq tuned-lean-doc--web nil)
          (clrhash tuned-lean-doc--manuals)
          (tuned-lean-doc--open '("4.36.0" "T.other" t))
          (should-not runs)
          (should (equal (car opened)
                         (concat root "Tactic-Proofs/Tactic-Reference/")))
          ;; A download that fails opens the front page and is tried again.
          (tuned-lean-doc--open '("9.9.9" "T.simp" nil))
          (tuned-lean-doc-tests--finish (pop runs) "404" 22)
          (should (equal (car opened)
                         "https://lean-lang.org/doc/reference/9.9.9/"))
          (tuned-lean-doc--open '("9.9.9" "T.simp" nil))
          (should (= (length runs) 1)))))))

(ert-deftest tuned-lean-doc-page-shows-the-manual-address ()
  "Each entry ends with the address `o' opens, and pushing it opens it."
  (tuned-lean-doc-tests--with runs
    (let ((version "/h/toolchains/leanprover--lean4---v4.36.0 12")
          (root "https://lean-lang.org/doc/reference/4.36.0/")
          opened)
      (with-temp-file (tuned-lean-doc--manual-file "4.36.0")
        (insert "{\"Verso.Genre.Manual.doc.tactic\":{\"contents\":"
                "{\"Tac.have\":[{\"address\":\"/T/\",\"id\":\"have\"}]}}}"))
      (with-temp-file (tuned-lean-doc--file version)
        (insert "[\"term\",\"have\",\"T.have\",\"Term have.\"]\n"
                "[\"tactic\",\"have\",\"Tac.have\",\"Tactic have.\"]\n"))
      (setq tuned-lean-doc--history
            (list :cur (list version "have" 0 "tactic")))
      (cl-letf (((symbol-function 'browse-url)
                 (lambda (url &rest _) (push url opened))))
        (tuned-lean-doc--render)
        (with-current-buffer "*lookup: lean have*"
          (goto-char (point-min))
          ;; Known to the index: its own place.
          (should (search-forward (concat root "T/#have") nil t))
          (push-button (match-beginning 0))
          (should (equal opened (list (concat root "T/#have"))))
          ;; Not in the index: the front page, as `o' would open.
          (should (search-forward "Term have." nil t))
          (should (search-forward (concat "Online manual: " root "  (") nil t)))))))

(defmacro tuned-lean-doc-tests--hover (table &rest body)
  "Run BODY in a Lean buffer whose toolchain has TABLE, or none if nil."
  (declare (indent 1))
  `(tuned-lean-doc-tests--with runs
     (cl-letf (((symbol-function 'tuned-lean-doc--installed-prefix)
                (lambda (_) "/h/tc")))
       (when ,table
         (with-temp-file (tuned-lean-doc--file "/h/tc") (insert ,table)))
       (with-temp-buffer
         (insert "theorem t : True := by\n  cases h <;> simp\n")
         (tuned-lean-mode)
         ,@body
         ;; Resting the cursor never runs a program.
         (should-not runs)))))

(defconst tuned-lean-doc-tests--cases
  (concat "[\"tactic\",\"cases\",\"Tac.cases\","
          "\"Splits `x. y` into\\ncases. More here.\\n\\nOther.\"]\n")
  "A table with one documented tactic.")

(ert-deftest tuned-lean-doc-hover-reads-a-written-table ()
  "The note is the first sentence of the entry, joined, about its word."
  (tuned-lean-doc-tests--hover tuned-lean-doc-tests--cases
    (goto-char (point-min))
    (search-forward "cas")
    (pcase-let ((`(,span ,token ,text) (tuned-lean-doc--hover-at)))
      (should (equal (buffer-substring (car span) (cdr span)) "cases"))
      (should (equal token "cases"))
      (should (equal text "Splits `x. y` into cases.")))
    (should (string-match-p "K: the full documentation"
                            (tuned-lean-doc--hover-body "cases" "Splits.")))
    ;; No note on a word with no documentation.
    (search-forward "sim")
    (should-not (tuned-lean-doc--hover-at))))

(ert-deftest tuned-lean-doc-hover-without-a-table-says-nothing ()
  "With no table written, nothing is shown and nothing is started."
  (tuned-lean-doc-tests--hover nil
    (goto-char (point-min))
    (search-forward "cas")
    (should-not (tuned-lean-doc--hover-at))))

(defmacro tuned-lean-doc-tests--with-note (&rest body)
  "Run BODY with the note's screen and timers faked.
`place' is where the word is said to be, `shown' and `hidden' count the
notes put up and taken away, `rest' fires the newest timer."
  (declare (indent 0))
  `(tuned-lean-doc-tests--hover tuned-lean-doc-tests--cases
     (let ((tuned-lean-doc-hover-mode t)
           (tuned-lean-doc--hover nil)
           (tuned-lean-doc--hover-anchor nil)
           (tuned-lean-doc--hover-muted nil)
           (tuned-lean-doc--hover-timer nil)
           (place 'here) (shown 0) (hidden 0) timers)
       (cl-letf (((symbol-function 'tuned-lean-doc--hover-ok) (lambda () t))
                 ((symbol-function 'tuned-lean-doc--hover-place)
                  (lambda (&rest _) place))
                 ((symbol-function 'tuned-lean-doc--hover-show)
                  (lambda (&rest _) (setq shown (1+ shown))))
                 ((symbol-function 'tuned-lean-doc--hover-hide)
                  (lambda () (setq hidden (1+ hidden))))
                 ((symbol-function 'run-with-idle-timer)
                  (lambda (_ _ f &rest args) (push (cons f args) timers) 'timer))
                 ((symbol-function 'window-buffer)
                  (lambda (&rest _) (current-buffer)))
                 ((symbol-function 'cancel-timer) #'ignore))
         (goto-char (point-min))
         (search-forward "cas")
         (cl-flet ((rest ()
                     (let ((timer (pop timers)))
                       (apply (car timer) (cdr timer)))))
           (unwind-protect (progn ,@body)
             (tuned-lean-doc--hover-watch nil)))))))

(ert-deftest tuned-lean-doc-hover-comes-and-goes ()
  "A rest shows the note; it stays while its word stays where it is."
  (tuned-lean-doc-tests--with-note
    (tuned-lean-doc--hover-command)
    (rest)
    (should (= shown 1))
    (should (memq #'tuned-lean-doc--hover-check pre-redisplay-functions))
    (tuned-lean-doc--hover-command)
    (tuned-lean-doc--hover-check)
    (should-not timers)
    (should (= hidden 0))
    (tuned-lean-doc--hover-leave)
    (should (= hidden 1))
    (should-not (memq #'tuned-lean-doc--hover-check pre-redisplay-functions))))

(ert-deftest tuned-lean-doc-note-shows-in-the-echo-area-in-one-line ()
  "By default the note is one line in the echo area, never a popup; asked
for, and where it can be drawn, a popup."
  (let (messages popups)
    (cl-letf (((symbol-function 'display-graphic-p) (lambda (&rest _) t))
              ((symbol-function 'message)
               (lambda (format &rest args)
                 (let ((text (apply #'format format args)))
                   (push text messages)
                   text)))
              ((symbol-function 'posframe-show)
               (lambda (&rest args) (push args popups)))
              ((symbol-function 'require)
               (let ((real (symbol-function 'require)))
                 (lambda (feature &rest more)
                   (if (eq feature 'posframe) t (apply real feature more))))))
      (with-temp-buffer
        (let ((tuned-lean-doc-hover-body-function
               (lambda (_token _text) "cases  Splits.\n\nMore here.\nK: docs")))
          ;; The default: the echo area, in one line, and no frame.
          (should (eq tuned-lean-doc-hover-display 'echo))
          (tuned-lean-doc--hover-show "cases" "Splits.")
          (should-not popups)
          (should (equal messages '("cases Splits. More here. K: docs")))
          ;; A note wider than the echo area is cut with an ellipsis.
          (setq messages nil)
          (let ((tuned-lean-doc-hover-body-function
                 (lambda (_token _text) (make-string 500 ?x))))
            (tuned-lean-doc--hover-show "x" "x")
            (should (string-suffix-p "…" (car messages)))
            (should (< (string-width (car messages))
                       (window-width (minibuffer-window)))))
          ;; Asked for, a popup where it can be drawn.
          (setq messages nil)
          (let ((tuned-lean-doc-hover-display 'popup))
            (tuned-lean-doc--hover-show "cases" "Splits.")
            (should popups)
            (should-not messages)))))))

(ert-deftest tuned-lean-doc-escape-puts-the-note-away ()
  "ESC takes the note away and it stays away on that word, not on another."
  (tuned-lean-doc-tests--with-note
    (tuned-lean-doc--hover-command)
    (rest)
    (should (= shown 1))
    (should (tuned-lean-doc-hover-dismiss))
    (should (= hidden 1))
    ;; The command of ESC starts a wait; its rest finds the same word.
    (tuned-lean-doc--hover-command)
    (rest)
    (should (= shown 1))
    ;; Nothing to put away when no note shows.
    (should-not (tuned-lean-doc-hover-dismiss))
    ;; Away to a word with no note, and back: put away no more.
    (search-forward "simp")
    (tuned-lean-doc--hover-command)
    (rest)
    (should (= shown 1))
    (goto-char (point-min))
    (search-forward "cas")
    (tuned-lean-doc--hover-command)
    (rest)
    (should (= shown 2))))

(ert-deftest tuned-lean-doc-hover-follows-a-scroll ()
  "A word that moves takes its note away, and a rest brings it back."
  (tuned-lean-doc-tests--with-note
    (tuned-lean-doc--hover-command)
    (rest)
    (setq place 'elsewhere)
    (tuned-lean-doc--hover-check)
    (should (= hidden 1))
    (rest)
    (should (= shown 2))
    ;; Moved again without a command: taken away, and not retried.
    (setq place 'third)
    (tuned-lean-doc--hover-check)
    (should (= hidden 2))
    (should-not timers)
    ;; A command gives a new wait.
    (tuned-lean-doc--hover-command)
    (rest)
    (should (= shown 3))))

(ert-deftest tuned-lean-doc-hover-shows-nothing-out-of-place ()
  "A rest overtaken, or with the word gone, shows nothing."
  (tuned-lean-doc-tests--with-note
    (tuned-lean-doc--hover-command)
    (let ((stale (pop timers)))
      (tuned-lean-doc--hover-command)
      (apply (car stale) (cdr stale)))
    (should (= shown 0))
    (setq place nil)
    (rest)
    (should (= shown 0))
    (should-not (memq #'tuned-lean-doc--hover-check
                      pre-redisplay-functions))))

(ert-deftest tuned-lean-doc-explains-a-basic-symbol-first ()
  "`:=' and a type open their page; a basic one has no manual link."
  (tuned-lean-doc-tests--with runs
    (with-temp-buffer
      (insert "def a : Nat := 1")
      (search-backward ":=")
      (tuned-lean-doc)
      (tuned-lean-doc-tests--finish (pop runs) "/toolchain\n")
      (with-temp-file (car (last (plist-get (car runs) :command)))
        (insert "[\"basic\",\":=\",\":=\",\"`:=` gives the definition.\"]\n"
                "[\"type\",\"Nat\",\"Nat\",\"The natural numbers.\"]\n"))
      (tuned-lean-doc-tests--finish (pop runs) ""))
    (with-current-buffer "*lookup: lean :=*"
      (should (string-prefix-p "basic  :=\n\n:= gives the definition."
                               (buffer-string)))
      (should-not (string-search "Online manual" (buffer-string))))
    (with-temp-buffer
      (insert "Nat")
      (goto-char 2)
      (tuned-lean-doc)
      (tuned-lean-doc-tests--finish (pop runs) "/toolchain\n"))
    (with-current-buffer "*lookup: lean Nat*"
      (should (string-search "The natural numbers." (buffer-string)))
      (should (string-search "Online manual" (buffer-string))))))

(ert-deftest tuned-lean-doc-takes-the-longest-name ()
  "`List.range' is one name; the field of a variable is not a global one."
  (let ((tokens (make-hash-table :test #'equal)))
    (dolist (token '("List" "List.range" "max"))
      (puthash token t tokens))
    (should (equal (tuned-lean-doc--token-at tokens 10 "List.range n" 1)
                   '(0 . 10)))
    (should (equal (tuned-lean-doc--token-at tokens 10 "List.range n" 7)
                   '(0 . 10)))
    (should (equal (tuned-lean-doc--token-at tokens 10 "List.foo" 1) '(0 . 4)))
    (should-not (tuned-lean-doc--token-at tokens 10 "x.max" 3))))

(ert-deftest tuned-lean-doc-page-opens-below-the-source ()
  "The documentation page is split below the source window, not beside it."
  (save-window-excursion
    (delete-other-windows)
    (let ((source (selected-window))
          (buffer (generate-new-buffer "*lookup: lean test*")))
      (unwind-protect
          (progn
            (with-current-buffer buffer (tuned-lean-doc-mode))
            (pop-to-buffer buffer '(tuned-windows-display-buffer-action
                                    (direction . below)))
            (let ((shown (get-buffer-window buffer)))
              (should shown)
              (should-not (eq shown source))
              (should (= (window-left-column shown)
                         (window-left-column source)))
              (should (> (window-top-line shown) (window-top-line source)))))
        (kill-buffer buffer)))))

(provide 'tuned-lean-doc-tests)
;;; tuned-lean-doc-tests.el ends here
