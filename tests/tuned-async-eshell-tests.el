;;; tuned-async-eshell-tests.el --- the async eshell -*- lexical-binding: t; -*-

;; The first test compares `tuned-async-eshell--step' with `step' of
;; lean/Tuned/AsyncEshell.lean over random events; it needs `lake'.  The
;; others run a real worker Emacs.

;;; Code:

(require 'ert)
(require 'cl-lib)
(require 'seq)
(require 'tuned-async-eshell)

(defconst tuned-async-eshell-test--root
  (file-name-as-directory
   (expand-file-name ".." (file-name-directory
                           (or load-file-name buffer-file-name)))))

;;; Against the model

(defun tuned-async-eshell-test--random-case (random)
  "Run random events; return (ENCODED-EVENTS . OUTCOME) as the model writes them.
The commands offered are \"a\" and \"b\"."
  (let ((state (tuned-async-eshell--state-make :directory "/"))
        blocks events ran)
    (dotimes (_ (+ 1 (funcall random 16)))
      (let* ((epoch (max 0 (- (tuned-async-eshell--state-epoch state)
                              (if (= 0 (funcall random 4)) 1 0))))
             (id (if (and (tuned-async-eshell--state-running state)
                          (/= 0 (funcall random 4)))
                     (tuned-async-eshell--state-running state)
                   (funcall random 5)))
             (word (nth (funcall random 3) '("a" "b" "c")))
             (event (pcase (funcall random 11)
                      ((or 0 1) `(submit ,word))
                      (2 `(output ,epoch ,id ,word))
                      ((or 3 4) `(done ,epoch ,id ,(concat "/" word)))
                      ((or 5 6) `(call ,epoch ,id ,word ("a" "b") nil "/"))
                      ((or 7 8) '(fire))
                      (9 '(stop interrupted))
                      (_ '(stop died)))))
        (push (pcase event
                (`(submit ,line) (format "s:%s" line))
                (`(output ,e ,i ,text) (format "o:%d:%d:%s" e i text))
                (`(done ,e ,i ,dir) (format "d:%d:%d:%s" e i dir))
                (`(call ,e ,i ,name . ,_) (format "c:%d:%d:%s" e i name))
                ('(fire) "f")
                (`(stop ,why) (format "k:%s" why)))
              events)
        (dolist (action (tuned-async-eshell--step state event))
          (pcase action
            (`(start ,i ,_ ,_)
             (setq blocks (append blocks (list (list i "" 'running)))))
            (`(append ,i ,text)
             (let ((block (assq i blocks)))
               (setf (nth 1 block) (concat (nth 1 block) text))))
            (`(mark ,i ,status) (setf (nth 2 (assq i blocks)) status))
            (`(run ,name ,_ ,_) (setq ran (append ran (list name))))))))
    (cons (string-join (nreverse events) "\t")
          (format "%s|%s|%s|%d|%s|%s|%s"
                  (mapconcat (lambda (b) (format "%d,%s,%s" (nth 0 b) (nth 1 b)
                                                 (nth 2 b)))
                             blocks ";")
                  (or (tuned-async-eshell--state-running state) "-")
                  (mapconcat (lambda (q) (format "%d" (car q)))
                             (tuned-async-eshell--state-queue state) ",")
                  (tuned-async-eshell--state-epoch state)
                  (tuned-async-eshell--state-directory state)
                  (mapconcat #'car (tuned-async-eshell--state-calls state) ",")
                  (string-join ran ",")))))

(ert-deftest tuned-async-eshell-step-agrees-with-the-model ()
  (skip-unless (executable-find "lake"))
  (let* ((seed 7)
         (random (lambda (n)
                   (setq seed (logand (+ (* seed 1103515245) 12345) #x7fffffff))
                   (mod (ash seed -8) n)))
         (cases (cl-loop repeat 3000
                         collect (tuned-async-eshell-test--random-case random)))
         (file (make-temp-file "tuned-async-eshell-" nil ".txt"
                               (concat (mapconcat #'car cases "\n") "\n")))
         (default-directory (expand-file-name "lean"
                                              tuned-async-eshell-test--root)))
    (unwind-protect
        (with-temp-buffer
          (should (zerop (call-process "lake" nil (list t nil) nil
                                       "-q" "exe" "tuned-check" "eshell" file)))
          (cl-loop for case in cases
                   for said in (split-string (buffer-string) "\n")
                   do (should (equal (list (car case) said)
                                     (list (car case) (cdr case))))))
      (delete-file file))))

;;; With a real worker

(defmacro tuned-async-eshell-test--with-shell (&rest body)
  "Run BODY in a new shell, in a temporary folder."
  (declare (indent 0))
  `(let* ((dir (file-name-as-directory
                (file-truename (make-temp-file "tuned-async-eshell-" t))))
          (user-emacs-directory dir)
          (tuned-async-eshell-history-file nil)
          (default-directory dir)
          buffer)
     (unwind-protect
         (save-window-excursion
           (setq buffer (tuned-async-eshell))
           (with-current-buffer buffer ,@body))
       (when (buffer-live-p buffer) (kill-buffer buffer))
       (ignore-errors (delete-directory dir t)))))

(defun tuned-async-eshell-test--type (&rest lines)
  (dolist (line lines)
    (goto-char (point-max))
    (insert line)
    (tuned-async-eshell-send)))

(defun tuned-async-eshell-test--wait ()
  "Wait until nothing runs; return the transcript."
  (let ((limit (+ (float-time) 30)))
    (while (and (tuned-async-eshell--state-running tuned-async-eshell--state)
                (< (float-time) limit))
      (accept-process-output nil 0.02)))
  (should-not (tuned-async-eshell--state-running tuned-async-eshell--state))
  (buffer-substring-no-properties (point-min)
                                  tuned-async-eshell--transcript-end))

(ert-deftest tuned-async-eshell-runs-commands-in-typed-order ()
  (tuned-async-eshell-test--with-shell
    (tuned-async-eshell-test--type "(+ 40 2)" "echo 中文" "mkdir sub" "cd sub" "pwd")
    (let ((text (tuned-async-eshell-test--wait)))
      (should (string-match-p "(\\+ 40 2)\n42\n\\(?:.\\|\n\\)*echo 中文\n中文\n" text))
      (should (string-suffix-p "/sub" (directory-file-name default-directory)))
      (should (string-match-p "pwd\n.*/sub\n" text)))))

(ert-deftest tuned-async-eshell-interrupt-drops-typed-ahead-and-goes-on ()
  (tuned-async-eshell-test--with-shell
    (tuned-async-eshell-test--type "(sleep-for 60)" "mkdir never")
    (accept-process-output nil 0.3)
    (tuned-async-eshell-interrupt)
    (tuned-async-eshell-test--type "(concat \"af\" \"ter\")")
    (let ((text (tuned-async-eshell-test--wait)))
      (should (string-match-p "interrupted\n" text))
      (should (string-match-p "after" text))
      (should-not (file-exists-p "never")))))

(ert-deftest tuned-async-eshell-recovers-from-a-dead-worker ()
  (tuned-async-eshell-test--with-shell
    (tuned-async-eshell-test--type "(kill-emacs 1)")
    (should (string-match-p "worker Emacs stopped"
                            (tuned-async-eshell-test--wait)))
    (tuned-async-eshell-test--type "(* 6 7)")
    (should (string-match-p "42" (tuned-async-eshell-test--wait)))))

(ert-deftest tuned-async-eshell-a-question-is-an-error-not-a-hang ()
  (tuned-async-eshell-test--with-shell
    (tuned-async-eshell-test--type "(yes-or-no-p \"sure? \")" "(+ 1 1)")
    (let ((text (tuned-async-eshell-test--wait)))
      (should (string-match-p "asks a question" text))
      (should (string-match-p "\n2\n" text)))))

;; `head' is not an eshell command, so this Emacs starts it.
(ert-deftest tuned-async-eshell-gives-a-program-its-input ()
  (skip-unless (and (not (eq system-type 'windows-nt)) (executable-find "head")))
  (tuned-async-eshell-test--with-shell
    (tuned-async-eshell-test--type "head -n 1")
    (should (process-live-p tuned-async-eshell--process))
    (tuned-async-eshell-test--type "typed into head")
    (should (string-match-p "typed into head"
                            (tuned-async-eshell-test--wait)))))

;; `cat' with no file is eshell's: in the worker it must not wait for keys.
(ert-deftest tuned-async-eshell-no-command-waits-in-the-worker ()
  (skip-unless (and (not (eq system-type 'windows-nt)) (executable-find "cat")))
  (tuned-async-eshell-test--with-shell
    (tuned-async-eshell-test--type "cat" "(+ 2 3)")
    (should (string-match-p "\n5\n" (tuned-async-eshell-test--wait)))))

;; Eshell's `grep' answers in a buffer, which the worker's would be.
(ert-deftest tuned-async-eshell-grep-prints-its-lines ()
  (skip-unless (and (not (eq system-type 'windows-nt)) (executable-find "grep")))
  (tuned-async-eshell-test--with-shell
    (write-region "needle one\nhay\n" nil "f.txt" nil 'silent)
    (tuned-async-eshell-test--type "grep needle f.txt")
    (should (string-match-p "needle one" (tuned-async-eshell-test--wait)))))

;; A shell command may hold a `?'.
(ert-deftest tuned-async-eshell-question-mark-types-in-the-input ()
  (tuned-async-eshell-test--with-shell
    (goto-char (point-max))
    (should (eq #'self-insert-command (key-binding "?")))
    (goto-char (point-min))
    (should (eq #'tuned-help (key-binding "?")))))

;; UP walks the commands that start as the input does.
(ert-deftest tuned-async-eshell-up-and-down-walk-the-history ()
  (tuned-async-eshell-test--with-shell
    (setq tuned-async-eshell--history '("git log" "ls" "git status"))
    (goto-char (point-max))
    (insert "git")
    (should (eq #'tuned-async-eshell-up (key-binding (kbd "<up>"))))
    (tuned-async-eshell-up 1)
    (should (equal "git log" (tuned-async-eshell--input-string)))
    (tuned-async-eshell-up 1)
    (should (equal "git status" (tuned-async-eshell--input-string)))
    (tuned-async-eshell-up 1)
    (should (equal "git status" (tuned-async-eshell--input-string)))
    (tuned-async-eshell-down 1)
    (tuned-async-eshell-down 1)
    (should (equal "git" (tuned-async-eshell--input-string)))))

;; A command of the user's runs here, from the shell's folder, also in the
;; middle of a line, and even where a program has its name.
(ert-deftest tuned-async-eshell-runs-your-own-commands-here ()
  (tuned-async-eshell-test--with-shell
    (let (calls)
      (cl-letf (((symbol-function 'eshell/tuned-test-open)
                 (lambda (&rest args)
                   (push (cons (file-name-nondirectory
                                (directory-file-name default-directory))
                               args)
                         calls))))
        (should (member "tuned-test-open"
                        (tuned-async-eshell--user-commands)))
        (tuned-async-eshell-test--type "mkdir sub" "cd sub; tuned-test-open a.txt 7")
        (tuned-async-eshell-test--wait)
        (let ((limit (+ (float-time) 10)))
          (while (and (not calls) (< (float-time) limit))
            (accept-process-output nil 0.02)))
        (should (equal calls '(("sub" "a.txt" "7"))))))))

;; `C-c C-c' between a call and its timer drops it.
(ert-deftest tuned-async-eshell-interrupt-drops-an-accepted-call ()
  (let ((state (tuned-async-eshell--state-make :directory "/")))
    (tuned-async-eshell--step state '(submit "fzf"))
    (should (equal '((defer))
                   (tuned-async-eshell--step
                    state '(call 0 0 "fzf" ("fzf") nil "/"))))
    (tuned-async-eshell--step state '(stop interrupted))
    (should-not (tuned-async-eshell--step state '(fire)))))

;; Eshell's own commands stay the worker's, with eshell loaded here or not.
(ert-deftest tuned-async-eshell-eshell-builtins-are-not-yours ()
  (require 'eshell)
  (require 'em-unix)
  (require 'em-dirs)
  (let ((names (tuned-async-eshell--user-commands)))
    (should-not (member "cd" names))
    (should-not (member "cp" names))))

;; A shell, like eshell, gets no completion menu while a command is typed.
(ert-deftest tuned-async-eshell-has-no-completion-menu ()
  (require 'tuned-completion)
  (tuned-async-eshell-test--with-shell
    (goto-char (point-max))
    (insert "packages pack")
    (should (tuned-completion--excluded-mode-p))
    (tuned-completion--start 'next t)
    (should-not tuned-completion--session)))

;; Eshell's commands that open a window must open it here, not in the worker.
(ert-deftest tuned-async-eshell-window-commands-run-here ()
  (tuned-async-eshell-test--with-shell
    (let (calls)
      (cl-letf (((symbol-function 'tuned-async-eshell--man)
                 (lambda (&rest args) (push (cons 'man args) calls)))
                ((symbol-function 'tuned-async-eshell--compile)
                 (lambda (&rest args) (push (cons 'compile args) calls))))
        (tuned-async-eshell-test--type "man ls" "compile echo hi")
        (let ((limit (+ (float-time) 15)))
          (while (and (< (length calls) 2) (< (float-time) limit))
            (accept-process-output nil 0.02)))
        (should (equal (nreverse calls)
                       '((man "ls") (compile "echo" "hi"))))
        (should-not (string-match-p "#<buffer"
                                    (tuned-async-eshell-test--wait)))))))

;; Every command eshell has that opens a window is one of those.
(ert-deftest tuned-async-eshell-no-builtin-prints-a-buffer ()
  (skip-unless (not (eq system-type 'windows-nt)))
  (tuned-async-eshell-test--with-shell
    (write-region "needle\n" nil "a.txt" nil 'silent)
    (tuned-async-eshell-test--type
     "cat a.txt" "du a.txt" "date" "time ls" "which ls" "history" "jobs"
     "grep needle a.txt")
    (should-not (string-match-p "#<buffer" (tuned-async-eshell-test--wait)))))

;;; Where a line goes, and how its answer comes back

(ert-deftest tuned-async-eshell-route-agrees-with-the-model ()
  "Every line of up to two commands, over every fact about a word."
  (skip-unless (executable-find "lake"))
  (let* ((words (cl-loop for n below 32
                         collect (cl-loop for bit below 5
                                          collect (= 1 (logand 1 (ash n (- bit)))))))
         (lines (append '(nil) (mapcar #'list words)
                        (cl-loop for a in words
                                 append (cl-loop for b in words collect (list a b)))))
         cases expected)
    (dolist (line lines)
      (dolist (lisp '(nil t))
        (dolist (pipe '(nil t))
          (push (string-join
                 (append (list (if lisp "1" "0") (if pipe "1" "0"))
                         (mapcar (lambda (word)
                                   (mapconcat (lambda (bit) (if bit "1" "0")) word ""))
                                 line))
                 "\t")
                cases)
          (push (symbol-name (tuned-async-eshell--route line lisp pipe))
                expected))))
    (let ((file (make-temp-file "tuned-route-" nil ".txt"
                                (concat (string-join cases "\n") "\n")))
          (default-directory (expand-file-name "lean" tuned-async-eshell-test--root)))
      (unwind-protect
          (with-temp-buffer
            (should (zerop (call-process "lake" nil (list t nil) nil
                                         "-q" "exe" "tuned-check" "route" file)))
            (should (equal (split-string (buffer-string) "\n" t) expected)))
        (delete-file file)))))

(ert-deftest tuned-async-eshell-parses-every-command-of-a-line ()
  (should (equal (tuned-async-eshell--parse "git log; vim notes")
                 '(("git" "vim") nil nil)))
  (should (equal (tuned-async-eshell--parse "git log && compile make")
                 '(("git" "compile") nil nil)))
  (should (equal (tuned-async-eshell--parse "ls 2>&1 | grep 'a; b'")
                 '(("ls" "grep") nil t)))
  (should (equal (tuned-async-eshell--parse "FOO=1 make -j4 &")
                 '(("make") nil nil)))
  (should (equal (tuned-async-eshell--parse "echo $(date) || (+ 1 2)")
                 '(("echo") t nil))))

;; A command nobody listed may answer with a buffer: its text is shown.
(ert-deftest tuned-async-eshell-any-buffer-answer-is-shown ()
  (tuned-async-eshell-test--with-shell
    (tuned-async-eshell-test--type
     "(with-current-buffer (get-buffer-create \"made\") (insert \"returned-text\") (current-buffer))"
     "(progn (pop-to-buffer \"shown\") (insert \"shown-text\") nil)"
     "(get-buffer-create \"empty\")")
    (let ((text (tuned-async-eshell-test--wait)))
      (should (string-match-p "\nreturned-text\n" text))
      (should (string-match-p "\nshown-text\n" text))
      (should (string-match-p "opened an empty buffer" text))
      (should-not (string-match-p "#<buffer" text)))))

;; Every command eshell has, a new one included: it ends, and never answers
;; with the name of an object.  Left out: what leaves the shell or the folder,
;; asks for a password, or walks a whole tree.
(ert-deftest tuned-async-eshell-every-builtin-answers-readably ()
  (skip-unless (not (eq system-type 'windows-nt)))
  (tuned-async-eshell-test--with-shell
    (let ((limit (+ (float-time) 15)) (ran 0) bad)
      (while (and (not tuned-async-eshell--names) (< (float-time) limit))
        (accept-process-output nil 0.02))
      (dolist (name (sort (copy-sequence tuned-async-eshell--names) #'string<))
        (unless (or (member name '("cd" "pushd" "popd" "du" "exit" "su" "sudo"
                                   "doas" "clear" "clear-scrollback"
                                   "eshell-debug"))
                    (assoc name tuned-async-eshell--editor-commands)
                    (not (tuned-async-eshell--worker-line-p name)))
          (let ((from (marker-position tuned-async-eshell--transcript-end)))
            (tuned-async-eshell-test--type name)
            (tuned-async-eshell-test--wait)
            (setq ran (1+ ran))
            (when (string-match-p
                   "#<" (buffer-substring-no-properties
                         from tuned-async-eshell--transcript-end))
              (push name bad)))))
      (should (> ran 20))
      (should-not bad))))

;; A program in a line that goes to the worker must not stop in a pager.
(ert-deftest tuned-async-eshell-worker-programs-have-no-pager ()
  (skip-unless (and (not (eq system-type 'windows-nt))
                    (executable-find "printenv")))
  (let ((process-environment (append '("PAGER=less" "GIT_PAGER=less")
                                     process-environment)))
    (tuned-async-eshell-test--with-shell
      (tuned-async-eshell-test--type "printenv PAGER; printenv GIT_PAGER")
      (let ((text (tuned-async-eshell-test--wait)))
        (should (string-match-p "\ncat\ncat\n" text))))))

;;; This Emacs never stands still: lean/Tuned/AsyncEshellStall.lean

;; U3: however many commands a line holds.
(ert-deftest tuned-async-eshell-a-line-is-one-look-through-the-symbols ()
  (tuned-async-eshell-test--with-shell
    (let* ((scans 0)
           (real (symbol-function 'tuned-async-eshell--user-commands)))
      (cl-letf (((symbol-function 'tuned-async-eshell--user-commands)
                 (lambda () (cl-incf scans) (funcall real))))
        (tuned-async-eshell-test--type "echo a; pwd; date; echo b | cat"))
      (should (= scans 1))
      (tuned-async-eshell-test--wait))))

;; U1 and U4, by a heartbeat: the longest gap between its ticks is how long
;; the screen stood still.  The first command of a kind loads its library.
;; The budget is wide, for a freeze takes seconds.  Not on macOS CI, whose
;; timing is not to be trusted.
(ert-deftest tuned-async-eshell-no-command-stops-the-screen ()
  (skip-unless (not (eq system-type 'windows-nt)))
  (skip-unless (not (and (eq system-type 'darwin) (getenv "CI"))))
  (tuned-async-eshell-test--with-shell
    (let* ((last nil) (worst 0)
           (beat (run-with-timer
                  0 0.01 (lambda ()
                           (let ((now (float-time)))
                             (when last (setq worst (max worst (- now last))))
                             (setq last now)))))
           (compilation-ask-about-save nil))
      (unwind-protect
          (dolist (line '("echo hi" "man ls" "compile echo hi" "rgrep nothing"
                          "info" "sleep 1" "(sleep-for 1)" "seq 1 100000"))
            (when (executable-find (car (split-string (string-trim line "(") " ")))
              (setq last (float-time) worst 0)
              (let ((from (current-buffer)))
                (with-current-buffer from
                  (tuned-async-eshell-test--type line)
                  (tuned-async-eshell-test--wait)
                  ;; A window command runs from a timer after `done'.
                  (dotimes (_ 30) (accept-process-output nil 0.01))))
              (should (< worst 1.0))))
        (cancel-timer beat)))))

;; An alias named like a program is eshell's from the next line on.
(ert-deftest tuned-async-eshell-a-new-alias-wins-over-a-program ()
  (skip-unless (executable-find "git"))
  (tuned-async-eshell-test--with-shell
    (tuned-async-eshell-test--type "alias git echo my-git" "git --version")
    (let ((text (tuned-async-eshell-test--wait)))
      (should (string-match-p "\nmy-git" text))
      (should-not (string-match-p "git version" text)))))

(provide 'tuned-async-eshell-tests)
;;; tuned-async-eshell-tests.el ends here
