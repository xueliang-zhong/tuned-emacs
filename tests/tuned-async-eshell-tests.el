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

;; A line only eshell can run gets no keys: its `cat' must not wait for them.
(ert-deftest tuned-async-eshell-no-command-waits-in-the-worker ()
  (skip-unless (and (not (eq system-type 'windows-nt)) (executable-find "cat")))
  (tuned-async-eshell-test--with-shell
    (tuned-async-eshell-test--type "(ignore); cat" "(+ 2 3)")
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

;;; The properties of lean/Tuned/AsyncEshellWorld.lean

(defun tuned-async-eshell-test--ask (command cases)
  "What the Lean checker says of CASES under COMMAND."
  (let ((file (make-temp-file "tuned-world-" nil ".txt"
                              (concat (string-join cases "\n") "\n")))
        (default-directory (expand-file-name "lean" tuned-async-eshell-test--root)))
    (unwind-protect
        (with-temp-buffer
          (should (zerop (call-process "lake" nil (list t nil) nil
                                       "-q" "exe" "tuned-check" command file)))
          (butlast (split-string (buffer-string) "\n")))
      (delete-file file))))

(ert-deftest tuned-async-eshell-screen-agrees-with-the-model ()
  "Carriage returns and newlines, however the output is cut."
  (skip-unless (executable-find "lake"))
  (let* ((seed 11)
         (random (lambda (n)
                   (setq seed (logand (+ (* seed 1103515245) 12345) #x7fffffff))
                   (mod (ash seed -8) n)))
         cases expected)
    (dotimes (_ 2000)
      (let ((line "") back done pieces)
        (dotimes (_ (1+ (funcall random 5)))
          (let ((piece (apply #'string
                              (cl-loop repeat (funcall random 7)
                                       collect (aref "abnrr" (funcall random 5))))))
            (push piece pieces)
            (pcase-let ((`(,more ,rest ,next)
                         (tuned-async-eshell--feed
                          line back (string-replace
                                     "r" "\r" (string-replace "n" "\n" piece)))))
              (setq done (concat done more) line rest back next))))
        ;; The checker skips an empty line: every case starts with a tab.
        (push (concat "\t" (string-join (nreverse pieces) "\t")) cases)
        (push (string-replace "\n" "n" (concat done line)) expected)))
    (should (equal (tuned-async-eshell-test--ask "screen" (nreverse cases))
                   (nreverse expected)))))

(ert-deftest tuned-async-eshell-chain-agrees-with-the-model ()
  "Every chain of up to three parts, after success and after failure."
  (skip-unless (executable-find "lake"))
  (let ((ops '(";" "&&" "||")) cases expected)
    (dolist (ok '(t nil))
      (dolist (chain (append '(nil)
                             (cl-loop for a in ops collect (list (cons a "p")))
                             (cl-loop for a in ops append
                                      (cl-loop for b in ops collect
                                               (list (cons a "p") (cons b "q"))))
                             (cl-loop for a in ops append
                                      (cl-loop for b in ops append
                                               (cl-loop for c in ops collect
                                                        (list (cons a "p") (cons b "q")
                                                              (cons c "r")))))))
        (push (string-join
               (cons (if ok "1" "0")
                     (mapcar (lambda (part)
                               (concat (pcase (car part) (";" ";") ("&&" "&") (_ "o"))
                                       (cdr part)))
                             chain))
               "\t")
              cases)
        (push (if-let* ((next (tuned-async-eshell--next ok chain)))
                  (format "%s\t%d" (car next) (length (cdr next)))
                "none")
              expected)))
    (should (equal (tuned-async-eshell-test--ask "chain" (nreverse cases))
                   (nreverse expected)))))

(defun tuned-async-eshell-test--until (predicate)
  (let ((limit (+ (float-time) 10)))
    (while (and (not (funcall predicate)) (< (float-time) limit))
      (accept-process-output nil 0.02))
    (funcall predicate)))

(defmacro tuned-async-eshell-test--deftest-unix (name program &rest body)
  "A test NAME with a shell, where `sh' and PROGRAM exist."
  (declare (indent 2))
  `(ert-deftest ,name ()
     (skip-unless (and (not (eq system-type 'windows-nt))
                       (executable-find ,program)))
     (tuned-async-eshell-test--with-shell ,@body)))

;; W1
(tuned-async-eshell-test--deftest-unix tuned-async-eshell-programs-see-exports "printenv"
  (tuned-async-eshell-test--type "export TUNED_X=seen" "printenv TUNED_X")
  (should (string-match-p "\nseen\n" (tuned-async-eshell-test--wait))))

;; W2
(tuned-async-eshell-test--deftest-unix tuned-async-eshell-interrupting-a-program-keeps-the-worker "tail"
  (tuned-async-eshell-test--type "export TUNED_X=kept")
  (tuned-async-eshell-test--wait)
  (let ((worker tuned-async-eshell--worker))
    (tuned-async-eshell-test--type "tail -f /dev/null")
    (should (tuned-async-eshell-test--until
             (lambda () (process-live-p tuned-async-eshell--process))))
    (tuned-async-eshell-interrupt)
    (should (eq worker tuned-async-eshell--worker))
    (tuned-async-eshell-test--type "echo $TUNED_X")
    (should (string-match-p "\nkept\n" (tuned-async-eshell-test--wait)))))

;; W3
(tuned-async-eshell-test--deftest-unix tuned-async-eshell-ctrl-d-ends-a-programs-input "head"
  (tuned-async-eshell-test--type "head -n 3")
  (goto-char (point-max))
  (tuned-async-eshell-quit)
  (should (buffer-live-p buffer))
  (tuned-async-eshell-test--wait))

;; W4
(tuned-async-eshell-test--deftest-unix tuned-async-eshell-a-long-line-is-cut "head"
  (let ((tuned-async-eshell-maximum-characters 5000))
    (tuned-async-eshell-test--type "head -c 100000 /dev/zero | tr '\\0' x")
    (tuned-async-eshell-test--wait)
    (should (< (buffer-size) 6000))))

;; W6
(tuned-async-eshell-test--deftest-unix tuned-async-eshell-a-later-program-gets-its-end-too "head"
  ;; A Lisp form keeps the whole line in the worker.
  (tuned-async-eshell-test--type "(ignore); sleep 1; head -n 1")
  (tuned-async-eshell-test--wait))

;; W7
(tuned-async-eshell-test--deftest-unix tuned-async-eshell-a-late-window-leaves-you-where-you-are "sleep"
  (let ((elsewhere (get-buffer-create "tuned-async-eshell-elsewhere"))
        opened)
    (cl-letf (((symbol-function 'eshell/tuned-test-window)
               (lambda ()
                 (setq opened t)
                 (select-window (display-buffer (get-buffer-create "tuned-test-late"))))))
      (unwind-protect
          (progn
            (tuned-async-eshell-test--type "(sleep-for 1); tuned-test-window")
            (switch-to-buffer elsewhere)
            (with-current-buffer buffer
              (should (tuned-async-eshell-test--until (lambda () opened))))
            (should (eq (window-buffer (selected-window)) elsewhere)))
        (kill-buffer elsewhere)))))

;; W8 and colours
(tuned-async-eshell-test--deftest-unix tuned-async-eshell-shows-output-as-a-terminal "printf"
  (tuned-async-eshell-test--type "/usr/bin/printf '10%%\\r99%%\\n\\033[31mred\\033[0m\\n'")
  (let* ((text (tuned-async-eshell-test--wait))
         ;; After the line that was typed.
         (output (substring text (1+ (string-search "\n" text)))))
    (should (equal output "99%\nred\n"))))

;; `&' goes on by itself.
(tuned-async-eshell-test--deftest-unix tuned-async-eshell-a-job-finishes-its-work "touch"
  (tuned-async-eshell-test--type "sleep 1 && touch job-done &")
  (tuned-async-eshell-test--wait)
  (should (tuned-async-eshell-test--until (lambda () (file-exists-p "job-done")))))

;; W9: eshell's `cd' and a program with a terminal, in one line.
(tuned-async-eshell-test--deftest-unix tuned-async-eshell-a-program-after-cd-gets-your-keys "head"
  (make-directory "sub")
  (tuned-async-eshell-test--type "cd sub && head -n 1")
  (should (tuned-async-eshell-test--until
           (lambda () (process-live-p tuned-async-eshell--process))))
  (tuned-async-eshell-test--type "typed-after-cd")
  (should (string-match-p "typed-after-cd" (tuned-async-eshell-test--wait)))
  (should (string-suffix-p "/sub/" default-directory)))

;; The status of each part decides the next, as in `sh'.
(tuned-async-eshell-test--deftest-unix tuned-async-eshell-chain-follows-status "false"
  (tuned-async-eshell-test--type "cd . && false && echo no-and ; false || echo yes-or")
  (let ((text (tuned-async-eshell-test--wait)))
    (should (string-match-p "\nyes-or\n" text))
    (should-not (string-match-p "\nno-and\n" text))))

;; A password is read unseen, not typed into the shell's text.
(tuned-async-eshell-test--deftest-unix tuned-async-eshell-asks-for-a-password-unseen "head"
  (let (asked)
    (cl-letf (((symbol-function 'read-passwd)
               (lambda (&rest _) (setq asked t) (copy-sequence "s3cret"))))
      (tuned-async-eshell-test--type
       "sh -c 'printf Password:; head -n 1 >/dev/null; echo ok'")
      (should (string-match-p "ok" (tuned-async-eshell-test--wait)))
      (should asked)
      (should-not (string-match-p "s3cret" (buffer-string))))))

;; A command that goes to another buffer, as `man' and `vim' do, leaves the
;; shell the current one.  An error in a timer fails no test, so call it here.
(ert-deftest tuned-async-eshell-a-window-command-keeps-the-shell-current ()
  (tuned-async-eshell-test--with-shell
    (cl-letf (((symbol-function 'eshell/tuned-test-leaves)
               (lambda ()
                 (switch-to-buffer (get-buffer-create "tuned-test-left")))))
      (setf (tuned-async-eshell--state-calls tuned-async-eshell--state)
            (list (list "tuned-test-leaves" nil default-directory)))
      (save-window-excursion
        (switch-to-buffer buffer)
        (tuned-async-eshell--event '(fire))
        (should (eq (current-buffer) buffer))))))

;;; The scanner and what rests on it: lean/Tuned/AsyncEshellScan.lean

(ert-deftest tuned-async-eshell-scan-agrees-with-the-model ()
  "Random lines of quotes, escapes, comments, brackets and keywords."
  (skip-unless (executable-find "lake"))
  (let* ((seed 23)
         (random (lambda (n)
                   (setq seed (logand (+ (* seed 1103515245) 12345) #x7fffffff))
                   (mod (ash seed -8) n)))
         (bits ["a" "b" " " " " ";" "&" "|" "(" ")" "{" "}" "'" "\"" "`" "\\"
                "#" ">" "<" "$" "\n" "\t" "if " "fi" "for " "done" "then "
                "do " "case " "esac" "while " "x=1 " "&&" "||"])
         cases expected)
    (dotimes (_ 6000)
      (let ((line (mapconcat #'identity
                             (cl-loop repeat (funcall random 14)
                                      collect (aref bits (funcall random (length bits))))
                             "")))
        (pcase-let ((`(,marks ,comments) (tuned-async-eshell--scan line)))
          (push (concat "^" (string-replace "\t" "T" (string-replace "\n" "N" line)))
                cases)
          (push (concat (mapconcat (lambda (mark)
                                     (format "%d:%s:%d" (nth 0 mark) (nth 1 mark)
                                             (nth 2 mark)))
                                   marks ",")
                        "|"
                        (mapconcat (lambda (at) (format "%d" at)) comments ","))
                expected))))
    (should (equal (tuned-async-eshell-test--ask "scan" (nreverse cases))
                   (nreverse expected)))))

;; What is commented or escaped never runs.
(tuned-async-eshell-test--deftest-unix tuned-async-eshell-comments-never-run "git"
  (dolist (line '("git --version; echo a # ; touch pwned"
                  "cd . && git --version # && touch pwned"
                  "git --version; echo a\\;touch pwned"
                  "git --version # | touch pwned"
                  "echo 'x; touch pwned'; git --version"))
    (tuned-async-eshell-test--type line)
    (tuned-async-eshell-test--wait)
    (should-not (file-exists-p "pwned"))))

;; A script written for `sh' prints what `sh' prints.
(tuned-async-eshell-test--deftest-unix tuned-async-eshell-scripts-run-as-sh "seq"
  (dolist (line '("seq 3 | while read n; do echo n$n; done"
                  "for i in 1 2 3; do echo $i; done | sort -r"
                  "X=5; echo $X"
                  "echo $((2+3))"
                  "{ echo g1; echo g2; } | wc -l"
                  "if true; then echo then; fi"
                  "echo $(seq 3 | tr '\\n' ' ')"
                  "cat <<< here"
                  "for i in a b; do if [ $i = a ]; then echo yes; else echo no; fi; done"
                  "case x in x) echo one;; *) echo two;; esac"
                  "n=0; while [ $n -lt 3 ]; do n=$((n+1)); done; echo $n"))
    (let ((from (marker-position tuned-async-eshell--transcript-end)))
      (tuned-async-eshell-test--type line)
      (tuned-async-eshell-test--wait)
      (let* ((text (buffer-substring-no-properties
                    from tuned-async-eshell--transcript-end))
             (mine (string-trim (substring text (1+ (string-search "\n" text)))))
             (theirs (string-trim
                      (with-temp-buffer
                        (call-process "/bin/sh" nil t nil "-c" line)
                        (buffer-string)))))
        (should (equal (list line mine) (list line theirs)))))))

;; `cd' and your commands stay eshell's, in a script line too.
(ert-deftest tuned-async-eshell-only-eshell-words-stay ()
  (should-not (tuned-async-eshell--worker-line-p "for i in 1; do echo $i; done"))
  (should (tuned-async-eshell--worker-line-p "cd sub" nil))
  (should (tuned-async-eshell--only-eshell-p '("echo" "cd") nil))
  (should (tuned-async-eshell--worker-line-p "if true; then man ls; fi" nil)))

;; A quoted string of any length is read, not a regexp stack overflow.
(ert-deftest tuned-async-eshell-any-length-of-quoted-text ()
  (let ((long (make-string 500000 ?a)))
    (dolist (quote '("\"" "'"))
      (let ((line (concat "echo " quote long quote " x")))
        (should (equal (tuned-async-eshell--bare line "_") "echo _ x"))
        (tuned-async-eshell--worker-line-p line nil)))))

(ert-deftest tuned-async-eshell-bare-keeps-unclosed-quotes ()
  (should (equal (tuned-async-eshell--bare "a 'b' c\" d" "_") "a _ c\" d"))
  (should (equal (tuned-async-eshell--bare "\"x\\\"y\" z" "") " z"))
  (should (equal (tuned-async-eshell--bare "it's \"q\"" "_") "it's _")))

;; A pipeline in a line of the worker does not leave a later reader waiting.
(tuned-async-eshell-test--deftest-unix tuned-async-eshell-a-reader-after-a-pipe-ends "wc"
  (dolist (line '("(ignore); echo a | wc -l; head -n 1"
                  "(ignore); echo 'a|b'; head -n 1"
                  "(ignore); seq 200 | sort | tail -n 1; head -n 1"))
    (tuned-async-eshell-test--type line)
    (tuned-async-eshell-test--wait))
  (should (string-match-p "\n99\n" (buffer-string))))

;; Only what no program feeds has its input closed, whenever it is looked at.
(ert-deftest tuned-async-eshell-only-unfed-input-is-ended ()
  (require 'esh-cmd)
  (require 'tuned-async-eshell-worker)
  (dolist (stage '((nil . t) (first . t) (t . nil) (last . nil)))
    (let ((process (make-pipe-process :name "tuned-test-stage" :noquery t)))
      (unwind-protect
          (progn
            (let ((eshell-in-pipeline-p (car stage)))
              (tuned-async-eshell-worker--note-stage process))
            (should (equal (cons (car stage)
                                 (tuned-async-eshell-worker--ends-input-p
                                  process))
                           stage)))
        (delete-process process)))))

;; The main thread reads a line once, however long it is.
(ert-deftest tuned-async-eshell-a-long-line-is-read-at-once ()
  (skip-unless (not (and (eq system-type 'darwin) (getenv "CI"))))
  (let ((line (concat "echo " (make-string 100000 ?x) "; echo y"))
        (start (float-time)))
    (tuned-async-eshell--parse line)
    (tuned-async-eshell--split line)
    (tuned-async-eshell--uncomment line)
    (should (< (- (float-time) start) 2.0))))

;; More than a terminal holds in one line.
(tuned-async-eshell-test--deftest-unix tuned-async-eshell-a-long-answer-arrives "head"
  (tuned-async-eshell-test--type "head -n 1 | wc -c")
  (tuned-async-eshell-test--type (make-string 5000 ?y))
  (should (string-match-p "\\b5001\\b" (tuned-async-eshell-test--wait))))

;;; Who can be typed to: lean/Tuned/AsyncEshellInput.lean

(ert-deftest tuned-async-eshell-reads-keys-agrees-with-the-model ()
  "Random arguments of `cat'."
  (skip-unless (executable-find "lake"))
  (let* ((seed 31)
         (random (lambda (n)
                   (setq seed (logand (+ (* seed 1103515245) 12345) #x7fffffff))
                   (mod (ash seed -8) n)))
         ;; Each argument with its letter in the model.
         (kinds [("-n" . "o") ("-" . "d") ("--" . "D") ("f" . "f")])
         cases expected)
    (dotimes (_ 3000)
      (let ((args (cl-loop repeat (funcall random 6)
                           collect (aref kinds (funcall random (length kinds))))))
        (push (concat "^" (mapconcat #'cdr args "")) cases)
        (push (if (tuned-async-eshell--reads-keys-p (mapcar #'car args)) "1" "0")
              expected)))
    (let ((file (make-temp-file "tuned-async-eshell-" nil ".txt"
                                (concat (string-join (nreverse cases) "\n") "\n")))
          (default-directory (expand-file-name "lean"
                                               tuned-async-eshell-test--root)))
      (unwind-protect
          (with-temp-buffer
            (should (zerop (call-process "lake" nil (list t nil) nil
                                         "-q" "exe" "tuned-check" "keys" file)))
            (should (equal (split-string (buffer-string) "\n" t)
                           (nreverse expected))))
        (delete-file file)))))

(ert-deftest tuned-async-eshell-sends-readers-where-you-can-type ()
  (skip-unless (and (not (eq system-type 'windows-nt)) (executable-find "cat")))
  ;; K1 and K2: to `sh'.
  (dolist (line '("cat" "cat > o" "cat>o" "cat >> o" "cat -n" "cat -" "cat f -"
                  "cat -- -" "env cat" "env A=1 cat" "time cat" "cat | sort"
                  "cat < f" "cat<f" "wc -l < f" "cat; ls" "ls && cat > o"))
    (should (equal (list line (tuned-async-eshell--keys-p line))
                   (list line (and (not (member line '("cat < f" "cat<f"
                                                       "wc -l < f")))
                                   t))))
    (unless (string-search "ls" line)
      (should-not (tuned-async-eshell--worker-line-p line nil))))
  ;; K3: everything else stays where it was.
  (dolist (line '("cat f" "cat -n f" "cat -- -n" "cat \"a b\"" "echo p | cat"
                  "echo (< 1 2)" "echo '<'" "echo a\\<b" "echo hi > #<buffer x>"
                  "(cat)" "echo cat" "echo ${cat}"))
    (should (equal (list line (tuned-async-eshell--worker-line-p line nil))
                   (list line t))))
  ;; K4: your own `cat' is yours.
  (should (tuned-async-eshell--worker-line-p "cat" '("cat")))
  (should (tuned-async-eshell--worker-line-p "cat < f" '("cat"))))

;; The line's parts are told apart: `cd' here, `cat' where you can type.
(tuned-async-eshell-test--deftest-unix tuned-async-eshell-cat-takes-what-you-type "cat"
  (make-directory "sub")
  (dolist (line '("cat > o" "env cat > o" "cd sub && cat > ../o" "cat - > o"))
    (tuned-async-eshell-test--type line)
    (while (not (process-live-p tuned-async-eshell--process))
      (accept-process-output nil 0.02))
    (tuned-async-eshell-test--type "typed here")
    (goto-char (point-max))
    (tuned-async-eshell-quit)
    (tuned-async-eshell-test--wait)
    (should (equal (list line (with-temp-buffer
                                (insert-file-contents
                                 (expand-file-name "o" dir))
                                (buffer-string)))
                   (list line "typed here\n")))))

(tuned-async-eshell-test--deftest-unix tuned-async-eshell-reads-a-file-with-less-than "wc"
  (write-region "from the file\n" nil "f" nil 'silent)
  (tuned-async-eshell-test--type "cat < f")
  (should (string-match-p "cat < f\nfrom the file\n"
                          (tuned-async-eshell-test--wait))))

(provide 'tuned-async-eshell-tests)
;;; tuned-async-eshell-tests.el ends here
