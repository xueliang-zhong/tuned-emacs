;;; tuned-git-core-tests.el --- tests for the Git core -*- lexical-binding: t; -*-

;; WP3 of doc/quality-test-plan.md, part one: the parser, key and command
;; decisions that the status and command views share.

;;; Code:

(require 'ert)
(require 'cl-lib)
(require 'tuned-git-core)
(require 'tuned-git-commands)
(require 'tuned-git-test-kit)
(require 'tuned-jobs)
(require 'tuned-async-test-kit)

(ert-deftest tuned-git-core-parses-porcelain-v1 ()
  "Staged, unstaged and untracked records keep their raw paths."
  (let* ((status (concat "## main...origin/main\0"
                         " M spaced file\0"
                         "M  staged.txt\0"
                         "R  new name\0old name\0"
                         "?? new\nfile\0"))
         (entries (tuned-git-core-entries status)))
    (should (equal (nth 0 entries)
                   '(("modified" . "staged.txt")
                     ("renamed" . "new name"))))
    (should (equal (nth 1 entries) '(("modified" . "spaced file"))))
    (should (equal (nth 2 entries) '(("untracked" . "new\nfile"))))))

(ert-deftest tuned-git-core-parses-branch-upstream-and-subject ()
  "Branch, upstream, detached HEAD and subject shapes."
  (should (equal (tuned-git-core-branch "## main...origin/main\0") "main"))
  (should (equal (tuned-git-core-upstream "## main...origin/main\0")
                 "origin/main"))
  (should (equal (tuned-git-core-branch "## HEAD (no branch)\0")
                 "detached HEAD"))
  (should (equal (tuned-git-core-branch "## No commits yet on main\0") "main"))
  (should (equal (tuned-git-core-subject
                  "abc123\tHEAD -> main, origin/main\ta subject\n")
                 "a subject"))
  (should (equal (tuned-git-core-subject "not a log line") "")))

(ert-deftest tuned-git-core-log-fields-are-unambiguous ()
  "A subject that starts with `(WIP)' is a subject, with or without refs.
`--oneline --decorate' could not tell it from the refs; the tab format can.
Proved in lean/Tuned/GitPorcelain.lean (`fields_header')."
  (should (equal (tuned-git-core-log-fields "abc1\t\t(WIP) fix")
                 '("abc1" "" "(WIP) fix")))
  (should (equal (tuned-git-core-log-fields "abc1\tHEAD -> main\t(WIP) fix")
                 '("abc1" "HEAD -> main" "(WIP) fix")))
  (should (equal (tuned-git-core-log-fields "abc1\tHEAD -> main, origin/main, tag: v1\tfix")
                 '("abc1" "HEAD -> main, origin/main, tag: v1" "fix")))
  ;; A subject may hold a tab; only the first two separate fields.
  (should (equal (tuned-git-core-log-fields "abc1\t\ta\tb\tc") '("abc1" "" "a\tb\tc")))
  (should (equal (tuned-git-core-log-fields "abc1\t\t") '("abc1" "" "")))
  ;; Not the status format.
  (should-not (tuned-git-core-log-fields "abc1 (WIP) fix"))
  (should-not (tuned-git-core-log-fields ""))
  (should-not (tuned-git-core-log-fields "\tx\ty")))

(ert-deftest tuned-git-core-subject-keeps-a-leading-parenthesis ()
  (should (equal (tuned-git-core-subject "abc1\t\t(WIP) fix") "(WIP) fix"))
  (should (equal (tuned-git-core-subject "abc1\tHEAD -> main\t(WIP) fix") "(WIP) fix"))
  (should (equal (tuned-git-core-subject "abc1\tHEAD -> main, origin/main\tfix") "fix"))
  (should (equal (tuned-git-core-subject "abc1\t\t(x)") "(x)"))
  (should (equal (tuned-git-core-subject "abc1\t\tfix the thing\nabc0\t\tolder") "fix the thing"))
  (should (equal (tuned-git-core-subject "") "")))

(ert-deftest tuned-git-core-log-format-reads-a-real-log ()
  "The format `git log' prints is the one the parser reads."
  (let ((repo (tuned-git-test-repo)))
    (unwind-protect
        (let ((default-directory repo))
          (with-temp-buffer
            (call-process (tuned-git-core-executable) nil t nil
                          "-c" "user.name=t" "-c" "user.email=t@example.org"
                          "commit" "--allow-empty" "-q" "-m" "(WIP) first\tword")
            (erase-buffer)
            (call-process (tuned-git-core-executable) nil t nil
                          "log" "--no-color" "-n" "1" tuned-git-core-log-format)
            (let ((fields (tuned-git-core-log-fields
                           (car (split-string (buffer-string) "\n")))))
              (should fields)
              (should (equal (nth 2 fields) "(WIP) first\tword"))
              (should (string-match-p "HEAD" (nth 1 fields))))))
      (delete-directory repo t))))

(ert-deftest tuned-git-core-entries-ignore-the-old-path-of-a-rename ()
  "The record after a rename holds only the old path, even when it looks
like a status line.  Proved in lean/Tuned/GitPorcelain.lean."
  (should (equal (tuned-git-core-entries "## main\0R  new\0?? a\0")
                 '((("renamed" . "new")) nil nil)))
  (should (equal (tuned-git-core-entries "## main\0UU f\0")
                 '((("unmerged" . "f")) (("unmerged" . "f")) nil)))
  (should (equal (tuned-git-core-entries "## main\0!! ignored\0?? new\0")
                 '(nil nil (("untracked" . "new"))))))

(ert-deftest tuned-git-core-queue-key-follows-links-and-subfolders ()
  "The same repository through a symlink or a subfolder shares one key."
  (let* ((repo (tuned-git-test-repo))
         (sub (expand-file-name "folder" repo))
         (link (expand-file-name "link" (make-temp-file "tuned-git-link-" t))))
    (unwind-protect
        (progn
          (make-directory sub)
          (make-symbolic-link repo link)
          (should (equal (tuned-git-core-queue-key repo)
                         (tuned-git-core-queue-key link)))
          (should (equal (tuned-git-core-queue-key repo)
                         (tuned-git-core-queue-key
                          (file-name-directory
                           (locate-dominating-file sub ".git"))))))
      (ignore-errors (delete-file link))
      (delete-directory repo t)
      (ignore-errors (delete-directory (file-name-directory link) t)))))

(ert-deftest tuned-git-core-command-adds-network-options-only-for-network ()
  "A push gets the low-speed guard; a status does not."
  (let ((push (tuned-git-core-git-command '("push")))
        (status (tuned-git-core-git-command '("status" "--porcelain"))))
    (should (member "--no-optional-locks" push))
    (should (member "http.lowSpeedLimit=1000" push))
    (should-not (member "http.lowSpeedLimit=1000" status))
    (should (equal (last push 1) '("push")))
    (should (equal (last status 1) '("--porcelain")))))

(ert-deftest tuned-git-core-executable-replaces-only-the-macos-stub ()
  "The stub gives way to the real git; any other git, or none, stays."
  ;; Windows decides "executable" by the file name (.exe), so the temporary
  ;; file would never be one there: the test says which path is executable.
  (let ((real (make-temp-file "tuned-real-git-")))
    (unwind-protect
        (cl-letf (((symbol-function 'file-executable-p)
                   (lambda (file) (equal file real))))
          (let ((tuned-git-core--darwin-real-gits (list "/nonexistent/git" real)))
            ;; macOS with the stub first on PATH: the real binary.
            (cl-letf (((symbol-function 'executable-find) (lambda (&rest _) "/usr/bin/git"))
                      (system-type 'darwin))
              (should (equal (tuned-git-core--resolve-executable) real)))
            ;; macOS with a git of the user's own (Homebrew, say): untouched.
            (cl-letf (((symbol-function 'executable-find) (lambda (&rest _) "/opt/homebrew/bin/git"))
                      (system-type 'darwin))
              (should (equal (tuned-git-core--resolve-executable) "/opt/homebrew/bin/git")))
            ;; Another system: the stub path means nothing there.
            (cl-letf (((symbol-function 'executable-find) (lambda (&rest _) "/usr/bin/git"))
                      (system-type 'gnu/linux))
              (should (equal (tuned-git-core--resolve-executable) "/usr/bin/git")))
            ;; No git at all: the plain name, so the caller's error shows.
            (cl-letf (((symbol-function 'executable-find) (lambda (&rest _) nil))
                      (system-type 'gnu/linux))
              (should (equal (tuned-git-core--resolve-executable) "git")))
            ;; Stub on macOS but no developer tools: keep the stub.
            (let ((tuned-git-core--darwin-real-gits '("/nonexistent/git")))
              (cl-letf (((symbol-function 'executable-find) (lambda (&rest _) "/usr/bin/git"))
                        (system-type 'darwin))
                (should (equal (tuned-git-core--resolve-executable) "/usr/bin/git"))))))
      (delete-file real))))

(ert-deftest tuned-git-core-command-starts-with-the-resolved-git ()
  (let ((tuned-git-core--executable "/some/real/git"))
    (should (equal (car (tuned-git-core-git-command '("status"))) "/some/real/git"))))

(ert-deftest tuned-git-core-git-string-trims-and-reports-failure ()
  "The synchronous helper returns config text, and nil on failure."
  (let ((repo (tuned-git-test-repo)))
    (unwind-protect
        (progn
          (should (equal (tuned-git-core-git-string
                          repo "rev-parse" "--is-inside-work-tree")
                         "true"))
          (should-not (tuned-git-core-git-string repo "no-such-command")))
      (delete-directory repo t))))

(ert-deftest tuned-git-core-git-string-runs-in-its-root ()
  "The helper runs git in ROOT even when the caller's directory is no repository."
  (let ((repo (tuned-git-test-repo))
        (outside (make-temp-file "tuned-git-outside-" t)))
    (unwind-protect
        (let ((default-directory outside))
          (should (equal (tuned-git-core-git-string
                          repo "rev-parse" "--is-inside-work-tree")
                         "true")))
      (delete-directory repo t)
      (delete-directory outside t))))

(ert-deftest tuned-git-core-cancel-refreshes-once-and-leaves-no-lock ()
  "Cancelling the running write drops the queue, refreshes once and removes no lock it did not make."
  (let* ((repo (tuned-git-test-repo))
         (key (tuned-git-core-queue-key repo))
         (refreshes 0)
         (old tuned-git-core--refresh-function))
    (unwind-protect
        (progn
          (setq tuned-git-core--refresh-function
                (lambda (_root) (cl-incf refreshes)))
          (tuned-git-core-enqueue
           (list :root repo :action "sleep" :attempts '(("sleep" "30"))))
          (should (tuned-async-queue-busy-p key))
          (should (tuned-git-core-cancel repo t))
          (should (tuned-async-test-wait-until
                   (lambda () (not (tuned-async-queue-busy-p key))) 10))
          (should (= refreshes 1))
          (should-not (file-exists-p (expand-file-name ".git/index.lock" repo))))
      (setq tuned-git-core--refresh-function old)
      (tuned-jobs-clear-history)
      (delete-directory repo t))))

(provide 'tuned-git-core-tests)
;;; tuned-git-core-tests.el ends here

(ert-deftest tuned-git-core-existing-lock-fails-and-keeps-the-queue ()
  "An existing index.lock makes the write fail without wedging the queue."
  :tags '(:fault)
  (let* ((repo (tuned-git-test-repo))
         (file (expand-file-name "untracked.txt" repo))
         (task nil)
         (original (symbol-function 'tuned-jobs-register)))
    (unwind-protect
        (progn
          (with-temp-file (expand-file-name ".git/index.lock" repo)
            (insert "held\n"))
          (cl-letf (((symbol-function 'tuned-jobs-register)
                     (lambda (&rest args)
                       (setq task (apply original args)))))
            (tuned-git-core-enqueue
             (list :root repo :action "add"
                   :attempts (list (list "add" file)))))
          (should (tuned-async-test-wait-until
                   (lambda () (and task
                                   (memq (tuned-jobs--task-status task)
                                         '(failed done))))
                   20))
          (should (eq (tuned-jobs--task-status task) 'failed))
          (should (file-exists-p (expand-file-name ".git/index.lock" repo))))
      (tuned-jobs-clear-history)
      (delete-directory repo t))))

(ert-deftest tuned-git-core-failing-hook-reports-failure ()
  "A failing pre-commit hook fails the task and leaves HEAD unchanged."
  :tags '(:fault)
  (let* ((repo (tuned-git-test-repo))
         (hook (expand-file-name ".git/hooks/pre-commit" repo))
         (before (tuned-git-test-output repo "rev-parse" "HEAD"))
         (task nil)
         (original (symbol-function 'tuned-jobs-register)))
    (unwind-protect
        (progn
          (tuned-git-test--run repo "add" "untracked.txt")
          (with-temp-file hook (insert "#!/bin/sh\nexit 1\n"))
          (set-file-modes hook #o755)
          (cl-letf (((symbol-function 'tuned-jobs-register)
                     (lambda (&rest args)
                       (setq task (apply original args)))))
            (tuned-git-core-enqueue
             (list :root repo :action "commit"
                   :attempts (list (list "commit" "-m" "test")))))
          (should (tuned-async-test-wait-until
                   (lambda () (and task
                                   (memq (tuned-jobs--task-status task)
                                         '(failed done))))
                   20))
          (should (eq (tuned-jobs--task-status task) 'failed))
          (should (equal before
                         (tuned-git-test-output repo "rev-parse" "HEAD"))))
      (tuned-jobs-clear-history)
      (delete-directory repo t))))

(ert-deftest tuned-git-core-stages-unusual-paths-exactly ()
  "Spaces, a leading dash, non-ASCII, glob characters and a newline survive."
  ;; Windows file names cannot hold `*' or a newline, so the names below
  ;; cannot be created there; the other platforms cover this case.
  (skip-unless (not (eq system-type 'windows-nt)))
  (let* ((repo (tuned-git-test-repo))
         (key (tuned-git-core-queue-key repo))
         (names '("a b.txt" "-dash.txt" "é.txt" "glob*.txt" "line\nbreak.txt")))
    (unwind-protect
        (progn
          (dolist (name names)
            (with-temp-file (expand-file-name name repo) (insert "x\n")))
          (dolist (name names)
            (tuned-git-core-enqueue
             (list :root repo :action "add"
                   :attempts (list (list "add" "--"
                                         (expand-file-name name repo))))))
          (should (tuned-async-test-wait-until
                   (lambda () (not (tuned-async-queue-busy-p key))) 20))
          (let ((status (tuned-git-test-output repo "status" "--porcelain" "-z")))
            (dolist (name names)
              (should (string-match-p (regexp-quote name) status)))))
      (tuned-jobs-clear-history)
      (delete-directory repo t))))

;; GBlame reads `--porcelain', which writes a commit's author and time once.
(ert-deftest tuned-gblame-porcelain-reads-as-line-porcelain ()
  "Completed `--porcelain' records are the `--line-porcelain' records."
  (let ((repo (make-temp-file "tuned-git-blame-" t)))
    (unwind-protect
        (let ((file (expand-file-name "file.txt" repo)))
          (tuned-git-test--run-ok repo "init" "-q")
          (with-temp-file file (insert "a\nb\nc\nd\ne\n"))
          (tuned-git-test--run-ok repo "add" "file.txt")
          (tuned-git-test--run-ok repo "commit" "-qm" "one")
          ;; The first commit's lines end up on both sides of the second's.
          (with-temp-file file (insert "a\nb\nchanged\nd\ne\n"))
          (tuned-git-test--run-ok repo "commit" "-qam" "two")
          ;; And one line is not committed at all.
          (with-temp-file file (insert "a\nb\nchanged\nd\nedited\n"))
          (cl-flet ((records (format)
                      (tuned-gblame--parse
                       (tuned-git-test-output repo "blame" format "--"
                                              "file.txt")))
                    ;; An uncommitted line is dated "now", once per run.
                    (untimed (records)
                      (mapcar (lambda (record)
                                (if (string-match-p "\\`0+\\'" (nth 1 record))
                                    (seq-take record 3)
                                  record))
                              records)))
            (let ((porcelain (records "--porcelain")))
              ;; The point of the format: most lines come without details.
              (should (seq-some (lambda (record) (not (nth 3 record)))
                                porcelain))
              (should (equal (untimed (tuned-gblame--complete porcelain))
                             (untimed (records "--line-porcelain")))))))
      (delete-directory repo t))))

(ert-deftest tuned-gblame-windows-follow-each-other ()
  "Moving in the file or in its GBlame window brings the other along."
  (let ((source (generate-new-buffer "tuned-gblame-test-source"))
        (blame (generate-new-buffer "tuned-gblame-test-blame")))
    (unwind-protect
        (save-window-excursion
          (delete-other-windows)
          (dolist (buffer (list source blame))
            (with-current-buffer buffer
              (dotimes (i 300)
                (insert (format "line %d\n" (1+ i))))
              (goto-char (point-min))))
          (with-current-buffer source
            (setq tuned-gblame--buffer blame))
          (with-current-buffer blame
            (setq tuned-gblame--source source))
          (set-window-buffer (selected-window) source)
          (let ((left (split-window (selected-window) nil 'left))
                (right (selected-window)))
            (set-window-buffer left blame)
            (cl-flet ((show (window line)
                        (let ((position
                               (with-current-buffer (window-buffer window)
                                 (save-excursion
                                   (goto-char (point-min))
                                   (forward-line (1- line))
                                   (point)))))
                          (set-window-start window position)
                          (set-window-point window position)))
                      (lines (window)
                        (cdr (tuned-gblame--view window))))
              (show right 200)
              (tuned-gblame--sync right)
              (should (equal '(200 200) (lines left)))
              ;; The GBlame window moves: the file follows, and stays put
              ;; when asked again.
              (select-window left)
              (show left 40)
              (tuned-gblame--sync)
              (should (equal '(40 40) (lines right)))
              (tuned-gblame--sync right)
              (should (equal '(40 40) (lines left)))
              ;; Scrolled while the file is selected, as by the wheel.
              (select-window right)
              (show left 90)
              (tuned-gblame--sync left)
              (should (equal '(90 90) (lines right))))))
      (kill-buffer source)
      (kill-buffer blame))))

(ert-deftest tuned-gblame-header-line-matches-the-file ()
  "The GBlame window gets a header line when the file's window has one."
  (let ((source (generate-new-buffer "tuned-gblame-test-source"))
        (blame (generate-new-buffer "tuned-gblame-test-blame")))
    (unwind-protect
        (save-window-excursion
          (delete-other-windows)
          (with-current-buffer source
            (setq tuned-gblame--buffer blame))
          (with-current-buffer blame
            (setq tuned-gblame--source source))
          (set-window-buffer (selected-window) source)
          (let ((left (split-window (selected-window) nil 'left))
                (right (selected-window)))
            (set-window-buffer left blame)
            (tuned-gblame--sync right)
            (should-not (tuned-gblame--header-p left))
            (with-current-buffer source
              (setq header-line-format "context"))
            (tuned-gblame--sync right)
            (should (tuned-gblame--header-p left))
            (set-window-parameter right 'header-line-format 'none)
            (tuned-gblame--sync right)
            (should-not (tuned-gblame--header-p left))))
      (kill-buffer source)
      (kill-buffer blame))))

(ert-deftest tuned-gblame-hidden-lines-hide-their-blame ()
  "A fold in the file hides the same lines of the blame."
  (let ((source (generate-new-buffer "tuned-gblame-test-source"))
        (blame (generate-new-buffer "tuned-gblame-test-blame")))
    (unwind-protect
        (save-window-excursion
          (delete-other-windows)
          (dolist (buffer (list source blame))
            (with-current-buffer buffer
              (dotimes (i 10) (insert (format "line %d\n" (1+ i))))
              (goto-char (point-min))))
          (set-window-buffer (selected-window) source)
          (let ((left (split-window (selected-window) nil 'left))
                (right (selected-window)))
            (set-window-buffer left blame)
            (with-current-buffer source
              (goto-char (point-min))
              (forward-line 2)
              (let ((fold (make-overlay (1- (point))
                                        (1- (line-beginning-position 4)))))
                (overlay-put fold 'invisible t))
              (goto-char (point-min)))
            (tuned-gblame--level-rows right left)
            (with-current-buffer blame
              (dolist (line '(1 2 6 7))
                (goto-char (point-min))
                (forward-line (1- line))
                (should (equal (cons line nil)
                               (cons line (invisible-p (point))))))
              (dolist (line '(3 4 5))
                (goto-char (point-min))
                (forward-line (1- line))
                (should (equal (cons line t)
                               (cons line (and (invisible-p (point)) t))))))))
      (kill-buffer source)
      (kill-buffer blame))))

(ert-deftest tuned-gblame-insert-repeats-a-commit-line-for-each-of-its-lines ()
  "A line formatted once reads the same, hash property included, each time."
  (with-temp-buffer
    (tuned-gblame--insert (list (list 3 "aaaaaaaaaa" "Ada" 0)
                                (list 2 "bbbbbbbbbb" "Bo" 0)
                                (list 1 "aaaaaaaaaa" "Ada" 0)))
    (let ((lines (split-string (buffer-string) "\n" t)))
      (should (= 3 (length lines)))
      (should (equal-including-properties (nth 0 lines) (nth 2 lines)))
      (should-not (equal (nth 0 lines) (nth 1 lines))))
    (goto-char (point-min))
    (dolist (hash '("aaaaaaaaaa" "bbbbbbbbbb" "aaaaaaaaaa"))
      (should (equal hash (get-text-property (point) 'tuned-gblame-hash)))
      (forward-line 1))))
