;;; tuned-git-status-tests.el --- tests for the status buffer's pure helpers -*- lexical-binding: t; -*-

;; Run: emacs -Q --batch -L tuned-emacs/lisp -L tuned-emacs/tests \
;;        -l tuned-emacs/tests/tuned-git-status-tests.el -f ert-run-tests-batch-and-exit

;; These cover the decisions the status buffer makes without running git:
;; which files a section acts on, how a batch is worded, the unstage
;; fallback, the repository root, and which file-watch
;; events can change the status.  The process and render behaviour is
;; covered by the async and jobs suites.

(require 'ert)
(require 'cl-lib)
(require 'tuned-git-status)
(require 'tuned-git-test-kit)

(ert-deftest tuned-git-status-section-files-follows-the-kind ()
  "A section acts on its files, a file or a hunk on its own path."
  (should (equal '("a" "b")
                 (tuned-git-status--section-files '(:kind section :files ("a" "b")))))
  (should (equal '("x.el")
                 (tuned-git-status--section-files '(:kind file :path "x.el"))))
  (should (equal '("x.el")
                 (tuned-git-status--section-files '(:kind hunk :path "x.el")))))

(ert-deftest tuned-git-status-describe-files-names-one-or-counts ()
  "A message names one file, and counts several."
  (should (equal "init.el" (tuned-git-status--describe-files '("init.el"))))
  (should (equal "3 files" (tuned-git-status--describe-files '("a" "b" "c")))))

(ert-deftest tuned-git-status-unstage-tries-reset-then-rm ()
  "Unstaging tries `git reset HEAD' first, and `git rm --cached' for a repository without commits."
  (should (equal '(("reset" "-q" "HEAD" "--" "a" "b")
                   ("rm" "--cached" "-q" "-r" "--" "a" "b"))
                 (tuned-git-status--unstage-attempts '("a" "b")))))

(ert-deftest tuned-git-status-root-is-the-dominating-git-folder ()
  "The root is the folder that holds .git, found from a subfolder."
  (let* ((root (file-name-as-directory (make-temp-file "tuned-status-root" t)))
         (sub (expand-file-name "lisp/" root)))
    (unwind-protect
        (progn
          (make-directory (expand-file-name ".git" root))
          (make-directory sub)
          (let ((default-directory sub))
            (should (file-equal-p root (tuned-git-status--root)))))
      (delete-directory root t))))

(ert-deftest tuned-git-status-relevant-event-skips-noise ()
  "Lock files, backups and most of .git do not change the status; the state files and refs do."
  (let ((root "/repo/"))
    (should-not (tuned-git-status--relevant-event-p root "/repo/a.el.lock"))
    (should-not (tuned-git-status--relevant-event-p root "/repo/.#a.el"))
    (should-not (tuned-git-status--relevant-event-p root "/repo/a.el~"))
    (should-not (tuned-git-status--relevant-event-p root "/repo/.git/objects/ab/cd"))
    (should-not (tuned-git-status--relevant-event-p root "/repo/.git/logs/HEAD"))
    (should (tuned-git-status--relevant-event-p root "/repo/a.el"))
    (should (tuned-git-status--relevant-event-p root "/repo/.git/index"))
    (should (tuned-git-status--relevant-event-p root "/repo/.git/refs/heads/main"))))

(ert-deftest tuned-git-status-gives-each-repository-its-own-buffer ()
  "Two repositories of one directory name do not share a status buffer."
  (let* ((parent (file-truename (make-temp-file "tuned-git-two-" t)))
         (one (file-name-as-directory (expand-file-name "one/proj" parent)))
         (two (file-name-as-directory (expand-file-name "two/proj" parent)))
         (before (buffer-list))
         (tuned-git-status-auto-refresh nil)
         root)
    (unwind-protect
        (cl-letf (((symbol-function 'tuned-git-status--root) (lambda (&rest _) root))
                  ((symbol-function 'tuned-git-status--load) #'ignore)
                  ((symbol-function 'executable-find) (lambda (&rest _) "git")))
          (make-directory one t)
          (make-directory two t)
          (dolist (directory (list one two one))
            (setq root directory)
            (tuned-git-status t))
          (let ((status (seq-remove (lambda (buffer) (memq buffer before))
                                    (buffer-list))))
            (setq status (seq-filter (lambda (buffer)
                                       (string-prefix-p "*git-status: proj"
                                                        (buffer-name buffer)))
                                     status))
            (should (= (length status) 2))
            (should (equal (sort (mapcar (lambda (buffer)
                                           (buffer-local-value 'default-directory
                                                               buffer))
                                         status)
                                 #'string<)
                           (list one two)))))
      (dolist (buffer (buffer-list))
        (unless (memq buffer before)
          (when (string-prefix-p "*git-status: proj" (buffer-name buffer))
            (kill-buffer buffer))))
      (delete-directory parent t))))

;;; Diffs that are inserted only when wanted

(defconst tuned-git-status-tests--diff
  (concat "diff --git a/f.c b/f.c\nindex 1..2 100644\n--- a/f.c\n+++ b/f.c\n"
          "@@ -1 +1 @@\n-old\n+new\n@@ -9 +9 @@\n context\n+added\n"))

(defun tuned-git-status-tests--render (porcelain keys)
  "Render PORCELAIN here, with the lazy diff under each of KEYS."
  (let ((diffs (make-hash-table :test #'equal))
        (inhibit-message t))
    (dolist (key keys)
      (puthash key tuned-git-status-tests--diff diffs))
    (tuned-git-status--render (current-buffer) "" porcelain 0 0 diffs)))

(defun tuned-git-status-tests--sections ()
  "What the section list says, order included."
  (mapcar (lambda (section)
            (mapcar (lambda (key) (plist-get section key))
                    '(:key :kind :status :heading-start :content-start
                      :content-end :patch)))
          tuned-git-status--sections))

(ert-deftest tuned-git-status-folded-diffs-are-inserted-on-demand ()
  "A folded file has no diff text; unfolding gives what a full render has."
  (let ((porcelain "## main\0MM f.c\0 M g.c\0")
        (keys '("unstaged:f.c" "staged:f.c" "unstaged:g.c"))
        lazy)
    (with-temp-buffer
      (tuned-git-status-mode)
      (tuned-git-status-tests--render porcelain keys)
      (should-not (string-match-p "@@" (buffer-string)))
      (tuned-git-status-toggle-files)
      (setq lazy (list (buffer-string) (tuned-git-status-tests--sections))))
    (with-temp-buffer
      (tuned-git-status-mode)
      (cl-letf (((symbol-function 'tuned-git-status--wanted-p)
                 (lambda (&rest _) t)))
        (tuned-git-status-tests--render porcelain keys))
      (tuned-git-status-toggle-files)
      (should (equal (car lazy) (buffer-string)))
      (should (equal (cadr lazy) (tuned-git-status-tests--sections))))))

(ert-deftest tuned-git-status-point-follows-a-hunk-into-a-folded-file ()
  "Staging moves a hunk into a file that was never unfolded."
  (with-temp-buffer
    (tuned-git-status-mode)
    (tuned-git-status-tests--render "## main\0 M f.c\0" '("unstaged:f.c"))
    (re-search-forward "f\\.c")
    (tuned-git-status-toggle)
    (re-search-forward "^@@ -9")
    (beginning-of-line)
    (tuned-git-status--save-point)
    (tuned-git-status-tests--render "## main\0M  f.c\0" '("staged:f.c"))
    (should (looking-at-p "@@ -9 "))
    (should-not (invisible-p (point)))))

(ert-deftest tuned-git-status-nearest-section-counts-lines-once ()
  "The one-pass line numbers are those of `line-number-at-pos'."
  (with-temp-buffer
    (tuned-git-status-mode)
    (tuned-git-status-tests--render "## main\0MM f.c\0 M g.c\0?? h\0"
                                    '("unstaged:f.c" "staged:f.c"
                                      "unstaged:g.c"))
    (tuned-git-status-toggle-files)
    (let ((lines (tuned-git-status--heading-lines)))
      (dolist (section tuned-git-status--sections)
        (should (= (line-number-at-pos (plist-get section :heading-start))
                   (gethash section lines)))))))

;;; Where `F' and `p' go (lean/Tuned/GitPullTarget.lean)

(defmacro tuned-git-status-tests--in (directory branch &rest body)
  "Run BODY in a buffer on BRANCH of DIRECTORY, with a neutral git setup."
  (declare (indent 2))
  `(let ((process-environment (tuned-git-test--environment)))
     (with-temp-buffer
       (setq default-directory (file-name-as-directory ,directory))
       (setq-local tuned-git-status--head-branch ,branch)
       ,@body)))

(defun tuned-git-status-tests--branch (repo)
  "Return the checked-out branch of REPO."
  (tuned-git-test-output repo "rev-parse" "--abbrev-ref" "HEAD"))

(ert-deftest tuned-git-status-upstream-comes-from-the-configuration ()
  "A local upstream with a slash is not taken for a remote and a branch."
  (tuned-git-test-with-repo repo
    (let ((branch (tuned-git-status-tests--branch repo)))
      (tuned-git-status-tests--in repo branch
        (should-not (tuned-git-status--upstream-parts)))
      (tuned-git-test--run-ok repo "branch" "topic/base")
      (tuned-git-test--run-ok repo "branch" "-q" "-u" "topic/base")
      (tuned-git-status-tests--in repo branch
        (should (equal '("." . "topic/base")
                       (tuned-git-status--upstream-parts))))
      (tuned-git-status-tests--in repo nil
        (should-not (tuned-git-status--upstream-parts))))))

(defun tuned-git-status-tests--job (repo branch command)
  "Return the git arguments COMMAND would queue on BRANCH of REPO."
  (let (job)
    (tuned-git-status-tests--in repo branch
      (cl-letf (((symbol-function 'tuned-git-status--enqueue)
                 (lambda (queued) (setq job queued))))
        (funcall command)))
    (car (plist-get job :attempts))))

(ert-deftest tuned-git-status-pull-menu-names-its-source ()
  "Each pull names a remote and a branch and only fast-forwards."
  (let* ((fixture (tuned-git-test-remote-with-peer))
         (repo (plist-get fixture :repo))
         (branch (tuned-git-status-tests--branch repo))
         (pull (list "pull" "--no-rebase" "--ff-only" "origin"
                     (concat "refs/heads/" branch))))
    (unwind-protect
        (progn
          (should (equal pull (tuned-git-status-tests--job
                               repo branch
                               #'tuned-git-status-pull-from-upstream)))
          (should (equal pull (tuned-git-status-tests--job
                               repo branch
                               #'tuned-git-status-pull-from-pushremote)))
          (tuned-git-test--run-ok repo "config"
                                  (format "branch.%s.pushRemote" branch) "fork")
          (should (equal "fork"
                         (nth 3 (tuned-git-status-tests--job
                                 repo branch
                                 #'tuned-git-status-pull-from-pushremote))))
          (cl-letf (((symbol-function 'completing-read)
                     (lambda (prompt &rest _)
                       (if (string-prefix-p "Branch" prompt) "side" "origin"))))
            (should (equal "refs/heads/side"
                           (nth 4 (tuned-git-status-tests--job
                                   repo branch
                                   #'tuned-git-status-pull-elsewhere)))))
          (tuned-git-status-tests--in repo branch
            (should (equal (list branch)
                           (tuned-git-status--remote-branches "origin")))))
      (dolist (key '(:repo :peer :remote))
        (delete-directory (plist-get fixture key) t)))))

(ert-deftest tuned-git-status-pull-refuses-without-a-source ()
  "No upstream and no push remote: a `user-error', and nothing is queued."
  (tuned-git-test-with-repo repo
    (let ((branch (tuned-git-status-tests--branch repo)))
      (dolist (command '(tuned-git-status-pull-from-upstream
                         tuned-git-status-pull-from-pushremote))
        (should-error (tuned-git-status-tests--job repo branch command)
                      :type 'user-error)))))

(ert-deftest tuned-git-status-pull-never-rebases-or-merges ()
  "A diverged branch stays where it is, even with `pull.rebase' set."
  (let* ((fixture (tuned-git-test-remote-with-peer))
         (repo (plist-get fixture :repo))
         (branch (tuned-git-status-tests--branch repo)))
    (unwind-protect
        (progn
          (tuned-git-test--run-ok repo "config" "pull.rebase" "true")
          (tuned-git-test--run-ok repo "commit" "-qam" "local")
          (let ((head (tuned-git-test-output repo "rev-parse" "HEAD")))
            (should-not
             (zerop (apply #'tuned-git-test--run repo
                           (tuned-git-status-tests--job
                            repo branch #'tuned-git-status-pull-from-upstream))))
            (should (equal head (tuned-git-test-output repo "rev-parse" "HEAD")))))
      (dolist (key '(:repo :peer :remote))
        (delete-directory (plist-get fixture key) t)))))

;;; The sections that arrive late (lean/Tuned/GitStatusExtras.lean)

(defconst tuned-git-status-tests--kinds '(merge stash unpushed unpulled))

(defun tuned-git-status-tests--answer (kind load)
  "Answer the read for KIND as load number LOAD."
  (tuned-git-status--extra-answer
   (current-buffer) kind (format "abc%d\t\t%s of %d\n" load kind load) 0))

(defun tuned-git-status-tests--shown (kind)
  "Return the load whose KIND section is on screen, or nil."
  (save-excursion
    (goto-char (point-min))
    (and (re-search-forward (format "%s of \\([0-9]+\\)" kind) nil t)
         (string-to-number (match-string 1)))))

(defun tuned-git-status-tests--permutations (list)
  "Return every order of LIST."
  (if (null list)
      '(nil)
    (seq-mapcat (lambda (item)
                  (mapcar (lambda (rest) (cons item rest))
                          (tuned-git-status-tests--permutations
                           (remq item list))))
                list)))

(ert-deftest tuned-git-status-extra-sections-arrive-in-any-order ()
  "In every order of the core and extra answers: nothing is drawn before the
core, nothing leaves the screen or goes back, and it ends on the newest load."
  (dolist (order (tuned-git-status-tests--permutations
                  (cons 'core tuned-git-status-tests--kinds)))
    (with-temp-buffer
      (tuned-git-status-mode)
      (dolist (load '(1 2))
        (let ((seen (mapcar #'tuned-git-status-tests--shown
                            tuned-git-status-tests--kinds)))
          (dolist (event order)
            (if (eq event 'core)
                (tuned-git-status-tests--render
                 "## main...origin/main\0 M f.c\0" '("unstaged:f.c"))
              (tuned-git-status-tests--answer event load))
            (when (and (= load 1) (not tuned-git-status--sections))
              (should (= (buffer-size) 0)))
            (let ((now (mapcar #'tuned-git-status-tests--shown
                               tuned-git-status-tests--kinds)))
              (cl-mapc (lambda (before after)
                         (when before
                           (should after)
                           (should (>= after before))))
                       seen now)
              (setq seen now))))
        (dolist (kind tuned-git-status-tests--kinds)
          (should (eql load (tuned-git-status-tests--shown kind))))
        ;; The merge line is under the head, the lists are in their order
        ;; before the recent commits.
        (should (string-match-p
                 (concat "\\`Head:.*\nMerge: +origin/main merge of [0-9]\n\n"
                         "\\(?:.\\|\n\\)*Stashes (1)\\(?:.\\|\n\\)*Unpushed commits (1)"
                         "\\(?:.\\|\n\\)*Unpulled commits (1)"
                         "\\(?:.\\|\n\\)*Recent commits")
                 (buffer-string)))))))

(ert-deftest tuned-git-status-extra-section-in-place-equals-a-render ()
  "Drawing a late section gives the text and sections a full render gives."
  (let (late)
    (with-temp-buffer
      (tuned-git-status-mode)
      (tuned-git-status-tests--render "## main...origin/main\0 M f.c\0" '("unstaged:f.c"))
      (mapc (lambda (kind) (tuned-git-status-tests--answer kind 1))
            '(unpulled merge stash unpushed))
      (setq late (list (buffer-string)
                       (sort (tuned-git-status-tests--sections)
                             (lambda (a b) (< (nth 3 a) (nth 3 b))))))
      (tuned-git-status-tests--render "## main...origin/main\0 M f.c\0" '("unstaged:f.c"))
      (should (equal (car late) (buffer-string)))
      (should (equal (cadr late)
                     (sort (tuned-git-status-tests--sections)
                           (lambda (a b) (< (nth 3 a) (nth 3 b)))))))))

(ert-deftest tuned-git-status-extra-section-leaves-point-on-its-line ()
  "Point below a section that appears, changes or goes stays on its text."
  (with-temp-buffer
    (tuned-git-status-mode)
    (tuned-git-status-tests--render "## main\0 M f.c\0" '("unstaged:f.c"))
    (re-search-forward "^Recent commits")
    (beginning-of-line)
    (dolist (output '("a1\t\tone\n" "a1\t\tone\nb2\t\ttwo\n" ""))
      (tuned-git-status--extra-answer (current-buffer) 'stash output 0)
      (should (looking-at-p "Recent commits")))
    (tuned-git-status--extra-answer (current-buffer) 'unpushed "" 128)
    (should-not (string-match-p "Unpushed" (buffer-string)))))

(ert-deftest tuned-git-status-lists-stashes-and-unpushed-and-unpulled ()
  "The real reads fill the three sections."
  (let* ((fixture (tuned-git-test-remote-with-peer))
         (repo (plist-get fixture :repo))
         (tuned-git-status-auto-refresh nil)
         (process-environment (tuned-git-test--environment))
         buffer)
    (unwind-protect
        (progn
          (tuned-git-test--run-ok repo "fetch" "-q")
          (tuned-git-test--run-ok repo "commit" "-qam" "mine")
          (with-temp-file (expand-file-name "file-0.txt" repo) (insert "wip\n"))
          (tuned-git-test--run-ok repo "stash" "push" "-qm" "wip")
          (let ((default-directory (file-name-as-directory repo)))
            (tuned-git-status t)
            (setq buffer (tuned-git-status--buffer-for-root repo)))
          (tuned-git-test-wait-for-status buffer)
          (with-current-buffer buffer
            (dolist (expected '("Merge:    origin/" "Stashes (1)" "stash@{0}" "Unpushed commits (1)"
                                "Unpulled commits (1)" "from the peer"))
              (should (string-search expected (buffer-string))))
            ;; The head line repeats the subject: count commit lines.
            (should (= 1 (how-many "^[0-9a-f]+ .*mine$"
                                   (point-min) (point-max))))))
      (when (buffer-live-p buffer) (kill-buffer buffer))
      (dolist (key '(:repo :peer :remote))
        (delete-directory (plist-get fixture key) t)))))

;;; A commit is listed once

(defun tuned-git-status-tests--count (text)
  "Return how often TEXT appears in this buffer."
  (how-many (regexp-quote text) (point-min) (point-max)))

(ert-deftest tuned-git-status-lists-an-unpushed-commit-once ()
  "Recent commits leave out the unpushed ones, and take them back after."
  (with-temp-buffer
    (tuned-git-status-mode)
    (let ((inhibit-message t)
          (log "a1\t\tnewest\nb2\t\tpushed\n")
          (diffs (make-hash-table :test #'equal)))
      (tuned-git-status--render (current-buffer) log "## main\0" 0 0 diffs)
      (tuned-git-status--extra-answer (current-buffer) 'unpushed
                                      "a1\t\tnewest\n" 0)
      (should (= 1 (tuned-git-status-tests--count "a1 newest")))
      (should (string-match-p "Recent commits\nb2 pushed\n\\'" (buffer-string)))
      (let ((late (buffer-string)))
        (tuned-git-status--render (current-buffer) log "## main\0" 0 0 diffs)
        (should (equal late (buffer-string))))
      (tuned-git-status--extra-answer (current-buffer) 'unpushed "" 0)
      (should (string-match-p "Recent commits\na1 newest\nb2 pushed\n\\'"
                              (buffer-string))))))

;;; The current section

(defun tuned-git-status-tests--highlight ()
  "Return the highlighted text and the faces over it, after a command."
  (tuned-git-status--highlight)
  (let ((overlays (sort (copy-sequence tuned-git-status--highlights)
                        (lambda (a b) (< (overlay-start a) (overlay-start b))))))
    (cons (mapconcat (lambda (overlay)
                       (buffer-substring-no-properties
                        (overlay-start overlay) (overlay-end overlay)))
                     overlays "")
          (mapcar (lambda (overlay) (overlay-get overlay 'face)) overlays))))

(ert-deftest tuned-git-status-highlights-what-a-key-would-act-on ()
  "A file takes its diff, a hunk only itself, each line in its brighter face."
  (with-temp-buffer
    (tuned-git-status-mode)
    (tuned-git-status-tests--render "## main\0 M f.c\0" '("unstaged:f.c"))
    (tuned-git-status--extra-answer (current-buffer) 'stash
                                    "a1\t\tone\nb2\t\ttwo\n" 0)
    ;; A theme may give the section highlight as `hl-line'.
    (should (facep 'hl-line))
    (re-search-forward "f\\.c")
    (tuned-git-status-toggle)
    (should (string-prefix-p "modified   f.c\n@@ -1 +1 @@"
                             (car (tuned-git-status-tests--highlight))))
    (re-search-forward "^@@ -9")
    (should (equal (cons "@@ -9 +9 @@\n context\n+added\n"
                         '(tuned-git-status-hunk-heading-highlight
                           tuned-git-status-context-highlight
                           tuned-git-status-added-highlight))
                   (tuned-git-status-tests--highlight)))
    ;; In a list of commits a line stands for itself; its title for all.
    (re-search-forward "two")
    (should (equal "b2 two\n" (car (tuned-git-status-tests--highlight))))
    (re-search-backward "^Stashes")
    (should (equal "Stashes (2)\na1 one\nb2 two\n"
                   (car (tuned-git-status-tests--highlight))))
    ;; The head belongs to no section.
    (goto-char (point-min))
    (should (equal "" (car (tuned-git-status-tests--highlight))))))

;;; The diff of one file

(ert-deftest tuned-git-status-file-diff-goes-to-the-file ()
  "The file's diff is unfolded and point is on it, though others come first;
a file with staged changes only is found too."
  (skip-unless (executable-find "git"))
  (let* ((repo (file-name-as-directory
                (tuned-git-test-repo :modified 3 :untracked t)))
         (process-environment (tuned-git-test--environment))
         (vc-handled-backends nil)
         (status nil))
    (unwind-protect
        (cl-flet ((diff-of (name)
                    (with-current-buffer
                        (find-file-noselect (expand-file-name name repo))
                      (tuned-git-status-file-diff))
                    (setq status (tuned-git-status--buffer-for-root repo))
                    (tuned-git-test-wait-for-status status)
                    (with-current-buffer status
                      (let ((section (tuned-git-status--section-at-point)))
                        (list (plist-get section :status)
                              (plist-get section :path)
                              (< (plist-get section :content-start)
                                 (plist-get section :content-end))
                              (tuned-git-status--expanded-p section))))))
          (should (equal (diff-of "file-2.txt")
                         '(unstaged "file-2.txt" t t)))
          ;; Asked again with the status already drawn.
          (tuned-git-test--run-ok repo "add" "file-1.txt")
          (should (equal (diff-of "file-1.txt")
                         '(staged "file-1.txt" t t))))
      (dolist (buffer (buffer-list))
        (when (or (eq buffer status)
                  (and (buffer-file-name buffer)
                       (file-in-directory-p (buffer-file-name buffer) repo)))
          (kill-buffer buffer)))
      (delete-directory repo t))))

(ert-deftest tuned-git-status-file-diff-survives-a-refresh-and-finds-folders ()
  "A refresh before the render keeps the aim; a file in a new folder is found
at the folder; a file without changes leaves point at the top."
  (skip-unless (executable-find "git"))
  (let* ((repo (file-name-as-directory
                (tuned-git-test-repo :modified 3 :untracked nil)))
         (process-environment (tuned-git-test--environment))
         (vc-handled-backends nil)
         (status nil))
    (unwind-protect
        (cl-flet ((diff-of (name &optional refresh)
                    (with-current-buffer
                        (find-file-noselect (expand-file-name name repo))
                      (tuned-git-status-file-diff))
                    (setq status (tuned-git-status--buffer-for-root repo))
                    ;; What the file watch does.
                    (when refresh
                      (with-current-buffer status
                        (tuned-git-status t)))
                    (tuned-git-test-wait-for-status status)
                    (with-current-buffer status
                      (if (= (point) (point-min))
                          'top
                        (plist-get (tuned-git-status--section-at-point) :path)))))
          (make-directory (expand-file-name "new" repo))
          (write-region "x\n" nil (expand-file-name "new/a.txt" repo) nil 'silent)
          (should (equal (diff-of "file-2.txt" t) "file-2.txt"))
          (should (equal (diff-of "new/a.txt") "new/"))
          (should (eq (diff-of "file-5.txt") 'top)))
      (dolist (buffer (buffer-list))
        (when (or (eq buffer status)
                  (and (buffer-file-name buffer)
                       (file-in-directory-p (buffer-file-name buffer) repo)))
          (kill-buffer buffer)))
      (delete-directory repo t))))

(ert-deftest tuned-git-status-file-diff-needs-a-file ()
  (with-temp-buffer
    (should-error (tuned-git-status-file-diff) :type 'user-error)))

(provide 'tuned-git-status-tests)
;;; tuned-git-status-tests.el ends here
