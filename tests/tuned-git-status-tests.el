;;; tuned-git-status-tests.el --- tests for the status buffer's pure helpers -*- lexical-binding: t; -*-

;; Run: emacs -Q --batch -L tuned-emacs/lisp -L tuned-emacs/tests \
;;        -l tuned-emacs/tests/tuned-git-status-tests.el -f ert-run-tests-batch-and-exit

;; These cover the decisions the status buffer makes without running git:
;; which files a section acts on, how a batch is worded, the unstage
;; fallback, the upstream split, the repository root, and which file-watch
;; events can change the status.  The process and render behaviour is
;; covered by the async and jobs suites.

(require 'ert)
(require 'cl-lib)
(require 'tuned-git-status)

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

(ert-deftest tuned-git-status-upstream-splits-remote-and-branch ()
  "The upstream `origin/main' splits at the first slash, and no upstream gives nil."
  (with-temp-buffer
    (setq-local tuned-git-status--head-upstream "origin/feature/x")
    (should (equal '("origin" . "feature/x") (tuned-git-status--upstream-parts))))
  (with-temp-buffer
    (setq-local tuned-git-status--head-upstream nil)
    (should-not (tuned-git-status--upstream-parts))))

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

(provide 'tuned-git-status-tests)
;;; tuned-git-status-tests.el ends here
