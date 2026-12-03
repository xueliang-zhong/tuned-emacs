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

(provide 'tuned-git-status-tests)
;;; tuned-git-status-tests.el ends here
