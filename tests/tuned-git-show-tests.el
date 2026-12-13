;;; tuned-git-show-tests.el --- tests for the commit and diff renderer -*- lexical-binding: t; -*-

;; WP3 of doc/quality-test-plan.md.  These are unit tests for the text and
;; face decisions; the process and slot behaviour is covered with the status
;; suite.

;;; Code:

(require 'ert)
(require 'cl-lib)
(require 'tuned-git-show)

(ert-deftest tuned-git-show-splits-many-files ()
  "Each `diff --git' chunk becomes one (PATH . DIFF), spaces included."
  (let* ((text (concat
                "diff --git a/a file b/a file\n"
                "--- a/a file\n+++ b/a file\n@@ -1 +1 @@\n-old\n+new\n"
                "diff --git a/other b/other\n"
                "--- a/other\n+++ b/other\n@@ -1 +1 @@\n-x\n+y\n"))
         (files (tuned-git-show-split-files text)))
    (should (= 2 (length files)))
    (should (equal (car (nth 0 files)) "a file"))
    (should (string-prefix-p "diff --git a/a file" (cdr (nth 0 files))))
    (should (equal (car (nth 1 files)) "other"))))

(ert-deftest tuned-git-show-uses-the-rename-target ()
  "A rename chunk is keyed by the new path."
  (let* ((text (concat "diff --git a/old b/new\n"
                       "similarity index 100%\n"
                       "rename from old\n"
                       "rename to new\n"))
         (files (tuned-git-show-split-files text)))
    (should (equal (car (car files)) "new"))))

(ert-deftest tuned-git-show-inserts-a-hunk-and-returns-its-section ()
  "A hunk becomes a section with a patch and the inserted lines."
  (with-temp-buffer
    (let* ((text (concat "--- a/f\n+++ b/f\n"
                         "@@ -1 +1 @@\n-old\n+new\n"))
           (sections (tuned-git-show-insert-diff "unstaged" "f" text)))
      (should (= 1 (length sections)))
      (let ((section (car sections)))
        (should (eq (plist-get section :kind) 'hunk))
        (should (equal (plist-get section :path) "f"))
        (should (string-match-p "\\+new" (plist-get section :patch))))
      (should (string-match-p "@@ -1 \\+1 @@" (buffer-string)))
      (should (string-match-p "\\+new" (buffer-string))))))

(ert-deftest tuned-git-show-binary-diff-has-no-section ()
  "A binary diff inserts its header notes and returns no section."
  (with-temp-buffer
    (let ((sections (tuned-git-show-insert-diff
                     "staged" "img.png"
                     "diff --git a/img.png b/img.png\nBinary files differ\n")))
      (should-not sections)
      (should (string-match-p "Binary files differ" (buffer-string))))))

(ert-deftest tuned-git-show-keeps-a-parenthesis-that-starts-a-subject ()
  "`(WIP) fix' without refs is shown whole, and not as a ref named WIP."
  (with-temp-buffer
    (tuned-git-show-insert-commit "abc1234\t\t(WIP) fix it")
    (should (string-match-p "abc1234 (WIP) fix it" (buffer-string)))
    (should-not (get-text-property (+ (point-min) 8) 'face))))

(ert-deftest tuned-git-show-inserts-a-commit-with-faces ()
  "A log line keeps its hash property and drops HEAD decoration."
  (with-temp-buffer
    (tuned-git-show-insert-commit
     "abc1234\tHEAD -> main, origin/main\ta subject")
    (should (equal (get-text-property (point-min) 'tuned-git-status-commit)
                   "abc1234"))
    (should (string-match-p "abc1234" (buffer-string)))
    (should (string-match-p "origin/main" (buffer-string)))
    (should-not (string-match-p "HEAD ->" (buffer-string)))
    (should (string-match-p "a subject" (buffer-string)))))

;; Proved in lean/Tuned/GitDiffPath.lean: the path is found by length, so it
;; may hold spaces, `b/' or anything else.
(ert-deftest tuned-git-show-diff-path-reads-awkward-paths ()
  (dolist (path '("a" "my file.txt" "x b/y" "a/b/c" "b/" "dir with  two  spaces/f"))
    (let ((lines (list (format "diff --git a/%s b/%s" path path) "index 1..2 100644")))
      (should (equal (tuned-git-show--diff-path lines) path))))
  ;; A header naming two different paths names none.
  (should-not (tuned-git-show--diff-path (list "diff --git a/x b/y")))
  (should-not (tuned-git-show--diff-path (list "diff --git a/ b/"))))

(ert-deftest tuned-git-show-colours-log-refs-by-kind ()
  "Local, remote and tag decorations are shortened and coloured; HEADs go."
  (with-temp-buffer
    (tuned-git-show-insert-commit
     (concat "abc1234\tHEAD -> refs/heads/main, tag: refs/tags/v1, "
             "refs/remotes/fork/topic/x, refs/remotes/fork/HEAD, "
             "refs/heads/topic/base\tsubject"))
    (should (equal "abc1234 v1 fork/topic/x topic/base subject\n" (buffer-string)))
    (pcase-dolist (`(,text . ,face)
                   '(("v1" . tuned-git-status-tag)
                     ("fork/" . tuned-git-status-remote)
                     ("topic/base" . tuned-git-status-branch)))
      (goto-char (point-min))
      (search-forward text)
      (should (eq face (get-text-property (match-beginning 0) 'face))))))

(ert-deftest tuned-git-show-faces-follow-magit-faces ()
  "Each status face takes its colour from a Magit face, declared here."
  (pcase-dolist (`(,face . ,magit)
                 '((tuned-git-status-heading . magit-section-heading)
                   (tuned-git-status-hunk-heading . magit-diff-hunk-heading)
                   (tuned-git-status-added . magit-diff-added)
                   (tuned-git-status-removed . magit-diff-removed)
                   (tuned-git-status-context . magit-diff-context)
                   (tuned-git-status-hash . magit-hash)
                   (tuned-git-status-branch . magit-branch-local)
                   (tuned-git-status-remote . magit-branch-remote)
                   (tuned-git-status-section-highlight . magit-section-highlight)
                   (tuned-git-status-hunk-heading-highlight
                    . magit-diff-hunk-heading-highlight)
                   (tuned-git-status-added-highlight . magit-diff-added-highlight)
                   (tuned-git-status-removed-highlight
                    . magit-diff-removed-highlight)
                   (tuned-git-status-context-highlight
                    . magit-diff-context-highlight)))
    (should (facep magit))
    (should (eq magit (face-attribute face :inherit)))))

(provide 'tuned-git-show-tests)
;;; tuned-git-show-tests.el ends here
