;;; tuned-default-config-tests.el --- tests for a new user's start -*- lexical-binding: t; -*-

;; What a new user starts with: nothing of the author's may be needed.

;;; Code:

(require 'ert)

(defconst tuned-default-config-test--root
  (file-name-as-directory
   (expand-file-name ".." (file-name-directory
                           (or load-file-name buffer-file-name))))
  "The tuned-emacs checkout, captured while this file is loaded.")

(ert-deftest tuned-default-config-shared-keys-name-no-personal-command ()
  "Everyone loads lisp/, so none of it may call the author's own commands."
  (let (found)
    (dolist (file (directory-files
                   (expand-file-name "lisp" tuned-default-config-test--root)
                   t "\\`tuned-.*\\.el\\'"))
      (with-temp-buffer
        (insert-file-contents file)
        (when (re-search-forward "#'xueliang-[a-z-]+" nil t)
          (push (list (file-name-nondirectory file) (match-string 0)) found))))
    (should-not found)))

(provide 'tuned-default-config-tests)
;;; tuned-default-config-tests.el ends here
