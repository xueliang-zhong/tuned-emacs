;;; tuned-key-bindings-tests.el --- tests for the key listing caches -*- lexical-binding: t; -*-

;; Run with the profile loaded, since the module needs Evil, which -Q lacks:
;;   emacs --batch --init-directory ~/.emacs-profiles/tuned-emacs \
;;     -l ~/.emacs-profiles/tuned-emacs/early-init.el \
;;     -l ~/.emacs-profiles/tuned-emacs/init.el \
;;     -L tests -l tests/tuned-key-bindings-tests.el -f ert-run-tests-batch-and-exit
;;
;; The all-keys listing keeps two caches: the first documentation line of
;; each command, and the candidates themselves, which a file load clears.
;; The keymap walk and `documentation' are stubbed with counters, so these
;; tests do not depend on what the profile binds.

;;; Code:

(require 'ert)
(require 'cl-lib)
(require 'tuned-key-bindings)

(ert-deftest tuned-key-bindings-doc-line-is-read-once-per-function ()
  "A command's first documentation line is read once, then kept."
  (defun tuned-kb-test-doc-command () "First line here.\n\nMore text." nil)
  (let ((reads 0)
        (tuned-leader--doc-cache (make-hash-table :test 'eq)))
    (cl-letf (((symbol-function 'documentation)
               (let ((real (symbol-function 'documentation)))
                 (lambda (&rest args) (cl-incf reads) (apply real args)))))
      (should (equal "First line here." (tuned-leader--doc-line 'tuned-kb-test-doc-command)))
      (should (equal "First line here." (tuned-leader--doc-line 'tuned-kb-test-doc-command)))
      (should (= 1 reads)))))

(ert-deftest tuned-key-bindings-doc-line-follows-a-redefinition ()
  "A command redefined with a new docstring gets its new first line."
  (defun tuned-kb-test-redefined () "Old line." nil)
  (let ((tuned-leader--doc-cache (make-hash-table :test 'eq)))
    (should (equal "Old line." (tuned-leader--doc-line 'tuned-kb-test-redefined)))
    (defun tuned-kb-test-redefined () "New line." nil)
    (should (equal "New line." (tuned-leader--doc-line 'tuned-kb-test-redefined)))))

(ert-deftest tuned-key-bindings-doc-line-of-a-missing-command-is-empty ()
  "A symbol with no function has an empty documentation line."
  (let ((tuned-leader--doc-cache (make-hash-table :test 'eq)))
    (should (equal "" (tuned-leader--doc-line 'tuned-kb-test-no-such-command)))
    (should (equal "" (tuned-leader--doc-line nil)))))

(ert-deftest tuned-key-bindings-candidates-are-walked-once ()
  "The keymap walk runs once; later calls use the candidates kept."
  (let ((walks 0)
        (tuned-key-bindings--candidates nil))
    (cl-letf (((symbol-function 'tuned-key-bindings--all-sources) (lambda () nil))
              ((symbol-function 'tuned-key-bindings--entries)
               (lambda (_sources)
                 (cl-incf walks)
                 (list (list "a" "" 'ignore)))))
      (should (= 1 (length (tuned-key-bindings--candidate-alist))))
      (should (= 1 (length (tuned-key-bindings--candidate-alist))))
      (should (= 1 walks)))))

(ert-deftest tuned-key-bindings-a-file-load-clears-the-candidates ()
  "After a file loads, the next use walks the keymaps again."
  (let ((walks 0)
        (tuned-key-bindings--candidates nil)
        (tuned-key-bindings--candidates-timer nil))
    (cl-letf (((symbol-function 'tuned-key-bindings--all-sources) (lambda () nil))
              ((symbol-function 'tuned-key-bindings--entries)
               (lambda (_sources)
                 (cl-incf walks)
                 (list (list "a" "" 'ignore)))))
      (tuned-key-bindings--candidate-alist)
      (tuned-key-bindings--after-load "some-file.el")
      (should-not tuned-key-bindings--candidates)
      (tuned-key-bindings--candidate-alist)
      (should (= 2 walks)))))

(ert-deftest tuned-key-bindings-a-file-load-schedules-a-rebuild-when-idle ()
  "In an interactive Emacs, a load schedules one idle rebuild, not one per load."
  (let ((tuned-key-bindings--candidates nil)
        (tuned-key-bindings--candidates-timer nil)
        (noninteractive nil))
    (cl-letf (((symbol-function 'run-with-idle-timer)
               (lambda (&rest _) 'timer-stub)))
      (tuned-key-bindings--after-load "a.el")
      (should (eq 'timer-stub tuned-key-bindings--candidates-timer))
      (tuned-key-bindings--after-load "b.el")
      (should (eq 'timer-stub tuned-key-bindings--candidates-timer)))))

(ert-deftest tuned-sk-cycle-theme-enables-a-known-theme-without-loading-it ()
  "A theme loaded earlier in the session is enabled, not read from its file again."
  (let ((tuned-sk-themes '(alpha-theme beta-theme))
        (custom-enabled-themes '(alpha-theme))
        (custom-known-themes '(alpha-theme beta-theme))
        (disabled nil) (enabled nil) (loaded nil))
    (cl-letf (((symbol-function 'disable-theme) (lambda (theme) (push theme disabled)))
              ((symbol-function 'enable-theme) (lambda (theme) (push theme enabled)))
              ((symbol-function 'load-theme) (lambda (theme &rest _) (push theme loaded)))
              ((symbol-function 'message) (lambda (&rest _) nil)))
      (tuned-sk-cycle-theme))
    (should (equal '(beta-theme) enabled))
    (should (equal '(alpha-theme) disabled))
    (should-not loaded)))

(ert-deftest tuned-sk-cycle-theme-loads-a-theme-not-loaded-yet ()
  "A theme this session has not loaded is loaded from its file."
  (let ((tuned-sk-themes '(alpha-theme beta-theme))
        (custom-enabled-themes '(alpha-theme))
        (custom-known-themes '(alpha-theme))
        (loaded nil) (enabled nil))
    (cl-letf (((symbol-function 'disable-theme) (lambda (_) nil))
              ((symbol-function 'enable-theme) (lambda (theme) (push theme enabled)))
              ((symbol-function 'load-theme) (lambda (theme &rest _) (push theme loaded)))
              ((symbol-function 'message) (lambda (&rest _) nil)))
      (tuned-sk-cycle-theme))
    (should (equal '(beta-theme) loaded))
    (should-not enabled)))

(ert-deftest tuned-sk-warm-themes-loads-only-the-unknown-ones-without-enabling ()
  "Idle warm-up registers each theme not yet known, with NO-ENABLE, and skips the rest."
  (let ((tuned-sk-themes '(alpha-theme beta-theme gamma-theme))
        (custom-known-themes '(alpha-theme))
        (calls nil))
    (cl-letf (((symbol-function 'load-theme)
               (lambda (theme &rest args) (push (cons theme args) calls))))
      (tuned-sk-warm-themes))
    (should (equal '((gamma-theme t t) (beta-theme t t)) calls))))

;; The idle rebuild reads documentation in slices.
(ert-deftest tuned-key-bindings-prebuild-slices-read-each-command-once ()
  "Slices of one command each end with the list a single build makes."
  (let ((commands '(forward-char backward-char next-line previous-line))
        (tuned-leader--doc-cache (make-hash-table :test 'eq))
        (tuned-key-bindings--candidates nil)
        (tuned-key-bindings--candidates-timer nil)
        (tuned-key-bindings--unread nil)
        (tuned-key-bindings-slice-seconds 0)
        (read nil)
        (ticks 0))
    (cl-letf (((symbol-function 'tuned-key-bindings--entries)
               (lambda (_)
                 (mapcar (lambda (command) (list "k" "" command)) commands)))
              ((symbol-function 'documentation)
               (lambda (command &rest _) (push command read) "Doc."))
              ((symbol-function 'run-with-idle-timer)
               (lambda (&rest _) (setq ticks (1+ ticks)) 'timer)))
      (dotimes (_ (length commands))
        (should-not tuned-key-bindings--candidates)
        (setq tuned-key-bindings--candidates-timer nil)
        (tuned-key-bindings--prebuild))
      (should (equal commands (reverse read)))
      (should (= (1- (length commands)) ticks))
      (let ((sliced tuned-key-bindings--candidates))
        (setq tuned-key-bindings--candidates nil)
        (should (equal sliced (tuned-key-bindings--candidate-alist)))))))

;; The change signs are reached from the leader.
(ert-deftest tuned-key-bindings-spc-g-h-is-the-next-change ()
  (should (eq (keymap-lookup tuned-leader-map "g h")
              #'tuned-git-gutter-next-hunk)))

;; The file diff is the status view's, not Magit's.
(ert-deftest tuned-key-bindings-spc-g-d-is-the-file-diff ()
  (should (eq (keymap-lookup tuned-leader-map "g d")
              #'tuned-git-status-file-diff)))

;; The file log is our own, not Magit's.
(ert-deftest tuned-key-bindings-spc-g-l-is-the-file-log ()
  (should (eq (keymap-lookup tuned-leader-map "g l") #'tuned-git-log-file)))

;; The log loads only on first use, and with Evil there: a key in its help
;; menu once took the `g' that `gr' begins with, and the load failed.
(ert-deftest tuned-key-bindings-git-log-loads-with-evil ()
  (skip-unless (require 'evil nil t))
  (require 'tuned-git-log)
  (with-temp-buffer
    (tuned-git-log-mode)
    (evil-normal-state)
    (should (eq (key-binding (kbd "g r")) #'tuned-git-log-refresh))
    (should (eq (key-binding (kbd "RET")) #'tuned-git-log-visit))))

(provide 'tuned-key-bindings-tests)
;;; tuned-key-bindings-tests.el ends here
