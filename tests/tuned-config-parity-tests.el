;;; tuned-config-parity-tests.el --- the window and terminal configs agree -*- lexical-binding: t; -*-

;; The last test loads configs/xueliang-config.el and
;; configs/xueliang-term-config.el in two child Emacs, writes down what each
;; does (tests/tuned-parity-kit.el) and fails on any difference that is not
;; listed below with its reason.  They are the author's configurations, so it
;; needs the author's packages and Crafted, and is skipped without them.

;;; Code:

(require 'ert)
(require 'cl-lib)
(require 'seq)
(require 'subr-x)
(require 'tuned-parity)

(defconst tuned-config-parity-test--root
  (file-name-as-directory
   (expand-file-name ".." (file-name-directory
                           (or load-file-name buffer-file-name))))
  "The tuned-emacs checkout, captured while this file is loaded.")

(defconst tuned-config-parity-test--allowed
  '(;; In a terminal, C-w and SPC w h j k l go on into the tmux panes.
    (("evil-window-left" . "tuned-tmux-left"))
    (("evil-window-right" . "tuned-tmux-right"))
    (("evil-window-up" . "tuned-tmux-up"))
    (("evil-window-down" . "tuned-tmux-down"))
    (("evil-window-next" . "tuned-tmux-next"))
    ;; A terminal does not send ESC by itself, so the terminal config makes
    ;; it leave the prompt, as Vim does.
    (("-" . "abort-recursive-edit"))
    ;; F2 turns on pyim, which is not loaded in a terminal: there the
    ;; system's own input method types Chinese.
    (("xueliang-toggle-chinese-input" . "xueliang-term-chinese-input")))
  "The differences that are meant, each as ((WINDOW . TERMINAL)).")

(defun tuned-config-parity-test--allowed-pairs ()
  "The pairs of `tuned-config-parity-test--allowed'."
  (mapcar #'car tuned-config-parity-test--allowed))

(ert-deftest tuned-config-parity-check-finds-unlisted-differences ()
  "Equal tables pass; a difference passes only with its pair allowed."
  (let ((a '((("n" . "x") . "kill") (("n" . "y") . "yank")))
        (b '((("n" . "x") . "kill") (("n" . "y") . "paste"))))
    (should (equal (tuned-parity-check a a nil) '(nil)))
    (should (equal (car (tuned-parity-check a b nil)) '(("n" . "y"))))
    (should (equal (tuned-parity-check a b '(("yank" . "paste"))) '(nil)))
    ;; The pair the other way round is another difference.
    (should (car (tuned-parity-check a b '(("paste" . "yank")))))))

(ert-deftest tuned-config-parity-check-counts-a-missing-key-as-unbound ()
  "A key one side does not list differs from a bound one, not from \"-\"."
  (should (equal (car (tuned-parity-check '((("n" . "x") . "kill")) nil nil))
                 '(("n" . "x"))))
  (should (equal (tuned-parity-check '((("n" . "x") . "-")) nil nil) '(nil))))

(ert-deftest tuned-config-parity-check-reports-excuses-nothing-needs ()
  "An allowed pair that no key uses is reported."
  (should (equal (tuned-parity-check nil nil '(("a" . "b")))
                 '(nil ("a" . "b")))))

;;; The two real configurations

(defun tuned-config-parity-test--directory (&rest candidates)
  "The first of CANDIDATES that is a directory, or nil."
  (seq-find #'file-directory-p (mapcar #'expand-file-name candidates)))

(defun tuned-config-parity-test--packages ()
  "The package directory the two configurations can load from, or nil.
They are the author's, so Evil is not enough: xueliang-config.el requires
`persistent-scratch' outright, which only an author's install has."
  (let ((name (format "elpa-%d.%d" emacs-major-version emacs-minor-version)))
    (seq-find
     (lambda (directory)
       (and (file-directory-p directory)
            (directory-files directory nil "\\`evil-[0-9]")
            (directory-files directory nil "\\`persistent-scratch-[0-9]")))
     (list (expand-file-name name user-emacs-directory)
           (expand-file-name
            (concat "~/.emacs-profiles/tuned-emacs/" name))))))

(defun tuned-config-parity-test--dump (which packages crafted out)
  "Write what the WHICH configuration does to OUT, with PACKAGES and CRAFTED."
  (let ((home (make-temp-file "tuned-parity-home-" t))
        (root tuned-config-parity-test--root)
        (process-environment (append '("TUNED_WORKER=1" "TUNED_AUTHOR_CONFIG=1")
                                     process-environment)))
    (unwind-protect
        (with-temp-buffer
          (let ((status
                 (call-process
                  (expand-file-name invocation-name invocation-directory)
                  nil t nil "-Q" "--batch"
                  "-l" (expand-file-name "tests/tuned-parity-kit.el" root)
                  "--eval" (prin1-to-string
                            `(tuned-parity-kit-run ,which ,root ,packages
                                                   ,crafted ,home ,out)))))
            (unless (eql status 0)
              (ert-fail (list which status
                              (buffer-substring
                               (max (point-min) (- (point-max) 2000))
                               (point-max)))))
            (goto-char (point-min))
            ;; A part that failed to load would compare as missing keys.
            (when (re-search-forward "^tuned-emacs: .* failed: .*$" nil t)
              (ert-fail (list which (match-string 0))))))
      (delete-directory home t))))

(defun tuned-config-parity-test--read (file)
  "The table written to FILE."
  (with-temp-buffer
    (let ((coding-system-for-read 'utf-8))
      (insert-file-contents file))
    (mapcar (lambda (line)
              (let ((fields (split-string line "\t")))
                (cons (cons (nth 0 fields) (nth 1 fields)) (nth 2 fields))))
            (split-string (buffer-string) "\n" t))))

(ert-deftest tuned-config-parity-window-and-terminal-agree ()
  "Every key, Ex command and setting is the same, or listed with its reason."
  (let ((packages (tuned-config-parity-test--packages))
        (crafted (tuned-config-parity-test--directory
                  "~/.emacs-profiles/src/crafted-emacs/")))
    (skip-unless (and packages crafted))
    (let ((full (make-temp-file "tuned-parity-full-"))
          (term (make-temp-file "tuned-parity-term-")))
      (unwind-protect
          (progn
            (tuned-config-parity-test--dump "full" packages crafted full)
            (tuned-config-parity-test--dump "term" packages crafted term)
            (let* ((a (tuned-config-parity-test--read full))
                   (b (tuned-config-parity-test--read term))
                   (result (tuned-parity-check
                            a b (tuned-config-parity-test--allowed-pairs)))
                   (show (lambda (place)
                           (list (car place) (cdr place)
                                 :window (or (cdr (assoc place a)) "-")
                                 :terminal (or (cdr (assoc place b)) "-")))))
              ;; A dump that stopped early must not pass for agreement.
              (should (> (length a) 8000))
              (should (> (length b) 8000))
              (should-not (mapcar show (seq-take (car result) 25)))
              (should-not (cdr result))))
        (delete-file full)
        (delete-file term)))))

(provide 'tuned-config-parity-tests)
;;; tuned-config-parity-tests.el ends here
