;;; tuned-input-method-tests.el --- pyim, Evil and the macOS source against the Lean model -*- lexical-binding: t; -*-

;; lean/Tuned/InputMethod.lean says when pyim reads a key.  Here random
;; sequences of Evil states, F2, `evil-local-mode' off and the idle preload
;; run on real Evil and pyim and in the model (`lake exe tuned-check input');
;; any difference fails.  The macOS side is tested with `macism' replaced.
;;
;; Needs Evil and pyim: from the load path, or installed in the directory
;; TUNED_TEST_ELPA names (the Lean CI job installs them there).  With
;; TUNED_REQUIRE_LEAN set, a missing one fails instead of skipping.

;;; Code:

(require 'ert)
(require 'cl-lib)
(require 'subr-x)
(require 'seq)
(require 'package)

(defconst tuned-input-test--root
  (file-name-as-directory
   (expand-file-name ".." (file-name-directory
                           (or load-file-name buffer-file-name))))
  "The tuned-emacs checkout, captured while this file is loaded.")

(setq native-comp-jit-compilation nil)  ; no stray .eln from a test Emacs
(when-let* ((dir (getenv "TUNED_TEST_ELPA")))
  (setq package-user-dir dir)
  (package-initialize))

(defvar pyim-dcache-directory)
(defvar xueliang-macism nil)
(load (expand-file-name "configs/xueliang-input" tuned-input-test--root) nil t)

(defun tuned-input-test--require-packages ()
  "Load Evil and pyim, or skip (fail with TUNED_REQUIRE_LEAN)."
  (unless (and (require 'evil nil t) (require 'pyim nil t))
    (if (getenv "TUNED_REQUIRE_LEAN")
        (ert-fail "evil and pyim are required (TUNED_REQUIRE_LEAN)")
      (ert-skip "evil or pyim is not installed")))
  (unless (bound-and-true-p evil-mode) (evil-mode 1))
  (setq default-input-method "pyim"
        pyim-dcache-directory (make-temp-file "tuned-pyim-dcache" t))
  (setq-default pyim-english-input-switch-functions '(xueliang-pyim-english-p)))

(defun tuned-input-test--require-lake ()
  (unless (executable-find "lake")
    (if (getenv "TUNED_REQUIRE_LEAN")
        (ert-fail "lake is required (TUNED_REQUIRE_LEAN) but is not on PATH")
      (ert-skip "lake is not on PATH; the Lean CI job runs this test"))))

(defconst tuned-input-test--states
  '("normal" "insert" "replace" "emacs" "visual" "motion" "operator"))

(defun tuned-input-test--bits ()
  "pyim on, pyim reads a pinyin letter, F2's message says Chinese."
  (let ((on (equal current-input-method "pyim")))
    (concat (if on "1" "0")
            (if (and on (not (xueliang-pyim-english-p))) "1" "0")
            (if (xueliang-chinese-input-p) "1" "0"))))

(defun tuned-input-test--apply (op)
  "Do OP, a word of the model's case line, in the current buffer."
  (pcase op
    ("f2" (let ((inhibit-message t)) (xueliang-toggle-chinese-input)))
    ("preload" (xueliang-pyim-preload))
    ("off" (when evil-local-mode (evil-local-mode -1)))
    (_ (evil-change-state (intern op)))))

(defun tuned-input-test--real (line)
  "Run LINE on a new buffer and return the bits after each op."
  (let ((words (split-string line " ")))
    (with-temp-buffer
      (if (equal (car words) "off")
          (evil-local-mode -1)
        (evil-local-mode 1)
        (evil-change-state (intern (car words))))
      (mapconcat (lambda (op)
                   (tuned-input-test--apply op)
                   (tuned-input-test--bits))
                 (cdr words) " "))))

(defun tuned-input-test--model (lines)
  "The model's output for LINES."
  (let ((file (make-temp-file "tuned-input-cases" nil ".txt")))
    (unwind-protect
        (progn
          (with-temp-file file (insert (string-join lines "\n") "\n"))
          (let ((default-directory (expand-file-name "lean/" tuned-input-test--root)))
            (with-temp-buffer
              (unless (eq 0 (call-process "lake" nil (list t nil) nil "exe" "tuned-check"
                                          "input" file))
                (ert-fail (buffer-string)))
              (split-string (buffer-string) "\n" t))))
      (delete-file file))))

(defun tuned-input-test--cases (n)
  "N random case lines; the same ones on every run."
  (let ((ops (append '("f2" "f2" "preload" "off") tuned-input-test--states))
        lines)
    (random "tuned-input")
    (dotimes (_ n)
      (push (string-join
             (cons (nth (random 8) (cons "off" tuned-input-test--states))
                   (cl-loop repeat (1+ (random 8))
                            collect (nth (random (length ops)) ops)))
             " ")
            lines))
    ;; The findings, by name.
    (append '("normal preload insert"     ; old: pyim on, never chosen
              "normal f2 insert"          ; old: F2 said "English"
              "insert f2 normal f2 insert"
              "off f2 normal insert off")
            (nreverse lines))))

(ert-deftest tuned-input-model-matches-evil-and-pyim ()
  "Real Evil and pyim do what lean/Tuned/InputMethod.lean says."
  (tuned-input-test--require-packages)
  (tuned-input-test--require-lake)
  (let* ((lines (tuned-input-test--cases 300))
         (model (tuned-input-test--model lines)))
    (should (= (length model) (length lines)))
    (cl-loop for line in lines
             for expected in model
             do (should (equal (list line (tuned-input-test--real line))
                               (list line expected))))))

(ert-deftest tuned-input-never-without-f2 ()
  "Without F2, pyim never reads a key, whatever else happens (no Lean needed)."
  (tuned-input-test--require-packages)
  (dolist (line (tuned-input-test--cases 300))
    (let ((line (string-join (delete "f2" (split-string line " ")) " ")))
      (when (string-match-p " " line)
        (dolist (bits (split-string (tuned-input-test--real line) " "))
          (should (equal (list line (aref bits 1)) (list line ?0))))))))

(ert-deftest tuned-input-old-preload-turned-pyim-on ()
  "The old preload, in the user's buffer, told Evil that pyim was chosen."
  (tuned-input-test--require-packages)
  (with-temp-buffer
    (evil-local-mode 1)
    (evil-normal-state)
    (unless current-input-method          ; the old timer's body
      (activate-input-method "pyim")
      (deactivate-input-method))
    (evil-insert-state)
    (should (equal current-input-method "pyim")))
  (with-temp-buffer
    (evil-local-mode 1)
    (evil-normal-state)
    (xueliang-pyim-preload)
    (evil-insert-state)
    (should-not current-input-method)))

(ert-deftest tuned-input-f2-in-normal-state-says-chinese ()
  "F2 in normal state chooses Chinese for the next `i', and says so."
  (tuned-input-test--require-packages)
  (with-temp-buffer
    (evil-local-mode 1)
    (evil-normal-state)
    (let (said)
      (cl-letf (((symbol-function 'message)
                 (lambda (fmt &rest args) (setq said (apply #'format fmt args)))))
        (xueliang-toggle-chinese-input))
      (should (string-prefix-p "中文" said))
      (should-not current-input-method)
      (evil-insert-state)
      (should (equal current-input-method "pyim")))))

(ert-deftest tuned-input-minibuffer-and-isearch-stay-english ()
  "pyim passes keys through in the minibuffer and in isearch."
  (tuned-input-test--require-packages)
  (with-temp-buffer
    (evil-local-mode 1)
    (evil-insert-state)
    (should-not (xueliang-pyim-english-p))
    (let ((isearch-mode t)) (should (xueliang-pyim-english-p))))
  (cl-letf (((symbol-function 'minibufferp) (lambda (&rest _) t)))
    (should (xueliang-pyim-english-p))))

;;; The macOS source

(defmacro tuned-input-test--counting (&rest body)
  "Run BODY with `xueliang-ime-english' counted; return the count."
  `(let ((calls 0))
     (cl-letf (((symbol-function 'xueliang-ime-english)
                (lambda () (cl-incf calls))))
       ,@body)
     calls))

(defun tuned-input-test--switch (from to)
  "Count British selections when the selected window goes from a buffer in
state FROM to one in state TO."
  (let ((a (generate-new-buffer "a")) (b (generate-new-buffer "b")))
    (unwind-protect
        (progn
          (with-current-buffer a (evil-local-mode 1) (evil-change-state from))
          (with-current-buffer b (evil-local-mode 1) (evil-change-state to))
          (let* ((wa (selected-window))
                 (wb (split-window wa)))
            (set-window-buffer wa a)
            (set-window-buffer wb b)
            (prog1
                (tuned-input-test--counting
                 (cl-letf (((symbol-function 'old-selected-window) (lambda () wa))
                           ((symbol-function 'selected-window) (lambda () wb)))
                   (xueliang-ime-english-on-window-change (selected-frame))))
              (delete-window wb))))
      (kill-buffer a)
      (kill-buffer b))))

(ert-deftest tuned-input-window-change-leaves-text-state ()
  "S2: selecting a window out of insert or replace state selects British."
  (tuned-input-test--require-packages)
  (should (= 1 (tuned-input-test--switch 'insert 'normal)))
  (should (= 1 (tuned-input-test--switch 'replace 'visual)))
  (should (= 1 (tuned-input-test--switch 'insert 'emacs)))
  ;; A source picked in normal state, or kept into another text state, stays.
  (should (= 0 (tuned-input-test--switch 'normal 'normal)))
  (should (= 0 (tuned-input-test--switch 'normal 'insert)))
  (should (= 0 (tuned-input-test--switch 'insert 'replace))))

(defun tuned-input-test--fake-macism (dir current)
  "A `macism' in DIR whose source is CURRENT; it logs each selection."
  (let ((script (expand-file-name "macism" dir)))
    (with-temp-file (expand-file-name "source" dir) (insert current "\n"))
    (with-temp-file script
      (insert "#!/bin/sh\n"
              "d=$(dirname \"$0\")\n"
              "if [ $# -eq 0 ]; then cat \"$d/source\"; exit 0; fi\n"
              "echo \"$1\" >> \"$d/selected\"\n"
              "echo \"$1\" > \"$d/source\"\n"))
    (set-file-modes script #o700)
    script))

(defun tuned-input-test--selections (current)
  "Run `xueliang-ime-english' with the source CURRENT; return the selections."
  (let* ((dir (make-temp-file "tuned-macism" t))
         (xueliang-macism (tuned-input-test--fake-macism dir current))
         (log (expand-file-name "selected" dir)))
    (unwind-protect
        (progn
          (xueliang-ime-english)
          ;; The query, then maybe the selection: both are asynchronous.
          (let ((deadline (+ (float-time) 5)))
            (while (and (< (float-time) deadline)
                        (seq-some (lambda (p) (equal (process-name p) "xueliang-macism"))
                                  (process-list)))
              (accept-process-output nil 0.05)))
          (when (file-exists-p log)
            (with-temp-buffer
              (insert-file-contents log)
              (split-string (buffer-string) "\n" t))))
      (delete-directory dir t))))

(ert-deftest tuned-input-macism-selects-only-to-change ()
  "S4: British is selected over Pinyin, and never over British (no bubble)."
  (skip-unless (file-executable-p "/bin/sh"))
  (should (equal (tuned-input-test--selections "com.apple.inputmethod.SCIM.ITABC")
                 '("com.apple.keylayout.British")))
  (should-not (tuned-input-test--selections "com.apple.keylayout.British"))
  ;; The decision itself, on what `macism' prints.
  (should-not (xueliang-ime-needs-switch-p "com.apple.keylayout.British\n"))
  (should (xueliang-ime-needs-switch-p "com.apple.inputmethod.SCIM.ITABC\n"))
  (should (xueliang-ime-needs-switch-p "")))

(ert-deftest tuned-input-emacs-selects-only-british ()
  "S1: the only source Emacs ever names is the British layout."
  (should (equal xueliang-ime-english-source "com.apple.keylayout.British"))
  (dolist (file (directory-files (expand-file-name "configs" tuned-input-test--root)
                                 t "\\.el\\'"))
    (with-temp-buffer
      (insert-file-contents file)
      (goto-char (point-min))
      (while (re-search-forward "com\\.apple\\.\\(keylayout\\|inputmethod\\)\\.[A-Za-z.]+" nil t)
        (should (equal (list file (match-string 0))
                       (list file "com.apple.keylayout.British")))))))

(provide 'tuned-input-method-tests)
;;; tuned-input-method-tests.el ends here
