;;; tuned-home-tests.el --- ERT tests for tuned-home.el -*- lexical-binding: t; -*-
;;
;; Run without the profile:
;;   emacs --batch -Q -L tuned-emacs/lisp -l tuned-emacs/tests/tuned-home-tests.el \
;;         -f ert-run-tests-batch-and-exit

(require 'ert)
;; tuned-home turns recentf on, which reads and, at exit, writes its save
;; file.  Point it at a temporary file so the tests never touch the real list.
(defvar recentf-save-file)
(let ((file (make-temp-file "tuned-home-recentf-" nil ".eld")))
  (setq recentf-save-file file)
  (add-hook 'kill-emacs-hook (lambda () (ignore-errors (delete-file file)))))
;; The lists below name files that do not exist, so leave the start-up
;; cleanup, and the skipping that stands in for it, to their own tests.
(defvar recentf-auto-cleanup)
(setq recentf-auto-cleanup 'never)
(require 'tuned-home)

(defvar tuned-root "/tmp/")

(defmacro tuned-home-test--with-recent (files &rest body)
  "Run BODY with `recentf-list' set to FILES and the home buffer killed after."
  (declare (indent 1))
  `(let ((recentf-list ,files))
     (unwind-protect (progn ,@body)
       (when (get-buffer tuned-home-buffer-name)
         (kill-buffer tuned-home-buffer-name)))))

(ert-deftest tuned-home-draws-the-tuned-brand ()
  "The screen greets with the distribution's name and never says Crafted."
  (tuned-home-test--with-recent '("/tmp/a.txt")
    (with-current-buffer (tuned-home)
      (should (derived-mode-p 'tuned-home-mode))
      (should (string-match-p "Welcome to Tuned Emacs" (buffer-string)))
      (should-not (string-match-p "Crafted" (buffer-string)))
      (should buffer-read-only))))

(ert-deftest tuned-home-starts-with-the-greeting ()
  "The screen opens with the greeting, without a logo above it."
  (tuned-home-test--with-recent nil
    (with-current-buffer (tuned-home)
      (goto-char (point-min))
      (should (looking-at-p "[ \t]*Welcome to Tuned Emacs")))))

(ert-deftest tuned-home-lists-recent-files-with-digit-keys ()
  "At most nine distinct files, numbered, and digit N opens the Nth."
  (let ((files (append (mapcar (lambda (i) (format "/tmp/tuned-home-%02d.txt" i))
                               (number-sequence 1 11))
                       '("/tmp/tuned-home-01.txt")))
        opened)
    (tuned-home-test--with-recent files
      (with-current-buffer (tuned-home)
        (should (= (length tuned-home--files) 9))
        (should (equal tuned-home--files (delete-dups (copy-sequence tuned-home--files))))
        (should (string-match-p "\\[9\\] /tmp/tuned-home-09.txt" (buffer-string)))
        (should-not (string-match-p "tuned-home-10.txt" (buffer-string)))
        (cl-letf (((symbol-function 'find-file) (lambda (f) (setq opened f))))
          (call-interactively (local-key-binding (kbd "3"))))
        (should (equal opened "/tmp/tuned-home-03.txt"))))))

(ert-deftest tuned-home-ends-with-the-startup-time ()
  "The last section says how long startup took."
  (tuned-home-test--with-recent nil
    (let ((after-init-time (time-add before-init-time 1.234)))
      (with-current-buffer (tuned-home)
        (should (string-match-p "Startup Time:\nEmacs started in 1\\.234 seconds[ \t\n]*\\'"
                                (buffer-string)))))))

(ert-deftest tuned-home-counts-the-start-until-the-keys-are-ready ()
  "A terminal loads its keys after the first screen: the time includes that."
  (tuned-home-test--with-recent nil
    (let ((after-init-time (time-add before-init-time 0.04))
          (tuned-ready-time (time-add before-init-time 0.25)))
      (with-current-buffer (tuned-home)
        (should (string-match-p "Emacs started in 0\\.250 seconds"
                                (buffer-string)))))))

(ert-deftest tuned-home-revert-redraws ()
  "`g' (revert) draws the screen again from the current recent files."
  (tuned-home-test--with-recent '("/tmp/first.txt")
    (with-current-buffer (tuned-home)
      (setq recentf-list '("/tmp/second.txt"))
      (revert-buffer)
      (should (string-match-p "second.txt" (buffer-string)))
      (should-not (string-match-p "first.txt" (buffer-string))))))

(ert-deftest tuned-home-shows-the-job-link-without-counts ()
  "The link is the name alone, so the screen never redraws for a task."
  (should (equal "Async Jobs Report" (tuned-home--jobs-label))))

(ert-deftest tuned-home-links-to-the-task-list ()
  "The home screen has an `Async Jobs' link that opens the list."
  (tuned-home-test--with-recent nil
    (with-current-buffer (tuned-home)
      (should (string-match-p
               (concat "To start:\n\\[O\\] Open a File\n\\[P\\] Personal Configs"
                       "\n\\[\\?\\] Universal Key Bindings Help\n")
               (buffer-string)))
      (should (string-match-p "Quick Links:\n\\[A\\] Async" (buffer-string)))
      (should (string-match-p "\\[A\\] Async Jobs Report$"
                              (buffer-string)))
      (goto-char (point-min))
      (search-forward "Async Jobs Report")
      (let ((button (button-at (match-beginning 0)))
            called)
        (should button)
        (cl-letf (((symbol-function 'tuned-jobs)
                   (lambda (&rest _) (setq called t))))
          (button-activate button))
        (should called)))))

(ert-deftest tuned-home-links-to-the-perf-trace-folder ()
  "The `Perf Trace Folder' link opens the trace folder."
  (tuned-home-test--with-recent nil
    (with-current-buffer (tuned-home)
      (should (string-match-p "\\[T\\] Perf Trace Folder$"
                              (buffer-string)))
      (goto-char (point-min))
      (search-forward "Perf Trace Folder")
      (let ((button (button-at (match-beginning 0)))
            called)
        (should button)
        (cl-letf (((symbol-function 'tuned-perf-trace-show-folder)
                   (lambda () (setq called t))))
          (button-activate button))
        (should called)))))

(ert-deftest tuned-home-links-to-the-personal-config ()
  "The `Personal Configs' link opens the configs/ folder in Dired."
  (tuned-home-test--with-recent nil
    (with-current-buffer (tuned-home)
      (should (string-match-p "\\[P\\] Personal Configs" (buffer-string)))
      (goto-char (point-min))
      (search-forward "Personal Configs")
      (let ((button (button-at (match-beginning 0)))
            opened)
        (should button)
        (cl-letf (((symbol-function 'dired)
                   (lambda (directory &rest _) (setq opened directory))))
          (button-activate button))
        (should (equal opened (expand-file-name "configs/" tuned-root)))))))

(ert-deftest tuned-home-links-to-the-doctor ()
  "The `Tuned Doctor Report' link runs the health checks."
  (tuned-home-test--with-recent nil
    (with-current-buffer (tuned-home)
      (should (string-match-p "\\[D\\] Tuned Doctor Report$"
                              (buffer-string)))
      (goto-char (point-min))
      (search-forward "Tuned Doctor Report")
      (let ((button (button-at (match-beginning 0)))
            called)
        (should button)
        (cl-letf (((symbol-function 'tuned-doctor)
                   (lambda (&rest _) (interactive) (setq called t))))
          (button-activate button))
        (should called)))))

(ert-deftest tuned-home-quick-links-are-the-tools-then-byte-compile ()
  "The quick links are the tools, then the byte compile link; no native link."
  (should (equal (mapcar #'car (tuned-home--quick-actions)) '("A" "D" "T" "B"))))

(ert-deftest tuned-home-shows-no-native-compile-key ()
  "The home screen does not show a native compilation key."
  (tuned-home-test--with-recent nil
    (with-current-buffer (tuned-home)
      (should-not (string-match-p "\\[N\\]" (buffer-string))))))

(ert-deftest tuned-home-b-opens-byte-selection ()
  "[B] is always the byte compile selection."
  (let ((action (nth 3 (tuned-home--quick-actions))))
    (should (equal "B" (nth 0 action)))
    (should (eq 'tuned-byte-compile-selection (nth 2 action)))))

(ert-deftest tuned-home-byte-text-uses-the-async-byte-compile-line ()
  "The byte selection offers lines for the async byte compile, native or not."
  (cl-letf (((symbol-function 'native-comp-available-p) (lambda () nil))
            ((symbol-function 'tuned-home--byte-compilable-p) (lambda (_) t))
            ((symbol-function 'tuned-home--byte-compiled-p) (lambda (_) nil)))
    (let ((text (tuned-home--compile-text 'byte)))
      (should (string-match-p
               "^(tuned-async-byte-compile (locate-library \"org.el\") nil :profile " text))
      (should-not (string-match-p "tuned-async-native-compile" text))
      (should-not (string-match-p "doesn't have native-compile" text)))))

(ert-deftest tuned-home-byte-text-comments-already-compiled-packages ()
  "A package with a current .elc is a comment saying there is nothing to do."
  (cl-letf (((symbol-function 'native-comp-available-p) (lambda () nil))
            ((symbol-function 'tuned-home--byte-compilable-p) (lambda (_) t))
            ((symbol-function 'tuned-home--byte-compiled-p) (lambda (_) t)))
    (let ((text (tuned-home--compile-text 'byte)))
      (should-not (string-match-p "^(tuned-async-byte-compile" text))
      (should (string-match-p "already byte-compiled, nothing to do" text)))))

(ert-deftest tuned-home-byte-text-hides-read-only ()
  "A read-only source is a comment, not a line."
  (cl-letf (((symbol-function 'native-comp-available-p) (lambda () nil))
            ((symbol-function 'tuned-home--byte-compilable-p) (lambda (_) nil))
            ((symbol-function 'tuned-home--byte-compiled-p) (lambda (_) nil)))
    (let ((text (tuned-home--compile-text 'byte)))
      (should (string-match-p "read-only, nothing to do" text))
      (should-not (string-match-p "^(tuned-async-byte-compile" text)))))

(ert-deftest tuned-home-native-compile-hides-compiled-packages ()
  "A package that already has a current .eln is not offered again."
  (cl-letf (((symbol-function 'native-comp-available-p) (lambda () t))
            ((symbol-function 'locate-library)
             (lambda (library &rest _)
               (when (equal library "org.el") "/fake/org.el")))
            ((symbol-function 'tuned-home--native-compiled-p) (lambda (_) t)))
    (let ((text (tuned-home--native-compile-text)))
      (should-not (string-match-p "tuned-async-native-compile (locate-library \"org.el\")" text)))))

(ert-deftest tuned-home-native-compile-says-when-unsupported ()
  "Without native compilation the selection says so and offers no lines."
  (cl-letf (((symbol-function 'native-comp-available-p) (lambda () nil)))
    (let ((text (tuned-home--native-compile-text)))
      (should (string-match-p "doesn't have native-compile support" text))
      (should-not (string-match-p "tuned-async-native-compile" text)))))

(ert-deftest tuned-home-native-compile-text-has-a-live-line-per-package ()
  "An installed package gets one evaluable line; a missing one is a comment."
  (cl-letf (((symbol-function 'native-comp-available-p) (lambda () t))
            ((symbol-function 'locate-library)
             (lambda (library &rest _)
               (when (equal library "org.el") "/fake/org.el")))
            ((symbol-function 'tuned-home--native-compiled-p) (lambda (_) nil)))
    (let ((text (tuned-home--native-compile-text)))
      (should (string-match-p
               "^(tuned-async-native-compile (locate-library \"org.el\") nil :profile "
               text))
      (should (string-match-p "^;; Evil: not installed (evil.el)$" text)))))

(ert-deftest tuned-home-native-compile-lists-tuned-emacs-modules ()
  "The selection has a section with tuned-emacs's own lisp/ modules."
  (cl-letf (((symbol-function 'native-comp-available-p) (lambda () t))
            ((symbol-function 'tuned-home--native-compiled-p) (lambda (_) nil)))
    (let ((text (tuned-home--native-compile-text)))
      (should (string-match-p "^;; == tuned-emacs modules ==$" text))
      (should (string-match-p
               "^(tuned-async-native-compile (locate-library \"tuned-home.el\") nil :profile "
               text))
      (should-not (string-match-p "tuned-autoloads.el" text)))))

(ert-deftest tuned-home-shows-each-quick-link-with-its-key ()
  "Every quick link is listed with its bracketed key and its name."
  (tuned-home-test--with-recent nil
    (with-current-buffer (tuned-home)
      (dolist (action tuned-home--actions)
        (should (string-match-p
                 (format "\\[%s\\] %s" (car action) (regexp-quote (nth 1 action)))
                 (buffer-string)))))))

(ert-deftest tuned-home-binds-letter-keys-to-the-links ()
  "The bracketed letters run the links, as the digits open recent files."
  (tuned-home-test--with-recent nil
    (with-current-buffer (tuned-home)
      (let (calls)
        (cl-letf (((symbol-function 'tuned-jobs)
                   (lambda (&rest _) (interactive) (push 'jobs calls)))
                  ((symbol-function 'tuned-perf-trace-show-folder)
                   (lambda (&rest _) (interactive) (push 'traces calls)))
                  ((symbol-function 'tuned-doctor)
                   (lambda (&rest _) (interactive) (push 'doctor calls))))
          (dolist (key '("A" "D" "T"))
            (call-interactively (local-key-binding (kbd key)))))
        (should (equal (nreverse calls) '(jobs doctor traces)))))))

(ert-deftest tuned-home-digit-keys-run-named-commands ()
  "Each digit opens a named command, so a trace shows which recent file."
  (dotimes (n 9)
    (let ((command (intern (format "tuned-home-open-recent-%d" (1+ n)))))
      (should (commandp command))
      (should (equal (symbol-name command)
                     (format "tuned-home-open-recent-%d" (1+ n)))))))

(ert-deftest tuned-home-compiled-checks-are-real-functions ()
  "The compile selection calls its checks unstubbed: they must be defined and answer."
  (should (fboundp 'tuned-home--native-compiled-p))
  (should (fboundp 'tuned-home--byte-compiled-p))
  (should (fboundp 'tuned-home--byte-compilable-p))
  (should-not (tuned-home--native-compiled-p "/no/such/source.el"))
  (should-not (tuned-home--byte-compiled-p "/no/such/source.el")))

;;; The side-panel link

(defvar tuned-panel-mode)

(ert-deftest tuned-home-lists-the-side-panel-keys-while-it-is-on ()
  "With the panel on, the panel keys are listed under \"Side Panels:\", each
as [KEY] and what it does, and nothing is bound for them here; with the panel off, none
of it shows."
  (tuned-home-test--with-recent nil
    (let ((tuned-panel-mode nil))
      (with-current-buffer (tuned-home)
        (should-not (string-match-p "Side Panels" (buffer-string)))))
    (kill-buffer tuned-home-buffer-name)
    (let ((tuned-panel-mode t))
      (with-current-buffer (tuned-home)
        (should (string-match-p
                 (concat "To start:\n\\[O\\] Open a File\n\\[P\\] Personal Configs"
                         "\n\\[\\?\\] Universal Key Bindings Help\n\n"
                         "Side Panels:\n\\[SPC o h\\] show or hide the left panel\n"
                         "\\[SPC o j\\] show or hide the bottom panel\n"
                         "\\[SPC o l\\] show or hide the right panel\n"
                         "\\[SPC o o\\] go to the source window\n\nQuick Links:")
                 (buffer-string)))
        (should-not (string-match-p "SPC \\." (buffer-string)))
        (should-not (keymap-lookup (current-local-map) "S"))))))

;;; The compile selections in the side panel

(ert-deftest tuned-home-compile-selections-are-panel-tabs ()
  "With the panel on, each compile selection is a tab of the panel, shown there."
  (require 'tuned-panel)
  (let ((tuned-panel--pins nil)
        (tuned-panel--last nil))
    (save-window-excursion
      (delete-other-windows)
      (let ((tuned-panel-mode t))
        (unwind-protect
            (progn
              (tuned-byte-compile-selection)
              (let ((buffer (get-buffer "*Byte Compile Selection*")))
                (should (eq buffer (window-buffer (tuned-panel-window))))
                (should (memq buffer (tuned-panel--buffers)))
                (should (equal " Byte Compile " (tuned-panel--tab-name buffer))))
              (tuned-native-compile-selection)
              (let ((buffer (get-buffer "*Native Compile Selection*")))
                (should (eq buffer (window-buffer (tuned-panel-window))))
                (should (equal " Native Compile " (tuned-panel--tab-name buffer)))))
          (when-let* ((window (tuned-panel-window)))
            (delete-window window))
          (mapc (lambda (name) (when-let* ((b (get-buffer name))) (kill-buffer b)))
                '("*Byte Compile Selection*" "*Native Compile Selection*")))))))

(ert-deftest tuned-home-skips-no-byte-compile-files ()
  "A file that says no-byte-compile is listed as nothing to do, not compiled."
  (let ((marked (make-temp-file "tuned-home-marked" nil ".el"))
        (plain (make-temp-file "tuned-home-plain" nil ".el"))
        (cookie (make-temp-file "tuned-home-cookie" nil ".el")))
    (unwind-protect
        (progn
          (with-temp-file marked
            (insert "(provide 'marked)\n\n;; Local Variables:\n;; no-byte-compile: t\n;; End:\n"))
          (with-temp-file plain (insert "(provide 'plain)\n"))
          (with-temp-file cookie
            (insert ";;; cookie.el --- x -*- lexical-binding: t; no-byte-compile: t; -*-\n"))
          (should (tuned-home--no-byte-compile-p marked))
          (should (tuned-home--no-byte-compile-p cookie))
          (should-not (tuned-home--no-byte-compile-p plain)))
      (mapc #'delete-file (list marked plain cookie)))))

(ert-deftest tuned-home-scan-result-is-the-text-between-the-markers ()
  "The selection text is what the child prints between its two markers, so a
message printed around it does not end up in the buffer."
  (should (equal "\n;; line\n"
                 (tuned-home--scan-result
                  (concat "Loading something...\n" tuned-home--text-begin
                          "\n;; line\n" tuned-home--text-end "done\n"))))
  (should-not (tuned-home--scan-result "no markers here\n")))

(ert-deftest tuned-home-scan-command-uses-this-emacs-load-path ()
  "The child that scans for a selection gets this Emacs's load path and kind."
  (let* ((command (tuned-home--scan-command 'byte))
         (form (car (last command))))
    (should (equal (expand-file-name invocation-name invocation-directory)
                   (car command)))
    (should (member "-L" command))
    (should (string-match-p "'byte" form))
    (should (string-match-p "tuned-home--compile-text" form))))

(ert-deftest tuned-home-scan-loader-is-drawn-in-the-blank-body ()
  "While the scan runs, its frame is drawn in the middle of the blank body, as
the GBlame loader is; the frame goes when the scan ends."
  (let ((buffer (get-buffer-create "*tuned-home-scan-test*")))
    (unwind-protect
        (save-window-excursion
          (switch-to-buffer buffer)
          (with-current-buffer buffer
            (emacs-lisp-mode)
            (let ((inhibit-read-only t)) (erase-buffer) (insert "\n"))
            (setq tuned-home--scanning t)
            (tuned-home--draw-scan-center "⠋")
            (should (overlayp tuned-home--scan-center))
            (should (string-match-p "⠋  scanning packages"
                                    (overlay-get tuned-home--scan-center 'before-string)))
            (setq tuned-home--scanning nil)
            (tuned-home--draw-scan-center nil)
            (should-not tuned-home--scan-center)))
      (kill-buffer buffer))))

;;; The cleanup put off at start-up

(ert-deftest tuned-home-skips-dead-files-while-the-cleanup-waits ()
  "Until the cleanup runs, the screen lists what it would leave."
  (let ((one (make-temp-file "tuned-home-one-"))
        (two (make-temp-file "tuned-home-two-")))
    (unwind-protect
        (let ((recentf-list (list one (concat one "-gone") two))
              (recentf-exclude nil)
              (tuned-home-recent-count 9)
              (tuned-home--recentf-unclean t))
          (should (equal (tuned-home--recent-files) (list one two)))
          (let ((tuned-home-recent-count 1))
            (should (equal (tuned-home--recent-files) (list one))))
          (tuned-home--recentf-cleanup)
          (should-not tuned-home--recentf-unclean)
          (should (= 2 (length recentf-list))))
      (delete-file one)
      (delete-file two))))

(ert-deftest tuned-home-puts-off-the-recentf-cleanup ()
  "Enabling recentf only reads the list; the cleanup is left to an idle timer."
  (let ((recentf-mode nil)
        (recentf-auto-cleanup 'mode)
        (tuned-home--recentf-unclean nil)
        seen timer)
    (cl-letf (((symbol-function 'recentf-mode)
               (lambda (&rest _) (setq seen recentf-auto-cleanup)))
              ((symbol-function 'run-with-idle-timer)
               (lambda (_secs _repeat function &rest _) (setq timer function))))
      (tuned-home--enable-recentf))
    (should (eq seen 'never))
    (should (eq recentf-auto-cleanup 'mode))
    (should tuned-home--recentf-unclean)
    (should (eq timer 'tuned-home--recentf-cleanup))))

(ert-deftest tuned-home-keeps-a-chosen-recentf-cleanup-setting ()
  "A setting other than the default is left to `recentf-mode'."
  (let ((recentf-mode nil)
        (recentf-auto-cleanup 'never)
        (tuned-home--recentf-unclean nil)
        seen)
    (cl-letf (((symbol-function 'recentf-mode)
               (lambda (&rest _) (setq seen recentf-auto-cleanup))))
      (tuned-home--enable-recentf))
    (should (eq seen 'never))
    (should-not tuned-home--recentf-unclean)))

;;; tuned-home-tests.el ends here
