;;; tuned-dired-tests.el --- Tests for tuned-dired -*- lexical-binding: t; -*-
;; Run: emacs --batch -Q -L tuned-emacs/lisp -l tuned-emacs/tests/tuned-dired-tests.el \
;;        -f ert-run-tests-batch-and-exit
;; Each test works in its own temporary folder.  The listings and previews
;; are real asynchronous processes, so the tests wait for them.

(require 'ert)
(require 'cl-lib)
(require 'tuned-dired)

(defun tuned-dired-test--wait (pred &optional seconds)
  "Run the event loop until PRED returns non-nil, or SECONDS pass."
  (let ((end (+ (float-time) (or seconds 10))))
    (while (and (not (funcall pred)) (< (float-time) end))
      (accept-process-output nil 0.05))
    (funcall pred)))

(defmacro tuned-dired-test--with-folder (var &rest body)
  "Bind VAR to a temporary folder holding a text file, a binary file and a subfolder.
The session is already warmed up, so small folders take the in-process path.
Bind `tuned-dired--warmed-up' to nil inside BODY to test the first listing."
  (declare (indent 1))
  `(let* ((,var (file-name-as-directory (make-temp-file "tuned-dired-test-" t)))
          (tuned-dired--warmed-up t))
     ;; Windows lists every folder asynchronously by design; these tests pin the
     ;; in-process path, so they run it as macOS and Linux do.  The test that
     ;; pins the Windows rule stubs the predicate itself.
     (cl-letf (((symbol-function 'tuned-async-windows-p) (lambda () nil)))
     (unwind-protect
         (progn
           (with-temp-file (expand-file-name "a.txt" ,var) (insert "hello\nworld\n"))
           (with-temp-file (expand-file-name "bin.dat" ,var)
             (set-buffer-multibyte nil)
             (insert (make-string 64 0)))
           (make-directory (expand-file-name "sub" ,var))
           (with-temp-file (expand-file-name "inner.txt" (expand-file-name "sub" ,var))
             (insert "x"))
           ,@body)
       (delete-directory ,var t)))))

(defun tuned-dired-test--preview-text ()
  (with-current-buffer tuned-dired-preview-buffer-name
    (buffer-substring-no-properties (point-min) (point-max))))

(defun tuned-dired-test--goto (name)
  (goto-char (point-min))
  (re-search-forward (concat " " (regexp-quote name) "$"))
  (beginning-of-line))

(ert-deftest tuned-dired-listing-is-asynchronous-and-shows-the-folder ()
  "The buffer is empty until `ls' answers, then shows the listing."
  (tuned-dired-test--with-folder dir
    (let ((tuned-dired-in-process-max-entries 0))
      (let ((buf (tuned-dired-noselect dir)))
        (unwind-protect
            (progn
              (should (with-current-buffer buf (zerop (buffer-size))))
              (should (tuned-dired-test--wait
                       (lambda () (with-current-buffer buf (> (buffer-size) 0)))))
              (with-current-buffer buf
                (should (string-match-p "a\\.txt" (buffer-string)))
                (should (string-match-p "sub" (buffer-string)))))
          (kill-buffer buf))))))

(ert-deftest tuned-dired-probe-counts-small-folders-and-refuses-big-ones ()
  "The probe reads a bounded number of names and decides the fast path."
  (tuned-dired-test--with-folder dir
    ;; a.txt, bin.dat and sub are three entries; `directory-files' also
    ;; sees "." and "..", so a folder of five names counts as three.
    (let ((tuned-dired-in-process-max-entries 2))
      (should-not (tuned-dired--probe dir)))
    (let ((tuned-dired-in-process-max-entries 3))
      (should (= 5 (tuned-dired--probe dir))))
    (let ((tuned-dired-in-process-max-entries nil))
      (should-not (tuned-dired--probe dir)))))

(ert-deftest tuned-dired-windows-always-uses-the-async-listing ()
  "On Windows the probe never takes the in-process path."
  (tuned-dired-test--with-folder dir
    (cl-letf (((symbol-function 'tuned-async-windows-p) (lambda () t)))
      (should-not (tuned-dired--probe dir)))))

(ert-deftest tuned-dired-first-listing-is-asynchronous-and-warms-the-next ()
  "The first listing of a session is async even for a tiny local folder.
Its answer warms Emacs, so the next small folder can be listed in process."
  (tuned-dired-test--with-folder dir
    (let ((tuned-dired--warmed-up nil)
          (tuned-dired-in-process-max-entries 200))
      (let ((buf (tuned-dired-noselect dir)))
        (unwind-protect
            (progn
              ;; The async listing has not answered: the window is still blank.
              (with-current-buffer buf
                (should (zerop (buffer-size)))
                (should (tuned-async-busy-p 'listing)))
              (should (tuned-dired-test--wait
                       (lambda () (with-current-buffer buf (> (buffer-size) 0)))))
              (should tuned-dired--warmed-up)
              (with-current-buffer buf
                (should (string-match-p "a\\.txt" (buffer-string)))))
          (kill-buffer buf))))))

(ert-deftest tuned-dired-warm-session-obeys-the-threshold ()
  "Once warm, a folder over the threshold still takes the async path."
  (tuned-dired-test--with-folder dir
    ;; a.txt, bin.dat and sub are three entries; a limit of two is too small.
    (let ((tuned-dired-in-process-max-entries 2)
          (called nil))
      (cl-letf (((symbol-function 'tuned-dired--load-async)
                 (lambda () (setq called t))))
        (let ((buf (tuned-dired-noselect dir)))
          (unwind-protect
              (should called)
            (kill-buffer buf)))))))

(ert-deftest tuned-dired-small-folder-lists-in-process-at-once ()
  "A small folder in a warm session is rendered before `noselect' returns."
  (tuned-dired-test--with-folder dir
    (let ((buf (tuned-dired-noselect dir)))
      (unwind-protect
          (with-current-buffer buf
            (should (> (buffer-size) 0))
            (should (string-match-p "a\\.txt" (buffer-string)))
            (should-not (tuned-spinner-mode-line-busy-p))
            (should-not (tuned-async-busy-p 'listing))
            (tuned-dired-test--goto "a.txt")
            (should (file-equal-p (dired-get-filename)
                                  (expand-file-name "a.txt" dir))))
        (kill-buffer buf)))))

(ert-deftest tuned-dired-small-folder-needs-no-ls ()
  "The in-process path uses Emacs's own listing, so `ls' is not needed."
  (tuned-dired-test--with-folder dir
    (let ((insert-directory-program "tuned-dired-no-such-ls"))
      (let ((buf (tuned-dired-noselect dir)))
        (unwind-protect
            (with-current-buffer buf
              (should (> (buffer-size) 0))
              (should (string-match-p "a\\.txt" (buffer-string))))
          (kill-buffer buf))))))

(ert-deftest tuned-dired-refresh-of-a-small-folder-stays-in-process ()
  "Refreshing a small folder starts no async job and no loader."
  (tuned-dired-test--with-folder dir
    (let ((buf (tuned-dired-noselect dir))
          (called nil))
      (unwind-protect
          (progn
            (cl-letf (((symbol-function 'tuned-dired--load-async)
                       (lambda () (setq called t))))
              (with-current-buffer buf (revert-buffer)))
            (should-not called)
            (with-current-buffer buf
              (should (string-match-p "a\\.txt" (buffer-string)))
              (should-not (tuned-spinner-mode-line-busy-p))))
        (kill-buffer buf)))))

(ert-deftest tuned-dired-text-file-preview-shows-its-lines ()
  "A text file's preview is the file's first lines, from `head'."
  (tuned-dired-test--with-folder dir
    (let ((buf (tuned-dired-noselect dir)))
      (unwind-protect
          (progn
            (tuned-dired-test--wait (lambda () (with-current-buffer buf (> (buffer-size) 0))))
            (with-current-buffer buf
              (switch-to-buffer buf)
              (tuned-dired-test--goto "a.txt")
              (tuned-dired-preview))
            (should (tuned-dired-test--wait
                     (lambda ()
                       (string-match-p "world" (tuned-dired-test--preview-text)))))
            (should (string-match-p "hello" (tuned-dired-test--preview-text))))
        (kill-buffer buf)
        (when (get-buffer tuned-dired-preview-buffer-name)
          (kill-buffer tuned-dired-preview-buffer-name))))))

(ert-deftest tuned-dired-elc-preview-shows-text-not-a-hex-dump ()
  "A byte-compiled file previews its comments and docstrings, not hex data."
  (tuned-dired-test--with-folder dir
    (let ((file (expand-file-name "sample.elc" dir)))
      (with-temp-file file
        (set-buffer-multibyte nil)
        (insert ";ELC\37\0\0\0\n;;; Compiled\n")
        (insert "#@12 A docstring.\37\n(defalias 'x \"\\301\")\n"))
      (unwind-protect
          (progn
            (tuned-dired-preview--load-file file)
            (should (tuned-dired-test--wait
                     (lambda ()
                       (string-match-p "A docstring"
                                       (tuned-dired-test--preview-text)))))
            (should (string-match-p ";;; Compiled"
                                    (tuned-dired-test--preview-text)))
            (should-not (string-match-p "Binary file"
                                        (tuned-dired-test--preview-text))))
        (when (get-buffer tuned-dired-preview-buffer-name)
          (kill-buffer tuned-dired-preview-buffer-name))))))

(ert-deftest tuned-dired-entering-the-preview-opens-the-real-file ()
  "Selecting the preview window shows the file itself, not the preview."
  (tuned-dired-test--with-folder dir
    (let* ((file (expand-file-name "a.txt" dir))
           (buf (tuned-dired-noselect dir)))
      (unwind-protect
          (progn
            (tuned-dired-test--wait (lambda () (with-current-buffer buf (> (buffer-size) 0))))
            (with-current-buffer buf
              (switch-to-buffer buf)
              (tuned-dired-test--goto "a.txt")
              (tuned-dired-preview))
            (should (tuned-dired-test--wait
                     (lambda ()
                       (string-match-p "hello" (tuned-dired-test--preview-text)))))
            (let ((preview-window (get-buffer-window tuned-dired-preview-buffer-name t)))
              (should (window-live-p preview-window))
              (select-window preview-window)
              (run-hooks 'post-command-hook)
              (should (eq (window-buffer preview-window)
                          (find-file-noselect file)))
              (should (file-equal-p (buffer-file-name (window-buffer preview-window)) file))
              (should (eq (current-buffer) (window-buffer preview-window)))
              (should (with-current-buffer tuned-dired-preview-buffer-name
                        (zerop (buffer-size))))))
        (kill-buffer buf)
        (when (get-buffer tuned-dired-preview-buffer-name)
          (kill-buffer tuned-dired-preview-buffer-name))
        (when-let* ((file-buffer (find-buffer-visiting file)))
          (kill-buffer file-buffer))))))

(ert-deftest tuned-dired-entering-a-deleted-preview-leaves-it-blank ()
  "A preview whose entry disappeared is emptied, not left looking like a file."
  (tuned-dired-test--with-folder dir
    (let* ((file (expand-file-name "a.txt" dir))
           (buf (tuned-dired-noselect dir)))
      (unwind-protect
          (progn
            (tuned-dired-test--wait (lambda () (with-current-buffer buf (> (buffer-size) 0))))
            (with-current-buffer buf
              (switch-to-buffer buf)
              (tuned-dired-test--goto "a.txt")
              (tuned-dired-preview))
            (should (tuned-dired-test--wait
                     (lambda ()
                       (string-match-p "hello" (tuned-dired-test--preview-text)))))
            (delete-file file)
            (let ((preview-window (get-buffer-window tuned-dired-preview-buffer-name t)))
              (should (window-live-p preview-window))
              (select-window preview-window)
              (tuned-dired-preview--enter preview-window)
              (should (eq (window-buffer preview-window)
                          (get-buffer tuned-dired-preview-buffer-name)))
              (should (with-current-buffer tuned-dired-preview-buffer-name
                        (zerop (buffer-size))))))
        (kill-buffer buf)
        (when (get-buffer tuned-dired-preview-buffer-name)
          (kill-buffer tuned-dired-preview-buffer-name))))))

(ert-deftest tuned-dired-idle-preview-does-not-replace-the-entered-file ()
  "Once a preview window holds the file, resting on that entry does not replace it."
  (tuned-dired-test--with-folder dir
    (let* ((file (expand-file-name "a.txt" dir))
           (buf (tuned-dired-noselect dir)))
      (unwind-protect
          (progn
            (tuned-dired-test--wait (lambda () (with-current-buffer buf (> (buffer-size) 0))))
            (with-current-buffer buf
              (switch-to-buffer buf)
              (tuned-dired-test--goto "a.txt")
              (tuned-dired-preview))
            (should (tuned-dired-test--wait
                     (lambda ()
                       (string-match-p "hello" (tuned-dired-test--preview-text)))))
            (let ((preview-window (get-buffer-window tuned-dired-preview-buffer-name t)))
              (select-window preview-window)
              (tuned-dired-preview--enter preview-window)
              (select-window (get-buffer-window buf t))
              (tuned-dired--idle-preview buf)
              (should-not (get-buffer-window tuned-dired-preview-buffer-name t))
              (should (eq (window-buffer preview-window)
                          (find-file-noselect file)))))
        (kill-buffer buf)
        (when (get-buffer tuned-dired-preview-buffer-name)
          (kill-buffer tuned-dired-preview-buffer-name))
        (when-let* ((file-buffer (find-buffer-visiting file)))
          (kill-buffer file-buffer))))))

(ert-deftest tuned-dired-preview-mode-watches-for-focus ()
  "The preview buffer reacts when its window is selected or changes buffer."
  (let ((buffer (tuned-dired-preview--buffer)))
    (unwind-protect
        (with-current-buffer buffer
          (should (memq #'tuned-dired-preview--enter post-command-hook))
          (should (memq #'tuned-dired-preview--enter
                        window-selection-change-functions))
          (should (memq #'tuned-dired-preview--enter
                        window-buffer-change-functions)))
      (kill-buffer buffer))))

(ert-deftest tuned-dired-binary-file-shows-a-hex-dump ()
  "A binary file shows a bounded hex dump with a note, not its raw bytes."
  (tuned-dired-test--with-folder dir
    (let ((buf (tuned-dired-noselect dir)))
      (unwind-protect
          (progn
            (tuned-dired-test--wait (lambda () (with-current-buffer buf (> (buffer-size) 0))))
            (with-current-buffer buf
              (switch-to-buffer buf)
              (tuned-dired-test--goto "bin.dat")
              (tuned-dired-preview))
            (should (tuned-dired-test--wait
                     (lambda ()
                       (string-match-p "Binary file" (tuned-dired-test--preview-text)))))
            (should (string-match-p "^0\\{6,8\\}[ \t]" (tuned-dired-test--preview-text)))
            (should-not (string-match-p "\0" (tuned-dired-test--preview-text))))
        (kill-buffer buf)
        (when (get-buffer tuned-dired-preview-buffer-name)
          (kill-buffer tuned-dired-preview-buffer-name))))))

(ert-deftest tuned-dired-open-folder-reuses-the-window ()
  "Entering a folder keeps the same buffer and window; only its folder changes."
  (tuned-dired-test--with-folder dir
    (let ((buf (tuned-dired-noselect dir)))
      (unwind-protect
          (progn
            (tuned-dired-test--wait (lambda () (with-current-buffer buf (> (buffer-size) 0))))
            (switch-to-buffer buf)
            (tuned-dired-test--goto "sub")
            (let ((windows (length (window-list))))
              (tuned-dired-open)
              (should (eq (current-buffer) buf))
              (should (= windows (length (window-list))))
              (should (equal (tuned-dired--directory)
                             (file-name-as-directory (expand-file-name "sub" dir))))))
        (kill-buffer buf)))))

(ert-deftest tuned-dired-tab-previews-and-the-idle-timer-is-scheduled ()
  "TAB is the preview command, and a rest of the cursor schedules one."
  (should (eq (keymap-lookup tuned-dired-mode-map "TAB") #'tuned-dired-preview))
  (with-temp-buffer
    (tuned-dired-mode)
    (tuned-dired--schedule-preview)
    (should (timerp tuned-dired--hover-timer))
    (cancel-timer tuned-dired--hover-timer)))

(ert-deftest tuned-dired-clip-keeps-the-first-lines-and-marks-a-cut ()
  "Clipping is bounded, marks a cut line, and a limit of zero keeps nothing."
  (let ((tuned-dired-preview-lines 2))
    (should (equal (tuned-dired-preview--clip "a\nb") "a\nb"))
    (should (equal (tuned-dired-preview--clip "a\nb\nc") "a\nb…")))
  (let ((tuned-dired-preview-lines 0))
    (should (equal (tuned-dired-preview--clip "a\nb") ""))))

;; Folders, `.' and `..' have no preview: TAB starts nothing and opens nothing.
(ert-deftest tuned-dired-folders-have-no-preview ()
  "A folder, `.' or `..' is never previewed; no preview process starts."
  (tuned-dired-test--with-folder dir
    (let ((buf (tuned-dired-noselect dir)))
      (unwind-protect
          (progn
            (tuned-dired-test--wait (lambda () (with-current-buffer buf (> (buffer-size) 0))))
            (when (get-buffer tuned-dired-preview-buffer-name)
              (kill-buffer tuned-dired-preview-buffer-name))
            (with-current-buffer buf
              (switch-to-buffer buf)
              (dolist (name '("sub" "." ".."))
                (tuned-dired-test--goto name)
                (tuned-dired-preview)
                (should-not (get-buffer tuned-dired-preview-buffer-name)))
              (should-not (tuned-dired-preview--maybe-load
                           (expand-file-name "sub" dir)))))
        (kill-buffer buf)
        (when (get-buffer tuned-dired-preview-buffer-name)
          (kill-buffer tuned-dired-preview-buffer-name))))))

;; A preview may only take over an editing window: Git status, eshell, the
;; tagbar and other special windows keep their buffers.
(ert-deftest tuned-dired-preview-uses-the-source-window ()
  "A preview goes to the editing window, never to a special one."
  (tuned-dired-test--with-folder dir
    (let ((buf (tuned-dired-noselect dir)))
      (unwind-protect
          (progn
            (tuned-dired-test--wait (lambda () (with-current-buffer buf (> (buffer-size) 0))))
            (save-window-excursion
              (delete-other-windows)
              (switch-to-buffer buf)
              (let* ((dired-window (selected-window))
                     (source (find-file-noselect (expand-file-name "a.txt" dir)))
                     (special (get-buffer-create "*tuned-dired-special*")))
                (unwind-protect
                    (progn
                      (with-current-buffer special (special-mode))
                      (let ((special-window (split-window dired-window nil 'right)))
                        (set-window-buffer special-window special)
                        (let ((source-window (split-window special-window nil 'right)))
                          (set-window-buffer source-window source)
                          (select-window dired-window)
                          (let ((count (length (window-list))))
                            (tuned-dired-test--goto "a.txt")
                            (tuned-dired-preview)
                            (should (eq (get-buffer-window
                                         tuned-dired-preview-buffer-name)
                                        source-window))
                            (should (eq (window-buffer special-window) special))
                            (should (= (length (window-list)) count))
                            (should (eq (selected-window) dired-window))))))
                  (kill-buffer source)
                  (kill-buffer special)
                  (when (get-buffer tuned-dired-preview-buffer-name)
                    (kill-buffer tuned-dired-preview-buffer-name))))))
        (kill-buffer buf)))))

(ert-deftest tuned-dired-preview-opens-a-window-when-none-qualifies ()
  "With no editing window, a preview opens one instead of taking a special one."
  (tuned-dired-test--with-folder dir
    (let ((buf (tuned-dired-noselect dir)))
      (unwind-protect
          (progn
            (tuned-dired-test--wait (lambda () (with-current-buffer buf (> (buffer-size) 0))))
            (save-window-excursion
              (delete-other-windows)
              (switch-to-buffer buf)
              (let ((dired-window (selected-window))
                    (special (get-buffer-create "*tuned-dired-special*")))
                (unwind-protect
                    (progn
                      (with-current-buffer special (special-mode))
                      (let ((special-window (split-window dired-window nil 'right)))
                        (set-window-buffer special-window special)
                        (select-window dired-window)
                        (let ((count (length (window-list))))
                          (tuned-dired-test--goto "a.txt")
                          (tuned-dired-preview)
                          (should (= (length (window-list)) (1+ count)))
                          (should (get-buffer-window
                                   tuned-dired-preview-buffer-name))
                          (should (eq (window-buffer special-window) special))
                          (should (eq (selected-window) dired-window)))))
                  (kill-buffer special)
                  (when (get-buffer tuned-dired-preview-buffer-name)
                    (kill-buffer tuned-dired-preview-buffer-name))))))
        (kill-buffer buf)))))

(ert-deftest tuned-dired-preview-skips-a-side-window ()
  "A file in a side window is not a preview target; a new window is made."
  (tuned-dired-test--with-folder dir
    (let ((buf (tuned-dired-noselect dir)))
      (unwind-protect
          (progn
            (tuned-dired-test--wait (lambda () (with-current-buffer buf (> (buffer-size) 0))))
            (save-window-excursion
              (delete-other-windows)
              (switch-to-buffer buf)
              (let* ((dired-window (selected-window))
                     (source (find-file-noselect (expand-file-name "a.txt" dir)))
                     (side (display-buffer-in-side-window
                            source '((side . right) (window-width . 20)))))
                (unwind-protect
                    (progn
                      (select-window dired-window)
                      (let ((count (length (window-list))))
                        (tuned-dired-test--goto "a.txt")
                        (tuned-dired-preview)
                        (should-not (eq (get-buffer-window
                                         tuned-dired-preview-buffer-name)
                                        side))
                        (should (= (length (window-list)) (1+ count)))
                        (should (eq (selected-window) dired-window))))
                  (when (window-live-p side) (delete-window side))
                  (kill-buffer source)
                  (when (get-buffer tuned-dired-preview-buffer-name)
                    (kill-buffer tuned-dired-preview-buffer-name))))))
        (kill-buffer buf)))))

(ert-deftest tuned-dired-preview-quit-closes-the-window-it-opened ()
  "`q' deletes a window that was made for the preview."
  (tuned-dired-test--with-folder dir
    (let ((buf (tuned-dired-noselect dir)))
      (unwind-protect
          (progn
            (tuned-dired-test--wait (lambda () (with-current-buffer buf (> (buffer-size) 0))))
            (save-window-excursion
              (delete-other-windows)
              (switch-to-buffer buf)
              (let ((dired-window (selected-window))
                    (special (get-buffer-create "*tuned-dired-special*")))
                (unwind-protect
                    (progn
                      (with-current-buffer special (special-mode))
                      (let ((special-window (split-window dired-window nil 'right)))
                        (set-window-buffer special-window special)
                        (select-window dired-window)
                        (let ((count (length (window-list))))
                          (tuned-dired-test--goto "a.txt")
                          (tuned-dired-preview)
                          (let ((preview (get-buffer tuned-dired-preview-buffer-name)))
                            (should (= (length (window-list)) (1+ count)))
                            (with-current-buffer preview
                              (tuned-dired-preview-quit))
                            (should (= (length (window-list)) count))
                            (should (eq (window-buffer special-window) special))))))
                  (kill-buffer special)
                  (when (get-buffer tuned-dired-preview-buffer-name)
                    (kill-buffer tuned-dired-preview-buffer-name))))))
        (kill-buffer buf)))))

(ert-deftest tuned-dired-preview-quit-restores-a-borrowed-window ()
  "`q' gives a source window back the buffer the preview borrowed it from."
  (tuned-dired-test--with-folder dir
    (let ((buf (tuned-dired-noselect dir)))
      (unwind-protect
          (progn
            (tuned-dired-test--wait (lambda () (with-current-buffer buf (> (buffer-size) 0))))
            (save-window-excursion
              (delete-other-windows)
              (switch-to-buffer buf)
              (let* ((dired-window (selected-window))
                     (source (find-file-noselect (expand-file-name "a.txt" dir)))
                     (source-window (split-window dired-window nil 'right)))
                (unwind-protect
                    (progn
                      (set-window-buffer source-window source)
                      (select-window dired-window)
                      (tuned-dired-test--goto "a.txt")
                      (tuned-dired-preview)
                      (let ((preview (get-buffer tuned-dired-preview-buffer-name)))
                        (should (eq (window-buffer source-window) preview))
                        (with-current-buffer preview
                          (tuned-dired-preview-quit))
                        (should (eq (window-buffer source-window) source))))
                  (kill-buffer source)
                  (when (get-buffer tuned-dired-preview-buffer-name)
                    (kill-buffer tuned-dired-preview-buffer-name))))))
        (kill-buffer buf)))))

;; `l' and RET open in an editing window, never in a special one.
(ert-deftest tuned-dired-open-uses-the-editing-window ()
  "Opening a file takes the editing window and leaves Git status alone."
  (tuned-dired-test--with-folder dir
    (let ((buf (tuned-dired-noselect dir)))
      (unwind-protect
          (progn
            (tuned-dired-test--wait (lambda () (with-current-buffer buf (> (buffer-size) 0))))
            (save-window-excursion
              (delete-other-windows)
              (switch-to-buffer buf)
              (let* ((dired-window (selected-window))
                     (file (expand-file-name "a.txt" dir))
                     (special (get-buffer-create "*tuned-dired-special*"))
                     (source (get-buffer-create "*tuned-dired-source*")))
                (unwind-protect
                    (progn
                      (with-current-buffer special (special-mode))
                      (with-current-buffer source (prog-mode))
                      (let ((special-window (split-window dired-window nil 'right)))
                        (set-window-buffer special-window special)
                        (let ((source-window (split-window special-window nil 'right)))
                          (set-window-buffer source-window source)
                          (select-window dired-window)
                          (let ((count (length (window-list))))
                            (tuned-dired-test--goto "a.txt")
                            (tuned-dired-find-file-other-window)
                            (should (eq (selected-window) source-window))
                            (should (file-equal-p (buffer-file-name) file))
                            (should (eq (window-buffer special-window) special))
                            (should (= (length (window-list)) count))))))
                  (kill-buffer special)
                  (kill-buffer source)
                  (when (get-file-buffer file) (kill-buffer (get-file-buffer file)))))))
        (kill-buffer buf)))))

(ert-deftest tuned-dired-open-opens-a-window-when-none-qualifies ()
  "With only a special window, opening a file adds a window instead."
  (tuned-dired-test--with-folder dir
    (let ((buf (tuned-dired-noselect dir)))
      (unwind-protect
          (progn
            (tuned-dired-test--wait (lambda () (with-current-buffer buf (> (buffer-size) 0))))
            (save-window-excursion
              (delete-other-windows)
              (switch-to-buffer buf)
              (let* ((dired-window (selected-window))
                     (file (expand-file-name "a.txt" dir))
                     (special (get-buffer-create "*tuned-dired-special*")))
                (unwind-protect
                    (progn
                      (with-current-buffer special (special-mode))
                      (let ((special-window (split-window dired-window nil 'right)))
                        (set-window-buffer special-window special)
                        (select-window dired-window)
                        (let ((count (length (window-list))))
                          (tuned-dired-test--goto "a.txt")
                          (tuned-dired-find-file-other-window)
                          (should (= (length (window-list)) (1+ count)))
                          (should (file-equal-p (buffer-file-name) file))
                          (should (eq (window-buffer special-window) special)))))
                  (kill-buffer special)
                  (when (get-file-buffer file) (kill-buffer (get-file-buffer file)))))))
        (kill-buffer buf)))))

(ert-deftest tuned-dired-open-reuses-the-preview-window ()
  "Opening a file can take the preview window, since it shows a view."
  (tuned-dired-test--with-folder dir
    (let ((buf (tuned-dired-noselect dir)))
      (unwind-protect
          (progn
            (tuned-dired-test--wait (lambda () (with-current-buffer buf (> (buffer-size) 0))))
            (save-window-excursion
              (delete-other-windows)
              (switch-to-buffer buf)
              (let* ((dired-window (selected-window))
                     (file (expand-file-name "a.txt" dir))
                     (preview (tuned-dired-preview--buffer))
                     (preview-window (split-window dired-window nil 'right)))
                (unwind-protect
                    (progn
                      (set-window-buffer preview-window preview)
                      (select-window dired-window)
                      (tuned-dired-test--goto "a.txt")
                      (tuned-dired-find-file-other-window)
                      (should (eq (selected-window) preview-window))
                      (should (file-equal-p (buffer-file-name) file)))
                  (when (get-file-buffer file) (kill-buffer (get-file-buffer file)))
                  (when (buffer-live-p preview) (kill-buffer preview))))))
        (kill-buffer buf)))))

;; Windows has none of head, hexdump, od or ls by default.  These tests
;; make `executable-find' miss those programs, as on such a machine.
(defmacro tuned-dired-test--without (programs &rest body)
  "Run BODY as if the PROGRAMS (a list of names) were not installed."
  (declare (indent 1))
  `(let ((real (symbol-function 'executable-find)))
     (cl-letf (((symbol-function 'executable-find)
                (lambda (name &rest args)
                  (unless (member name ',programs)
                    (apply real name args)))))
       ,@body)))

(ert-deftest tuned-dired-text-preview-works-without-head ()
  "Without `head' (Windows), Emacs reads the first bytes itself."
  (tuned-dired-test--with-folder dir
    (let ((buf (tuned-dired-noselect dir)))
      (unwind-protect
          (progn
            (tuned-dired-test--wait (lambda () (with-current-buffer buf (> (buffer-size) 0))))
            (let ((file (expand-file-name "a.txt" dir)))
              (tuned-dired-preview--prepare file)
              (tuned-dired-test--without ("head" "sed")
                (tuned-dired-preview--load-text file)))
            (should (string-match-p "hello" (tuned-dired-test--preview-text))))
        (kill-buffer buf)
        (when (get-buffer tuned-dired-preview-buffer-name)
          (kill-buffer tuned-dired-preview-buffer-name))))))

(ert-deftest tuned-dired-hex-dump-works-without-hexdump-or-od ()
  "Without `hexdump' or `od', Emacs makes the hex dump itself."
  (tuned-dired-test--with-folder dir
    (let ((file (expand-file-name "bin.dat" dir)))
      (tuned-dired-preview--prepare file)
      (tuned-dired-test--without ("hexdump" "od")
        (tuned-dired-preview--load-hex file)))
    (should (string-match-p "^00000000  " (tuned-dired-test--preview-text)))
    (should (string-match-p "Binary file" (tuned-dired-test--preview-text)))
    (when (get-buffer tuned-dired-preview-buffer-name)
      (kill-buffer tuned-dired-preview-buffer-name))))

(ert-deftest tuned-dired-hex-lines-show-hex-and-an-ascii-column ()
  "Each line: an offset, the bytes in hex, and the printable characters."
  (let ((text (tuned-dired-preview--hex-lines (unibyte-string ?A ?\0 ?B))))
    (should (string-match-p "^00000000  41 00 42 +|A.B|$" text))))

(ert-deftest tuned-dired-listing-says-when-ls-is-missing ()
  "Without the listing program the listing is refused with a message.
The program is `insert-directory-program', which is `gls' on some Macs."
  (tuned-dired-test--with-folder dir
    (let ((insert-directory-program "tuned-dired-no-such-ls")
          (tuned-dired-in-process-max-entries 0))
      (should-error (tuned-dired-noselect dir) :type 'user-error))
    (when-let* ((buf (get-buffer (tuned-dired--buffer-name dir))))
      (kill-buffer buf))))

;; Proved in lean/Tuned/DiredBinary.lean: binary means MORE than one control
;; character in twenty, exactly, whatever the length.
(ert-deftest tuned-dired-binary-check-boundary-is-exactly-five-percent ()
  (dolist (k '(1 2 3 10))
    (let ((text (concat (make-string k 1) (make-string (- (* 20 k) k) ?x))))
      ;; k control characters in 20k: exactly 5 %, still text.
      (should-not (tuned-dired-preview--binary-text-p text))
      ;; One more control character: binary.
      (should (tuned-dired-preview--binary-text-p
               (concat (make-string (1+ k) 1) (make-string (- (* 20 k) k 1) ?x))))))
  ;; Under twenty characters a single control character is already over.
  (should (tuned-dired-preview--binary-text-p "abcdef")))

;; The binary check is a regexp scan with an early exit; these pin its rules.
(ert-deftest tuned-dired-binary-check-follows-its-rules ()
  "NUL is binary; ordinary whitespace is not; many control characters are."
  (should-not (tuned-dired-preview--binary-text-p "a\tb\nc\rd\fe\bf\n"))
  (should (tuned-dired-preview--binary-text-p "ab\0cd"))
  (should (tuned-dired-preview--binary-text-p (make-string 200 1)))
  (should-not (tuned-dired-preview--binary-text-p
               (concat (make-string 39 ?x) "\1")))
  (should-not (tuned-dired-preview--binary-text-p (make-string 1000 ?a)))
  (should-not (tuned-dired-preview--binary-text-p "")))

(ert-deftest tuned-dired-read-bytes-never-reads-more-than-asked ()
  "The Emacs fallback reads exactly the bounded prefix, not the whole file."
  (let* ((dir (make-temp-file "tuned-dired-bytes-" t))
         (file (expand-file-name "big.bin" dir)))
    (unwind-protect
        (progn
          (with-temp-file file
            (set-buffer-multibyte nil)
            (insert (make-string 5000 ?x)))
          (let ((bytes (tuned-dired-preview--read-bytes file 16)))
            (should (= (length bytes) 16))
            (should (equal bytes (make-string 16 ?x)))))
      (delete-directory dir t))))

(ert-deftest tuned-dired-clip-obeys-the-line-limit ()
  "Zero keeps nothing; more lines than the limit ends with an ellipsis."
  (let ((tuned-dired-preview-lines 2))
    (let ((tuned-dired-preview-lines 0))
      (should (equal "" (tuned-dired-preview--clip "a\nb\nc\n"))))
    (let ((tuned-dired-preview-lines 2))
      (should (equal "a\nb…" (tuned-dired-preview--clip "a\nb\nc\n")))
      (should (equal "a\nb" (tuned-dired-preview--clip "a\nb")))
      (should (equal "single" (tuned-dired-preview--clip "single"))))))

(ert-deftest tuned-dired-ls-command-protects-a-leading-hyphen-directory ()
  "The directory comes after `--', even when its own name starts with a hyphen."
  (let* ((parent (make-temp-file "tuned-dired-ls-" t))
         (dir (expand-file-name "-rf/" parent))
         (default-directory dir)
         (insert-directory-program "/bin/ls")
         (dired-actual-switches "-alh -I \"*.tmp\""))
    (unwind-protect
        (progn
          (make-directory dir t)
          (let ((command (tuned-dired--ls-command)))
            (should (equal (car command) "/bin/ls"))
            (should (member "-I" command))
            (should (member "*.tmp" command))
            (should (equal (file-name-as-directory (expand-file-name dir))
                           (car (last command))))
            (should (equal "--" (nth (- (length command) 2) command)))))
      (delete-directory parent t))))

(ert-deftest tuned-dired-hex-lines-handle-empty-and-one-byte ()
  "An empty dump is empty; one byte makes one complete line."
  (should (equal "" (tuned-dired-preview--hex-lines "")))
  (let ((line (tuned-dired-preview--hex-lines "A")))
    (should (string-prefix-p "00000000  41" line))
    (should (string-suffix-p "|A|" line))))

(ert-deftest tuned-dired-text-result-classifies-the-answer ()
  "Empty, failed, binary and text answers take their separate paths."
  (let (shown hex no-preview)
    (cl-letf (((symbol-function 'tuned-dired-preview--show)
               (lambda (text &optional note) (setq shown (list text note))))
              ((symbol-function 'tuned-dired-preview--load-hex)
               (lambda (file) (setq hex file)))
              ((symbol-function 'tuned-dired-preview--no-preview)
               (lambda (reason) (setq no-preview reason))))
      (tuned-dired-preview--text-result "x" "" 0)
      (should (equal shown '("(empty file)" t)))
      (setq shown nil)
      (tuned-dired-preview--text-result "x" "a\0b" 0)
      (should (equal hex "x"))
      (setq no-preview nil)
      (tuned-dired-preview--text-result "x" "ignored" 1)
      (should (equal no-preview "could not read the file"))
      ;; A .elc file skips the binary test and is shown as text.
      (setq shown nil hex nil)
      (tuned-dired-preview--text-result "x.elc" "a\0b" 0)
      (should (equal hex nil))
      (should (equal (car shown) "a\0b")))))

(ert-deftest tuned-dired-fail-names-the-first-line-or-unknown ()
  "A failed listing reports the first useful line, never an empty message."
  (let (text)
    (cl-letf (((symbol-function 'tuned-spinner-mode-line-stop)
               (lambda (value &rest _) (setq text value))))
      (tuned-dired--fail "\n  ls: no such folder\nmore\n")
      (should (string-match-p "ls: no such folder" text))
      (tuned-dired--fail "")
      (should (string-match-p "unknown error" text)))))


(require 'tuned-conformance-kit)

(defvar tuned-dired-conformance--directory nil)

(tuned-conformance-define 'tuned-dired
  :start (lambda ()
           (setq tuned-dired-conformance--directory
                 (make-temp-file "tuned-dired-conformance-" t))
           (tuned-dired-noselect tuned-dired-conformance--directory))
  :cleanup (lambda ()
             (when (and tuned-dired-conformance--directory
                        (file-directory-p tuned-dired-conformance--directory))
               (delete-directory tuned-dired-conformance--directory t))
             (setq tuned-dired-conformance--directory nil)))

;;; h and l are the same wherever Dired is

(ert-deftest tuned-dired-h-goes-up-and-l-opens-everywhere ()
  "h goes up a folder and l opens, in a window or in the side panel alike."
  (should (eq #'tuned-dired-up-directory (keymap-lookup tuned-dired-mode-map "h")))
  (should (eq #'tuned-dired-open (keymap-lookup tuned-dired-mode-map "l"))))

;;; Icons

(ert-deftest tuned-dired-icon-for-picks-by-type-name-and-extension ()
  "Directories, links, whole names and extensions each get their own icon."
  (should (equal tuned-dired--icon-directory (tuned-dired--icon-for "lisp" ?d)))
  (should (equal tuned-dired--icon-link (tuned-dired--icon-for "x" ?l)))
  (should (equal "\xe632" (car (tuned-dired--icon-for "init.el" ?-))))
  (should (equal "\xe632" (car (tuned-dired--icon-for "INIT.EL" ?-))))
  (should (equal "\xe702" (car (tuned-dired--icon-for ".gitignore" ?-))))
  (should (equal tuned-dired--icon-file (tuned-dired--icon-for "README" ?-))))

(defun tuned-dired-tests--listing-with-icons (count)
  "Return a Dired listing of COUNT files and a folder, with icons drawn.
The listing is left in the current buffer."
  (let* ((dir (make-temp-file "tuned-dired-icons" t))
         (default-directory (file-name-as-directory dir)))
    (make-directory "folder")
    (dotimes (i count) (write-region "" nil (format "file%d.el" i)))
    (let ((output (with-temp-buffer
                    (call-process "ls" nil t nil "-alh" "--" default-directory)
                    (buffer-string))))
      (tuned-dired-mode)
      (setq default-directory (file-name-as-directory dir)
            dired-directory default-directory
            dired-actual-switches "-alh")
      (tuned-dired--insert-listing output)
      (tuned-dired--draw-icons)
      (delete-directory dir t))))

(ert-deftest tuned-dired-draws-an-icon-before-each-name ()
  "Each name gets an icon overlay before it; the text of the listing stays."
  (skip-unless (executable-find "ls"))
  (let ((tuned-dired-icons t))
    (with-temp-buffer
      (tuned-dired-tests--listing-with-icons 2)
      (let ((text (buffer-string)))
        ;; ., .., folder and two files.
        (should (= 5 (length tuned-dired--icon-overlays)))
        (should (equal text (buffer-string)))
        (goto-char (point-min))
        ;; The entry, not the header: macOS temp directories are under
        ;; /var/folders.
        (re-search-forward " \\(folder\\)$")
        (let ((icon (seq-find (lambda (o) (overlay-get o 'tuned-dired-icon))
                              ;; An icon is an empty overlay: `overlays-at'
                              ;; leaves those out.
                              (overlays-in (match-beginning 1) (match-beginning 1)))))
          (should icon)
          (should (string-prefix-p (car tuned-dired--icon-directory)
                                   (overlay-get icon 'before-string))))
        ;; Drawing again replaces the icons instead of adding more.
        (tuned-dired--draw-icons)
        (should (= 5 (length tuned-dired--icon-overlays)))))))

(ert-deftest tuned-dired-icons-off-or-over-the-limit-draw-nothing ()
  "No icons when they are off, or when the listing is longer than the limit."
  (skip-unless (executable-find "ls"))
  (with-temp-buffer
    (let ((tuned-dired-icons nil))
      (tuned-dired-tests--listing-with-icons 2)
      (should-not tuned-dired--icon-overlays)))
  (with-temp-buffer
    (let ((tuned-dired-icons t)
          (tuned-dired-icons-max-entries 3))
      (tuned-dired-tests--listing-with-icons 5)
      (should-not tuned-dired--icon-overlays))))

(ert-deftest tuned-dired-reveal-puts-point-on-the-file ()
  "Reveal finds an entry already listed, and starts a new listing on it."
  (tuned-dired-test--with-folder dir
    (let* ((file (expand-file-name "bin.dat" dir))
           (buffer (tuned-dired-noselect dir)))
      (unwind-protect
          (with-current-buffer buffer
            (should (tuned-dired-reveal file))
            (should (equal (dired-get-filename 'no-dir t) "bin.dat"))
            ;; On an empty buffer the next render starts on the file and
            ;; keeps the request to center its line.
            (let ((inhibit-read-only t))
              (erase-buffer))
            (should (tuned-dired-reveal file t))
            (should (equal tuned-dired--focus file))
            (should tuned-dired--focus-center)
            (tuned-dired--render-in-process)
            (should (equal (dired-get-filename 'no-dir t) "bin.dat"))
            (should-not tuned-dired--focus)
            (should-not tuned-dired--focus-center))
        (kill-buffer buffer)))))

(ert-deftest tuned-dired-new-listing-starts-on-an-entry ()
  "Point starts on a file, not the header, and going up lands on the folder."
  (let* ((root (file-name-as-directory (make-temp-file "tuned-dired-point-" t)))
         (child (expand-file-name "child" root))
         (buffer (generate-new-buffer "*tuned-dired-point*")))
    (unwind-protect
        (progn
          (make-directory child)
          (write-region "" nil (expand-file-name "a.txt" root) nil 'quiet)
          (write-region "" nil (expand-file-name "b.txt" child) nil 'quiet)
          (with-current-buffer buffer
            (setq default-directory root)
            (tuned-dired-mode)
            (tuned-dired--render-in-process)
            (should (equal (dired-get-filename 'no-dir t) "a.txt"))
            ;; A refresh keeps point where the user put it.
            (should (dired-goto-file child))
            (tuned-dired--render-in-process)
            (should (equal (dired-get-filename 'no-dir t) "child"))
            (let ((inhibit-read-only t))
              (erase-buffer))
            (setq tuned-dired--focus child)
            (tuned-dired--render-in-process)
            (should (equal (dired-get-filename 'no-dir t) "child"))
            (should-not tuned-dired--focus)))
      (kill-buffer buffer)
      (delete-directory root t))))

(provide 'tuned-dired-tests)
;;; tuned-dired-tests.el ends here
