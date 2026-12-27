;;; tuned-panel-tests.el --- tests for the side panel with tabs -*- lexical-binding: t; -*-

;; Run: emacs -Q --batch -L tuned-emacs/lisp -L tuned-emacs/tests \
;;        -l tuned-emacs/tests/tuned-panel-tests.el -f ert-run-tests-batch-and-exit

;; Tool buffers are made by name, as `tuned-windows-buffer-role' recognises
;; them (*git-status:..., *eshell..., *tuned-dired:...), so the tests need
;; none of those modules.  The fixes that run after redisplay are called
;; directly: a batch Emacs does not redisplay.

(require 'ert)
(require 'cl-lib)
(require 'tuned-panel)
(require 'dired)

(defvar tuned-quickfix--current) ; tuned-quickfix, loaded by its test

(defvar tuned-panel-tests--buffers nil
  "Buffers a test made, killed when it ends.")

(defun tuned-panel-tests--buffer (name &optional mode)
  "Return a new buffer NAME, in MODE when given, killed after the test."
  (let ((buffer (get-buffer-create name)))
    (when mode
      (with-current-buffer buffer (funcall mode)))
    (push buffer tuned-panel-tests--buffers)
    buffer))

(defun tuned-panel-tests--shell ()
  "Return the shell buffer, pinned as `tuned-eshell' pins it: a panel tab."
  (tuned-panel-pin (tuned-panel-tests--buffer "*eshell*") 'eshell "Shell"))

(defvar tuned-panel-tests--layout nil
  "The `tuned-panel-layout' of `tuned-panel-tests--with-panel'.
Nil, its default, puts every tool in the one panel on the right, as before
there were three; `tuned-panel-tests--with-panels' uses the standard layout.")

(defun tuned-panel-tests--delete-side-windows ()
  "Delete every side window of the frame."
  (dolist (window (window-list nil 'nomini))
    (when (and (window-live-p window) (window-parameter window 'window-side))
      (ignore-errors (delete-window window)))))

(defmacro tuned-panel-tests--with-panel (&rest body)
  "Run BODY with `tuned-panel-mode' on, in one source window.
The layout is `tuned-panel-tests--layout': one panel on the right."
  (declare (indent 0))
  `(let ((tuned-panel-tests--buffers nil)
         (tuned-panel-layout tuned-panel-tests--layout)
         (tuned-panel-default-side 'right)
         (tuned-panel--last nil)
         (tuned-panel--last-side nil)
         (tuned-panel--moved nil)
         (tuned-panel--hidden nil)
         (tuned-panel--reopen nil)
         (tuned-panel--pins nil))
     (save-window-excursion
       (delete-other-windows)
       (tuned-panel-tests--delete-side-windows)
       (set-window-buffer (selected-window)
                          (tuned-panel-tests--buffer "panel-source.el" #'emacs-lisp-mode))
       (tuned-panel-mode 1)
       (unwind-protect (progn ,@body)
         (tuned-panel-tests--delete-side-windows)
         (tuned-panel-mode -1)
         (when (timerp tuned-panel--fix-timer)
           (cancel-timer tuned-panel--fix-timer)
           (setq tuned-panel--fix-timer nil))
         (mapc (lambda (b) (when (buffer-live-p b) (kill-buffer b)))
               tuned-panel-tests--buffers)))))

(defmacro tuned-panel-tests--with-panels (&rest body)
  "Run BODY as `tuned-panel-tests--with-panel' does, in the standard layout:
Dired on the left, quickfix and the shell at the bottom, the rest, the
tagbar among them, on the right."
  (declare (indent 0))
  `(let ((tuned-panel-tests--layout
          (eval (car (get 'tuned-panel-layout 'standard-value)) t)))
     (tuned-panel-tests--with-panel ,@body)))

(ert-deftest tuned-panel-off-changes-nothing ()
  "With the mode off, a tool buffer is placed by the window policy alone."
  (let ((tuned-panel-tests--buffers nil))
    (save-window-excursion
      (delete-other-windows)
      (should-not tuned-windows-panel-function)
      (let ((window (tuned-windows-display-buffer
                     (tuned-panel-tests--buffer "*git-status: repo*"))))
        (should-not (window-parameter window 'tuned-panel))
        (should-not (window-parameter window 'window-side)))
      (mapc #'kill-buffer tuned-panel-tests--buffers))))

(ert-deftest tuned-panel-shows-tool-buffers-in-one-right-window ()
  "With one panel in the layout, tool buffers share one side window on the
right, with the tab line."
  (tuned-panel-tests--with-panel
    (let* ((git (tuned-panel-tests--buffer "*git-status: repo*"))
           (shell (tuned-panel-tests--shell))
           (first (tuned-windows-display-buffer git))
           (second (tuned-panel-show shell)))
      (should (eq first second))
      (should (eq 'right (window-parameter first 'window-side)))
      (should (eq 'right (window-parameter first 'tuned-panel)))
      (should (eq shell (window-buffer first)))
      (should (buffer-local-value 'tab-line-mode shell))
      (should (eq #'tuned-panel--tabs
                  (buffer-local-value 'tab-line-tabs-function shell))))))
(ert-deftest tuned-panel-opens-on-every-side ()
  "A panel opens on each side the layout names, sized by width or height."
  (dolist (side '(left right top bottom))
    (should (equal (if (memq side '(top bottom))
                       (cons 'window-height tuned-panel-height)
                     (cons 'window-width (tuned-panel--own-size side)))
                   (seq-find (lambda (entry) (memq (car-safe entry)
                                                   '(window-height window-width)))
                             (tuned-panel--display-alist side))))
    (let ((tuned-panel-tests--layout (list (list side 'eshell))))
      (tuned-panel-tests--with-panel
        (let ((window (tuned-panel-show (tuned-panel-tests--shell))))
          (should (eq side (window-parameter window 'window-side)))
          (should (eq window (tuned-panel-window side))))))))
(ert-deftest tuned-panel-focus-source-selects-the-source-window ()
  "SPC o o selects the editing window, not the panel it was in."
  (let ((tuned-panel-tests--layout (list (list 'right 'eshell))))
    (tuned-panel-tests--with-panel
      (let ((panel (tuned-panel-show (tuned-panel-tests--shell))))
        (select-window panel)
        (tuned-panel-focus-source)
        (should-not (window-parameter (selected-window) 'window-side))))))
(ert-deftest tuned-panel-focus-source-gives-the-frame-back-when-a-panel-fills-it ()
  "SPC o o with a panel filling the frame puts the side panels back and
selects the source window, showing its own buffer again."
  (let ((tuned-panel-tests--layout (list (list 'right 'eshell))))
    (tuned-panel-tests--with-panel
      (let ((source (selected-window)))
        (tuned-panel-show (tuned-panel-tests--shell))
        (select-window (tuned-panel-window 'right))
        (tuned-panel-maximize)
        (should (tuned-panel--maximized-p))
        (tuned-panel-focus-source)
        (should-not (tuned-panel--maximized-p))
        (should-not (window-parameter (selected-window) 'window-side))
        (should (window-live-p source))
        (should (tuned-panel-window 'right))))))
(ert-deftest tuned-panel-grows-a-small-panel-back ()
  "A panel below its minimum fraction of the frame is grown back, on both sides."
  (dolist (side '(left right))
    (let ((tuned-panel-tests--layout (list (list side 'eshell))))
      (tuned-panel-tests--with-panel
        (let ((window (tuned-panel-show (tuned-panel-tests--shell))))
          (window-resize window (- 10 (window-width window)) t)
          (tuned-panel--grow-small window)
          (should (>= (window-width window) (tuned-panel--min-size side))))))))
(ert-deftest tuned-panel-moves-to-another-side-keeping-its-tab ()
  "Moving a tab puts it in the panel on the new side, selected; the panel it
left closes when it has no other tab.  Evil's window moves are remapped to
it in a panel."
  (tuned-panel-tests--with-panels
    (let* ((shell (tuned-panel-tests--shell))
           (window (tuned-panel-show shell t)))
      (should (eq 'bottom (window-parameter window 'window-side)))
      (tuned-panel-move 'right)
      (let ((moved (tuned-panel-window 'right)))
        (should (eq 'right (window-parameter moved 'window-side)))
        (should (eq shell (window-buffer moved)))
        (should (eq moved (selected-window))))
      (should-not (tuned-panel-window 'bottom))
      (should (eq 'right (tuned-panel--side-of shell)))
      ;; Another shell follows it to the right.
      (let ((other (tuned-panel-pin (tuned-panel-tests--buffer "*eshell*<2>")
                                    'eshell nil)))
        (should (eq 'right (tuned-panel--side-of other))))))
  (dolist (binding '(("evil-window-move-far-left" . tuned-panel-move-left)
                     ("evil-window-move-far-right" . tuned-panel-move-right)
                     ("evil-window-move-very-top" . tuned-panel-move-top)
                     ("evil-window-move-very-bottom" . tuned-panel-move-bottom)))
    (should (eq (cdr binding)
                (keymap-lookup tuned-panel-buffer-mode-map
                               (format "<remap> <%s>" (car binding)))))))
(ert-deftest tuned-panel-survives-side-windows-being-rebuilt ()
  "Hiding and restoring the side windows, as Evil's C-w H/J/K/L in a source
window does, keeps the panel the panel."
  (tuned-panel-tests--with-panel
    (let ((shell (tuned-panel-tests--shell)))
      (tuned-panel-show shell)
      (should (member '(tuned-panel . writable) window-persistent-parameters))
      (window-toggle-side-windows)
      (window-toggle-side-windows)
      (let ((panel (tuned-panel-window)))
        (should panel)
        (should (eq shell (window-buffer panel)))
        (should (window-parameter panel 'tuned-panel))))))

(ert-deftest tuned-panel-finds-a-panel-that-lost-its-mark ()
  "A side window showing a panel buffer without the mark is found and marked."
  (tuned-panel-tests--with-panel
    (let* ((shell (tuned-panel-tests--shell))
           (window (tuned-panel-show shell)))
      (set-window-parameter window 'tuned-panel nil)
      (should (eq window (tuned-panel-window)))
      (should (window-parameter window 'tuned-panel)))))

(ert-deftest tuned-panel-lets-golden-ratio-resize-it ()
  "While golden-ratio runs the panel's size is free; afterwards it is
preserved again, at the size golden-ratio left."
  (tuned-panel-tests--with-panels
    (let ((panel (tuned-panel-show (tuned-panel-tests--buffer "*git-status: repo*")))
          (bottom (tuned-panel-show (tuned-panel-tests--shell)))
          during)
      (should (window-preserved-size panel t))
      (should (window-preserved-size bottom nil))
      (tuned-panel--golden-ratio
       (lambda () (setq during (list (window-preserved-size panel t)
                                     (window-preserved-size bottom nil)))))
      (should (equal '(nil nil) during))
      (should (window-preserved-size panel t))
      (should (window-preserved-size bottom nil)))))

(ert-deftest tuned-panel-tabs-follow-the-role-order ()
  "Tabs are in the order of `tuned-panel-layout': panel by panel, and in a
panel, role by role."
  (tuned-panel-tests--with-panels
    (let* ((shell (tuned-panel-tests--shell))
           (git (tuned-panel-tests--buffer "*git-status: repo*"))
           (scratch (tuned-panel-pin (tuned-panel-tests--buffer "*panel-scratch*")
                                     'scratch "Scratch"))
           (tags (tuned-panel-tests--buffer "*Tagbar*"))
           (dired (tuned-panel-tests--buffer "*tuned-dired: lisp*"))
           (mine (list dired shell git tags scratch)))
      (should (equal mine (seq-filter (lambda (b) (memq b mine))
                                      (tuned-panel--buffers))))
      (should (equal (list dired)
                     (seq-filter (lambda (b) (memq b mine))
                                 (tuned-panel--buffers 'left))))
      (should (equal (list git tags scratch)
                     (seq-filter (lambda (b) (memq b mine))
                                 (tuned-panel--buffers 'right)))))))
(ert-deftest tuned-panel-dired-shows-file-names-only ()
  "A Dired listing in the narrow panel hides its details."
  (tuned-panel-tests--with-panel
    (let ((dired (dired-noselect temporary-file-directory)))
      (push dired tuned-panel-tests--buffers)
      (tuned-panel-show dired)
      (should (buffer-local-value 'dired-hide-details-mode dired)))))

(ert-deftest tuned-panel-tab-labels-stay-short ()
  "The Git tab names its repository only when there are two Git tabs."
  (with-temp-buffer
    (rename-buffer "*git-status: one*")
    (setq default-directory "/tmp/one/")
    (let ((one (current-buffer)))
      (should (equal " Git " (tuned-panel--tab-name one (list one))))
      (with-temp-buffer
        (rename-buffer "*git-status: two*")
        (should (equal " Git one "
                       (tuned-panel--tab-name one (list one (current-buffer)))))))))

(ert-deftest tuned-panel-next-and-previous-tab-wrap-around ()
  "The tab keys step through the tool buffers and wrap at the ends."
  (tuned-panel-tests--with-panel
    (let* ((git (tuned-panel-tests--buffer "*git-status: repo*"))
           (shell (tuned-panel-tests--shell))
           (window (tuned-panel-show git))
           (tabs (tuned-panel--buffers)))
      (tuned-panel-next-tab)
      (should (eq (nth (mod (1+ (seq-position tabs git)) (length tabs)) tabs)
                  (window-buffer window)))
      (tuned-panel-show shell)
      (tuned-panel-previous-tab)
      (should (eq (nth (mod (1- (seq-position tabs shell)) (length tabs)) tabs)
                  (window-buffer window))))))

(ert-deftest tuned-panel-never-takes-a-file ()
  "A source buffer is shown outside the panel, even from the selected panel."
  (tuned-panel-tests--with-panel
    (let* ((panel (tuned-panel-show (tuned-panel-tests--shell) t))
           (file (tuned-panel-tests--buffer "other-file.el" #'emacs-lisp-mode))
           (window (tuned-windows-display-buffer file)))
      (should-not (eq window panel))
      (should-not (window-parameter window 'window-side)))))

(ert-deftest tuned-panel-moves-a-file-out-of-the-panel ()
  "A file put in the panel goes to a source window; the panel gets its tab back."
  (tuned-panel-tests--with-panel
    (let* ((shell (tuned-panel-tests--shell))
           (panel (tuned-panel-show shell t))
           (file (tuned-panel-tests--buffer "other-file.el" #'emacs-lisp-mode)))
      (set-window-buffer panel file)
      (tuned-panel--fix)
      (should (eq shell (window-buffer panel)))
      (let ((window (get-buffer-window file)))
        (should window)
        (should-not (window-parameter window 'window-side))
        (should (eq window (selected-window)))))))

(ert-deftest tuned-panel-moves-a-tool-out-of-a-source-window ()
  "A tool buffer shown in a source window moves to the panel."
  (tuned-panel-tests--with-panel
    (let ((source (selected-window))
          (before (window-buffer (selected-window)))
          (git (tuned-panel-tests--buffer "*git-status: repo*")))
      (set-window-buffer source git)
      (tuned-panel--fix)
      (should (eq before (window-buffer source)))
      (should (eq git (window-buffer (tuned-panel-window)))))))

(ert-deftest tuned-panel-shows-another-tab-when-one-is-killed ()
  "A killed tab gives way to another tab; the last one closes the panel."
  (tuned-panel-tests--with-panel
    (let* ((git (tuned-panel-tests--buffer "*git-status: repo*"))
           (shell (tuned-panel-tests--shell))
           (panel (progn (tuned-panel-show git) (tuned-panel-show shell))))
      (dolist (other (tuned-panel--buffers))
        (unless (memq other (list git shell)) (kill-buffer other)))
      (kill-buffer shell)
      (should (window-live-p panel))
      (should (eq git (window-buffer panel)))
      (kill-buffer git)
      (tuned-panel--fix)
      (should-not (tuned-panel-window)))))

(ert-deftest tuned-panel-tab-close-button-kills-the-tab ()
  "Each tab has an x; closing a tab kills its buffer and shows another tab."
  (tuned-panel-tests--with-panel
    (let* ((git (tuned-panel-tests--buffer "*git-status: repo*"))
           (shell (tuned-panel-tests--shell))
           (panel (progn (tuned-panel-show git) (tuned-panel-show shell))))
      (should (eq tuned-panel-close-button
                  (buffer-local-value 'tab-line-close-button-show shell)))
      (with-selected-window panel
        (funcall (buffer-local-value 'tab-line-close-tab-function shell) shell))
      (should-not (buffer-live-p shell))
      (should (window-live-p panel))
      (should (tuned-panel-buffer-p (window-buffer panel))))))

(defvar tuned-panel-tests--ran-from nil
  "The buffer of the window `tuned-panel-tests--open-shell' ran from.")

(defvar tuned-panel-tests--opening-tool nil
  "The value of `tuned-panel--opening-tool' seen by the tool's command.")

(defun tuned-panel-tests--open-shell ()
  "A stand-in for a command that opens a tool."
  (interactive)
  (setq tuned-panel-tests--ran-from (window-buffer (selected-window))
        tuned-panel-tests--opening-tool tuned-panel--opening-tool))

(ert-deftest tuned-panel-plus-button-lists-the-tools ()
  "The + is on the tab line; its page lists each tool, its keys and state."
  (tuned-panel-tests--with-panels
    (let ((git (tuned-panel-tests--buffer "*git-status: repo*"))
          (tuned-panel-tools '((git-status "Git status" ignore)
                               (eshell "Shell" tuned-panel-tests--open-shell))))
      (tuned-panel-show git)
      (should (buffer-local-value 'tab-line-new-button-show git))
      (should (eq #'tuned-panel-new-tab
                  (buffer-local-value 'tab-line-new-tab-choice git)))
      (should (memq #'tuned-panel--tabs
                    (buffer-local-value 'tab-line-new-button-functions git)))
      (keymap-set global-map "C-c z z" #'tuned-panel-tests--open-shell)
      (unwind-protect
          (progn
            (tuned-panel-new-tab)
            (let ((page (window-buffer (tuned-panel-window))))
              (push page tuned-panel-tests--buffers)
              (should (tuned-panel--launcher-p page))
              (should (eq (selected-window) (tuned-panel-window 'right)))
              (should (equal " New tab " (tuned-panel--tab-name page)))
              (with-current-buffer page
                (should (string-match-p "Shell +C-c z z" (buffer-string)))
                (should (string-match-p "Git status ●" (buffer-string)))
                (should (string-match-p "RIGHT PANEL" (buffer-string)))
                (should (string-match-p "BOTTOM PANEL" (buffer-string)))
                (should (< (string-match "BOTTOM PANEL" (buffer-string))
                           (string-match "Shell" (buffer-string))
                           (string-match "RIGHT PANEL" (buffer-string))
                           (string-match "Git status" (buffer-string))))
                (should (eq 'help-key-binding
                            (get-text-property (string-match "C-c z z" (buffer-string))
                                               'face (buffer-string))))
                (should (string-match-p "Cycle through tabs +C-Tab" (buffer-string)))
                (should (string-match-p "Hide the panel" (buffer-string))))))
        (keymap-unset global-map "C-c z z" t)))))

(ert-deftest tuned-panel-key-labels-read-as-on-the-keyboard ()
  "Function keys read F9; the super modifier reads ⌘ on macOS only."
  (should (equal "F9" (tuned-panel--key-label "<f9>")))
  (should (equal "SPC ." (tuned-panel--key-label "SPC .")))
  (should (equal (if (eq system-type 'darwin) "⌘." "s-.")
                 (tuned-panel--key-label "s-."))))

(ert-deftest tuned-panel-launcher-opens-the-tool-in-its-place ()
  "RET on a line of the page opens that tool, and the page goes away."
  (tuned-panel-tests--with-panel
    (let ((tuned-panel-tools '((eshell "Shell" tuned-panel-tests--open-shell)))
          (source-buffer (window-buffer (selected-window))))
      (tuned-panel-show (tuned-panel-tests--buffer "*git-status: repo*"))
      (tuned-panel-new-tab)
      (setq tuned-panel-tests--ran-from nil
            tuned-panel-tests--opening-tool nil)
      (with-current-buffer (window-buffer (tuned-panel-window))
        (should (looking-at "Shell"))
        (tuned-panel-launcher-open))
      (should (eq source-buffer tuned-panel-tests--ran-from))
      (should tuned-panel-tests--opening-tool)
      (should-not (get-buffer tuned-panel--launcher-name)))))

(ert-deftest tuned-panel-toggle-without-tools-opens-the-launcher ()
  "With no tool open, showing the panel shows the page that says how to."
  (tuned-panel-tests--with-panel
    (dolist (buffer (tuned-panel--buffers)) (kill-buffer buffer))
    (tuned-panel-toggle)
    (let ((page (window-buffer (tuned-panel-window))))
      (push page tuned-panel-tests--buffers)
      (should (tuned-panel--launcher-p page)))))

(ert-deftest tuned-panel-plus-click-from-a-source-window-lists-the-tools ()
  "A click on the panel's + while a source window is selected opens the tool
list, not Emacs's buffer menu: the click does not select the panel."
  (let ((before (default-value 'tab-line-new-tab-choice)))
    (tuned-panel-tests--with-panel
      (let* ((source (selected-window))
             (panel (tuned-panel-show (tuned-panel-tests--shell)))
             (listed nil))
        (should (eq source (selected-window)))
        (cl-letf (((symbol-function 'tuned-panel-new-tab) (lambda () (setq listed t))))
          (let ((last-nonmenu-event (list 'mouse-1 (list panel 'tab-line '(0 . 0) 0))))
            (tab-line-new-tab last-nonmenu-event)))
        (should listed)))
    (should (equal before (default-value 'tab-line-new-tab-choice)))))

(ert-deftest tuned-panel-plus-shows-an-open-tool-or-opens-one ()
  "Choosing an open tool shows its tab; another tool's command runs from the
source window, not from the panel."
  (tuned-panel-tests--with-panel
    (let* ((source-buffer (window-buffer (selected-window)))
           (git (tuned-panel-tests--buffer "*git-status: repo*"))
           (shell (tuned-panel-tests--shell))
           (panel (progn (tuned-panel-show git) (tuned-panel-show shell t))))
      (setq tuned-panel-tests--ran-from nil)
      (tuned-panel--open-tool '(git-status "Git status" ignore))
      (should (eq git (window-buffer panel)))
      (kill-buffer shell)
      (select-window panel)
      (tuned-panel--open-tool '(eshell "Shell" tuned-panel-tests--open-shell))
      (should (eq source-buffer tuned-panel-tests--ran-from)))))

(ert-deftest tuned-panel-close-tab-closes-the-shown-tab ()
  "The close command kills the tab the panel shows; another tab takes its place."
  (tuned-panel-tests--with-panel
    (let* ((git (tuned-panel-tests--buffer "*git-status: repo*"))
           (shell (tuned-panel-tests--shell))
           (panel (progn (tuned-panel-show git) (tuned-panel-show shell))))
      (tuned-panel-close-tab)
      (should-not (buffer-live-p shell))
      (should (eq git (window-buffer panel))))))

(ert-deftest tuned-panel-has-chromes-tab-keys ()
  "The panel buffers have Chrome's tab keys for Windows and Linux, but not its
closing keys: C-w starts Evil's window keys, and C-<f4> is the user's."
  (dolist (binding '(("C-<tab>" . tuned-panel-next-tab)
                     ("C-S-<tab>" . tuned-panel-previous-tab)
                     ("C-<next>" . tuned-panel-next-tab)
                     ("C-<prior>" . tuned-panel-previous-tab)
                     ("C-t" . tuned-panel-new-tab)))
    (should (eq (cdr binding)
                (keymap-lookup tuned-panel-buffer-mode-map (car binding)))))
  (should-not (keymap-lookup tuned-panel-buffer-mode-map "C-w"))
  (should-not (keymap-lookup tuned-panel-buffer-mode-map "C-<f4>"))
  (should (equal "C-PgDn" (tuned-panel--key-label "C-<next>")))
  (should (equal "C-F4" (tuned-panel--key-label "C-<f4>"))))

(ert-deftest tuned-panel-toggle-reopens-the-last-tab ()
  "Toggling hides the panel and brings it back with the same tab."
  (tuned-panel-tests--with-panel
    (let ((git (tuned-panel-tests--buffer "*git-status: repo*"))
          (shell (tuned-panel-tests--shell)))
      (tuned-panel-show git)
      (tuned-panel-show shell)
      (tuned-panel-toggle)
      (should-not (tuned-panel-window))
      (tuned-panel-toggle)
      (should (eq shell (window-buffer (tuned-panel-window)))))))

(ert-deftest tuned-panel-mode-off-unhooks-the-policy ()
  "Turning the mode off gives the window policy back to `tuned-windows'."
  (tuned-panel-tests--with-panel
    (should (eq #'tuned-panel--window-for tuned-windows-panel-function)))
  (should-not tuned-windows-panel-function)
  (should-not (memq #'tuned-panel--buffer-changed
                    (default-value 'window-buffer-change-functions))))

(ert-deftest tuned-panel-leaves-the-stock-shell-and-scratch-alone ()
  "The stock `eshell' and *scratch* keep their windows: only pinned buffers are tabs."
  (tuned-panel-tests--with-panel
    (let* ((shell (tuned-panel-tests--buffer "*eshell*"))
           (scratch (get-scratch-buffer-create))
           (shell-window (tuned-windows-display-buffer shell))
           (scratch-window (tuned-windows-display-buffer scratch)))
      (should-not (window-parameter shell-window 'tuned-panel))
      (should-not (window-parameter scratch-window 'tuned-panel))
      (should-not (memq shell (tuned-panel--buffers)))
      (should-not (memq scratch (tuned-panel--buffers))))))

(ert-deftest tuned-panel-tabs-tuned-scratch-not-scratch ()
  "`tuned-scratch-buffer' makes *tuned-scratch* a panel tab; *scratch* stays out."
  (require 'tuned-scratch-buffer)
  (tuned-panel-tests--with-panel
    (let* ((scratch (get-scratch-buffer-create))
           (tuned (progn (tuned-scratch-buffer) (get-buffer "*tuned-scratch*")))
           (window (tuned-panel-window)))
      (should (equal "*tuned-scratch*" (buffer-name tuned)))
      (should (eq tuned (window-buffer window)))
      (should (memq tuned (tuned-panel--buffers)))
      (should-not (memq scratch (tuned-panel--buffers)))
      (should (equal " Scratch " (tuned-panel--tab-name tuned)))
      (should (eq 'scratch (tuned-panel--role tuned)))
      (should-not (eq 'scratch (tuned-panel--role scratch)))
      (with-current-buffer tuned (should (derived-mode-p 'text-mode)))
      (kill-buffer tuned))))

(ert-deftest tuned-panel-doctor-report-is-a-tab ()
  "With the panel on, the Doctor report is a panel tab, shown and selected there."
  (require 'tuned-doctor)
  (let ((tuned-panel--pins nil))
    (tuned-panel-tests--with-panel
      (cl-letf (((symbol-function 'tuned-doctor-report) (lambda () "Doctor test\n")))
        (tuned-doctor))
      (let ((buffer (get-buffer "*tuned-doctor*")))
        (should (eq buffer (window-buffer (tuned-panel-window))))
        (should (equal " Doctor " (tuned-panel--tab-name buffer))))
      (kill-buffer "*tuned-doctor*"))))

(ert-deftest tuned-panel-tab-line-ends-with-the-expand-button ()
  "The panel's tab line ends with the expand button, after the tabs and the +."
  (tuned-panel-tests--with-panel
    (tuned-panel-show (tuned-panel-tests--shell))
    (should (equal " □ " (substring-no-properties (car (last (tuned-panel--tab-line))))))
    (should (eq 'tuned-panel-expand
                (keymap-lookup tuned-panel--expand-map "<tab-line> <down-mouse-1>")))))

(ert-deftest tuned-panel-expand-enlarges-then-restores ()
  "The expand button enlarges the panel with golden-ratio; again restores it."
  (skip-unless (locate-library "golden-ratio"))
  (require 'golden-ratio)
  (tuned-panel-tests--with-panel
    (tuned-panel-show (tuned-panel-tests--shell))
    (split-window (selected-window) nil 'right)
    (let ((before (window-width (tuned-panel-window))))
      (tuned-panel-expand)
      (should (> (window-width (tuned-panel-window)) before))
      (should (equal " ⊟ " (substring-no-properties
                            (car (last (tuned-panel--tab-line))))))
      (tuned-panel-expand)
      (should (= before (window-width (tuned-panel-window))))
      (should (equal " □ " (substring-no-properties
                            (car (last (tuned-panel--tab-line)))))))))

(ert-deftest tuned-panel-expanded-by-golden-ratio-shows-the-minus ()
  "A panel enlarged by golden-ratio itself, as SPC w g does, shows the minus."
  (skip-unless (locate-library "golden-ratio"))
  (require 'golden-ratio)
  (tuned-panel-tests--with-panel
    (tuned-panel-show (tuned-panel-tests--shell))
    (split-window (selected-window) nil 'right)
    (let ((window (tuned-panel-window)))
      (select-window window)
      (golden-ratio 1)
      (select-window (get-buffer-window (tuned-panel-tests--shell)))
      (should (equal " ⊟ " (substring-no-properties
                            (car (last (tuned-panel--tab-line)))))))))

(ert-deftest tuned-panel-eshell-reuses-the-shell-of-a-folder ()
  "`tuned-eshell' shows the panel shell already in the folder; another folder
gets a shell of its own, named after it."
  (require 'tuned-eshell)
  (let (first second)
    (unwind-protect
        (tuned-panel-tests--with-panel
          (let ((source (tuned-panel--source-window)))
            (tuned-eshell)
            (setq first (window-buffer (tuned-panel-window)))
            ;; The same folder again: the same shell, no new tab.
            (select-window (tuned-panel--source-window))
            (tuned-eshell)
            (should (eq first (window-buffer (tuned-panel-window))))
            (should (= 1 (seq-count (lambda (b) (eq (tuned-panel--role b) 'eshell))
                                    (tuned-panel--buffers))))
            ;; Another folder: a shell of its own.
            (with-current-buffer (window-buffer source)
              (setq default-directory "/tmp/"))
            (select-window (tuned-panel--source-window))
            (tuned-eshell)
            (setq second (window-buffer (tuned-panel-window)))
            (should-not (eq first second))
            (should (memq first (tuned-panel--buffers)))
            (should (memq second (tuned-panel--buffers)))
            (should (equal " Shell tmp "
                           (tuned-panel--tab-name second (tuned-panel--buffers))))))
      (mapc (lambda (b) (when (and b (buffer-live-p b)) (kill-buffer b)))
            (list first second)))))

(ert-deftest tuned-scratch-buffer-keeps-its-text-in-a-file ()
  "The text of *tuned-scratch* is saved to its file and read back when the
buffer is made again, as after a restart."
  (require 'tuned-scratch-buffer)
  (let* ((file (make-temp-file "tuned-scratch-test"))
         (tuned-scratch-buffer-file file))
    (unwind-protect
        (progn
          (when (get-buffer tuned-scratch-buffer-name)
            (kill-buffer tuned-scratch-buffer-name))
          (with-current-buffer (tuned-scratch-buffer--buffer)
            (erase-buffer)
            (insert "keep this note"))
          (tuned-scratch-buffer-save)
          (kill-buffer tuned-scratch-buffer-name)
          (with-current-buffer (tuned-scratch-buffer--buffer)
            (should (equal "keep this note" (buffer-string)))
            (should (derived-mode-p 'text-mode))))
      (when (get-buffer tuned-scratch-buffer-name)
        (kill-buffer tuned-scratch-buffer-name))
      (delete-file file))))

(ert-deftest tuned-panel-fills-the-frame-with-its-tabs ()
  "With the panel selected, delete-other-windows makes the panel the frame's
only window, its tabs kept; toggling puts the side panel back."
  (tuned-panel-tests--with-panel
    (tuned-panel-show (tuned-panel-tests--shell))
    (let ((tabs (tuned-panel--buffers)))
      (select-window (tuned-panel-window))
      (delete-other-windows)
      (should (tuned-panel--maximized-p))
      (should-not (window-parameter (tuned-panel-window) 'window-side))
      (should (= 1 (length (window-list nil 'nomini))))
      (should (equal tabs (tuned-panel--buffers)))
      (tuned-panel-toggle)
      (should-not (tuned-panel--maximized-p))
      (should (window-parameter (tuned-panel-window) 'window-side))
      (should (equal tabs (tuned-panel--buffers))))))

(ert-deftest tuned-panel-opened-tool-brings-the-side-panel-back ()
  "A tool opened while the panel fills the frame puts the panel back at its
side, with the tool's tab; switching tabs keeps it filling the frame."
  (tuned-panel-tests--with-panel
    (tuned-panel-show (tuned-panel-tests--shell))
    (let ((shell (tuned-panel-tests--shell))
          (other (tuned-panel-tests--buffer "*tuned-panel-test-other*")))
      (select-window (tuned-panel-window))
      (delete-other-windows)
      (should (tuned-panel--maximized-p))
      ;; A tab switch keeps the frame.
      (tuned-panel-next-tab)
      (should (tuned-panel--maximized-p))
      ;; A tool opened from outside brings the side panel back, with its tab.
      (tuned-panel-show (tuned-panel-pin other 'scratch "Other") t)
      (should-not (tuned-panel--maximized-p))
      (should (window-parameter (tuned-panel-window) 'window-side))
      (should (eq other (window-buffer (tuned-panel-window))))
      (should (memq shell (tuned-panel--buffers))))))

(defun tuned-panel-tests--layout ()
  "The windows as (BUFFER-NAME SIDE), the panel's side or nil."
  (mapcar (lambda (window)
            (list (buffer-name (window-buffer window))
                  (window-parameter window 'window-side)))
          (window-list nil 'nomini)))

(ert-deftest tuned-panel-file-from-a-maximized-panel-takes-the-source-window ()
  "A file opened while the panel fills the frame goes to the source window,
and the panel goes back to its side: by `find-file' in the panel (eshell's
`vi') and by a request that must not use the panel (RET in the Git status)."
  (let ((tuned-windows-mode-was tuned-windows-mode)
        (file (make-temp-file "tuned-panel-file" nil ".el")))
    (unwind-protect
        (progn
          (tuned-windows-mode 1)
          (dolist (request '(same-window other-window))
            (tuned-panel-tests--with-panel
              (let ((tool (tuned-panel-tests--buffer "*git-status: repo*")))
                (tuned-panel-show tool t)
                (delete-other-windows)
                (should (tuned-panel--maximized-p))
                (if (eq request 'same-window)
                    (find-file file)
                  (let ((switch-to-buffer-obey-display-actions t)
                        (display-buffer-overriding-action
                         '(tuned-windows-display-buffer-action
                           (inhibit-same-window . t))))
                    (find-file file)))
                (tuned-panel--fix)
                (should-not (tuned-panel--maximized-p))
                (should (eq tool (window-buffer (tuned-panel-window))))
                (should (window-parameter (tuned-panel-window) 'window-side))
                (should (= 2 (length (window-list nil 'nomini))))
                (should (member (list (file-name-nondirectory file) nil)
                                (tuned-panel-tests--layout)))
                (kill-buffer (get-file-buffer file))))))
      (unless tuned-windows-mode-was (tuned-windows-mode -1))
      (delete-file file))))

;;; Three panels: left, bottom and right

(ert-deftest tuned-panel-puts-each-tool-in-its-own-panel ()
  "Dired goes to the left panel, the shell to the bottom one and the Git
status to the right one; the side panels take the full height."
  (tuned-panel-tests--with-panels
    (let* ((dired (tuned-panel-tests--buffer "*tuned-dired: lisp*"))
           (shell (tuned-panel-tests--shell))
           (git (tuned-panel-tests--buffer "*git-status: repo*"))
           (left (tuned-windows-display-buffer dired))
           (bottom (tuned-panel-show shell))
           (right (tuned-windows-display-buffer git)))
      (should window-sides-vertical)
      (should (equal '(left bottom right)
                     (mapcar (lambda (w) (window-parameter w 'window-side))
                             (list left bottom right))))
      (should (= 3 (length (delete-dups (list left bottom right)))))
      (should (equal (list left (selected-window))
                     (list (tuned-panel-window 'left) (tuned-panel--source-window))))
      (should (eq dired (window-buffer left)))
      (should (eq shell (window-buffer bottom)))
      (should (eq git (window-buffer right))))))

(ert-deftest tuned-panel-tab-line-lists-its-own-panel ()
  "A panel's tab line holds its own tabs only, and its tab keys cycle them."
  (tuned-panel-tests--with-panels
    (let* ((shell (tuned-panel-tests--shell))
           (git (tuned-panel-tests--buffer "*git-status: repo*"))
           (scratch (tuned-panel-pin (tuned-panel-tests--buffer "*panel-scratch*")
                                     'scratch "Scratch"))
           (bottom (tuned-panel-show shell))
           (right (tuned-panel-show git t)))
      (with-current-buffer git
        (should (memq scratch (tuned-panel--tabs)))
        (should-not (memq shell (tuned-panel--tabs))))
      (tuned-panel-next-tab)
      (should (eq scratch (window-buffer right)))
      (tuned-panel-next-tab)
      (should (eq git (window-buffer right)))
      (should (eq shell (window-buffer bottom))))))

(ert-deftest tuned-panel-last-tab-closes-only-its-panel ()
  "Killing the last tab of a panel closes that panel; the others stay."
  (tuned-panel-tests--with-panels
    (let* ((shell (tuned-panel-tests--shell))
           (git (tuned-panel-tests--buffer "*git-status: repo*"))
           (right (progn (tuned-panel-show shell) (tuned-panel-show git))))
      (kill-buffer shell)
      (tuned-panel--fix)
      (should-not (tuned-panel-window 'bottom))
      (should (window-live-p right))
      (should (eq git (window-buffer (tuned-panel-window 'right)))))))

(ert-deftest tuned-panel-toggle-hides-and-restores-every-panel ()
  "SPC . hides every panel and brings each back with its tab; the panel of
the last tab is selected.  SPC o hides and shows one panel."
  (tuned-panel-tests--with-panels
    (let ((dired (tuned-panel-tests--buffer "*tuned-dired: lisp*"))
          (shell (tuned-panel-tests--shell))
          (git (tuned-panel-tests--buffer "*git-status: repo*")))
      (tuned-panel-show dired)
      (tuned-panel-show git)
      (tuned-panel-show shell)
      (tuned-panel-toggle)
      (should-not (tuned-panel--windows))
      (tuned-panel-toggle)
      (should (eq dired (window-buffer (tuned-panel-window 'left))))
      (should (eq git (window-buffer (tuned-panel-window 'right))))
      (should (eq shell (window-buffer (selected-window))))
      (tuned-panel-toggle-left)
      (should-not (tuned-panel-window 'left))
      (should (tuned-panel-window 'right))
      (tuned-panel-toggle-left)
      (should (eq dired (window-buffer (tuned-panel-window 'left))))
      (should (eq (tuned-panel-window 'left) (selected-window))))))

(ert-deftest tuned-panel-toggle-side-without-tabs-opens-the-launcher ()
  "Showing a panel that has no tab opens the launcher page in it."
  (tuned-panel-tests--with-panels
    (tuned-panel-show (tuned-panel-tests--shell))
    (tuned-panel-toggle-side 'left)
    (let ((page (window-buffer (tuned-panel-window 'left))))
      (push page tuned-panel-tests--buffers)
      (should (tuned-panel--launcher-p page))
      (should (eq 'left (tuned-panel--side-of page))))))

(ert-deftest tuned-panel-tab-of-another-panel-moves-there ()
  "A tab switched into the wrong panel goes to its own; the panel it came
into shows its own tab again."
  (tuned-panel-tests--with-panels
    (let* ((shell (tuned-panel-tests--shell))
           (git (tuned-panel-tests--buffer "*git-status: repo*"))
           (bottom (tuned-panel-show shell)))
      (set-window-buffer bottom git)
      (tuned-panel--fix)
      (should (eq shell (window-buffer (tuned-panel-window 'bottom))))
      (should (eq git (window-buffer (tuned-panel-window 'right)))))))

(ert-deftest tuned-panel-plus-opens-the-page-in-the-panel-clicked ()
  "The + of the left panel opens the page there; a tool chosen on it opens
in its own panel."
  (tuned-panel-tests--with-panels
    (let* ((dired (tuned-panel-tests--buffer "*tuned-dired: lisp*"))
           (left (tuned-panel-show dired t))
           (git (tuned-panel-tests--buffer "*git-status: repo*")))
      (tuned-panel-new-tab)
      (should (eq left (tuned-panel-window 'left)))
      (should (tuned-panel--launcher-p (window-buffer left)))
      (tuned-panel--open-tool '(git-status "Git status" ignore))
      (should (eq git (window-buffer (tuned-panel-window 'right))))
      (kill-buffer tuned-panel--launcher-name)
      (should (eq dired (window-buffer (tuned-panel-window 'left)))))))

(ert-deftest tuned-panel-new-shell-from-a-filled-frame-leaves-no-tool-behind ()
  "A new shell while a panel fills the frame puts the panels back for good.
Making it used to restore the window configuration afterwards, which left
the tool in the source window, marked as a panel."
  (tuned-panel-tests--with-panels
    (let ((dired (tuned-panel-tests--buffer "*tuned-dired: lisp*"))
          (eshell-directory-name (make-temp-file "tuned-panel-eshell" t)))
      (select-window (tuned-panel-show dired))
      (delete-other-windows)
      (should (tuned-panel--maximized-p))
      (unwind-protect
          (progn
            (tuned-eshell)
            (push (window-buffer (tuned-panel-window 'bottom))
                  tuned-panel-tests--buffers)
            (dolist (window (window-list nil 'nomini))
              (should (eq (and (window-parameter window 'tuned-panel) t)
                          (and (window-parameter window 'window-side) t)))))
        (delete-directory eshell-directory-name t)))))

(ert-deftest tuned-panel-maximized-panel-brings-the-others-back ()
  "A panel filling the frame hides the other panels; back at its side, they
come back with their tabs."
  (tuned-panel-tests--with-panels
    (let ((dired (tuned-panel-tests--buffer "*tuned-dired: lisp*"))
          (shell (tuned-panel-tests--shell)))
      (tuned-panel-show dired)
      (select-window (tuned-panel-show shell))
      (delete-other-windows)
      (should (tuned-panel--maximized-p))
      (should (= 1 (length (window-list nil 'nomini))))
      (should (eq shell (window-buffer (tuned-panel-window 'bottom))))
      (tuned-panel-toggle)
      (should-not (tuned-panel--maximized-p))
      (should (eq 'bottom (window-parameter (tuned-panel-window 'bottom) 'window-side)))
      (should (eq dired (window-buffer (tuned-panel-window 'left)))))))

(ert-deftest tuned-panel-survives-three-panels-being-rebuilt ()
  "Hiding and restoring the side windows keeps each panel on its side."
  (tuned-panel-tests--with-panels
    (let ((dired (tuned-panel-tests--buffer "*tuned-dired: lisp*"))
          (shell (tuned-panel-tests--shell)))
      (tuned-panel-show dired)
      (tuned-panel-show shell)
      (window-toggle-side-windows)
      (window-toggle-side-windows)
      (should (eq dired (window-buffer (tuned-panel-window 'left))))
      (should (eq shell (window-buffer (tuned-panel-window 'bottom)))))))

(ert-deftest tuned-panel-quickfix-is-a-tab-of-the-bottom-panel ()
  "The quickfix list opens in the bottom panel, beside the shell; :cclose
shows the shell again and keeps the list."
  (require 'tuned-quickfix)
  (let ((tuned-quickfix--current nil))
    (tuned-panel-tests--with-panels
      (let* ((shell (tuned-panel-tests--shell))
             (list (tuned-quickfix--fill (lambda () (insert "a.el:1: one\n")) "one")))
        (push list tuned-panel-tests--buffers)
        (should (eq 'quickfix (tuned-panel--role list)))
        (tuned-panel-show shell)
        (tuned-quickfix-open)
        (let ((bottom (tuned-panel-window 'bottom)))
          (should (eq list (window-buffer bottom)))
          (should (eq bottom (selected-window)))
          (should (equal " Quickfix " (tuned-panel--tab-name list)))
          (tuned-quickfix-close)
          (should (eq shell (window-buffer bottom)))
          (should (buffer-live-p list)))))))

(ert-deftest tuned-panel-stray-tool-does-not-replace-the-panel ()
  "A tool left in an editing window becomes a tab, not the panel's view.
This is F6 after `emacs -nw .': the built-in Dired was still in the editing
window when the panel opened with tuned-dired."
  (let ((shown (get-buffer-create "*tuned-dired: panel-shown*"))
        (stray (get-buffer-create "*tuned-dired: panel-stray*"))
        (was-on tuned-panel-mode))
    (unwind-protect
        (save-window-excursion
          (tuned-panel-mode 1)
          (dolist (buffer (list shown stray))
            (with-current-buffer buffer (special-mode)))
          (delete-other-windows)
          (switch-to-buffer stray t)
          (set-window-buffer nil stray)
          (let ((main (selected-window))
                (panel (tuned-panel-show shown t)))
            (tuned-panel--fix-source-windows)
            (should (eq (window-buffer panel) shown))
            (should-not (eq (window-buffer main) stray))
            (should (memq stray (tuned-panel--buffers 'left)))
            ;; Point on the stray does show it: the user just opened it.
            (select-window main)
            (set-window-buffer main stray)
            (tuned-panel--fix-source-windows)
            (should (eq (window-buffer panel) stray))))
      (unless was-on (tuned-panel-mode -1))
      (kill-buffer shown)
      (kill-buffer stray))))

(ert-deftest tuned-panel-opening-a-file-from-dired-leaves-two-windows ()
  "`emacs -nw DIRECTORY', then l on a file: the panel and the file, no more.
The file went into a new window beside the Dired one, which then had nothing
to go back to."
  (let ((dired (get-buffer-create "*tuned-dired: two-windows*"))
        (file (get-buffer-create "two-windows.el"))
        (was-on tuned-panel-mode))
    (unwind-protect
        (save-window-excursion
          (tuned-panel-mode 1)
          (with-current-buffer dired (special-mode))
          (with-current-buffer file (emacs-lisp-mode))
          (let ((ignore-window-parameters t))
            (delete-other-windows))
          ;; As a session starts: *scratch* first, then the directory.
          (with-current-buffer (get-scratch-buffer-create) (erase-buffer))
          (set-window-buffer nil (get-scratch-buffer-create))
          (set-window-prev-buffers nil nil)
          (set-window-buffer nil dired)
          (set-window-prev-buffers
           nil (list (list (get-scratch-buffer-create)
                           (copy-marker 1) (copy-marker 1))))
          (let ((main (selected-window))
                (new (split-window nil nil 'right)))
            (set-window-buffer new file)
            (select-window new)
            (tuned-panel--fix-source-windows)
            (should-not (window-live-p main))
            (should (equal (sort (mapcar (lambda (window)
                                           (buffer-name (window-buffer window)))
                                         (window-list nil 'nomini))
                                 #'string<)
                           (sort (list (buffer-name dired) (buffer-name file))
                                 #'string<)))
            (should (eq (window-buffer (selected-window)) file))))
      (unless was-on (tuned-panel-mode -1))
      (kill-buffer dired)
      (kill-buffer file))))

(ert-deftest tuned-panel-keeps-a-file-switched-to-in-a-filled-frame ()
  "Putting the panels back keeps the file visited while one filled the frame."
  (tuned-panel-tests--with-panels
    (tuned-panel-show (tuned-panel-tests--buffer "*git-status: repo*") t)
    (tuned-panel-maximize)
    (let ((other (tuned-panel-tests--buffer "panel-other.el" #'emacs-lisp-mode)))
      (switch-to-buffer other)
      (tuned-panel-toggle)
      (should (get-buffer-window other)))))

(ert-deftest tuned-panel-recovers-when-the-filled-window-is-deleted ()
  "A toggle brings back both panels and the source buffer."
  (let (filled)
    (tuned-panel-tests--with-panels
      (let ((source (window-buffer))
            (dired (tuned-panel-tests--buffer "*dired-x*" #'dired-mode))
            (git (tuned-panel-tests--buffer "*git-status: repo*")))
        (tuned-panel-show dired)
        (tuned-panel-show git t)
        (tuned-panel-maximize)
        (setq filled (selected-window))
        (split-window filled nil 'below)
        (delete-window filled)
        (tuned-panel-toggle)
        (should (get-buffer-window source))
        (should (get-buffer-window dired))
        (should (get-buffer-window git))))
    ;; Restoring the configuration brought the deleted window back, mark and
    ;; all; the next test must not find it.
    (when (window-live-p filled)
      (set-window-parameter filled 'tuned-panel nil))))

(ert-deftest tuned-panel-icons-follow-the-tagbar-style ()
  "Plain symbols by default, in a window too; Nerd Font icons when asked."
  (require 'tuned-tagbar)
  (cl-letf (((symbol-function 'display-graphic-p) (lambda (&rest _) t))
            ((symbol-function 'find-font) (lambda (&rest _) t)))
    (let ((tuned-tagbar-icon-style (default-value 'tuned-tagbar-icon-style)))
      (should-not (tuned-panel--nerd-font)))
    (let ((tuned-tagbar-icon-style 'nerd))
      (should (equal tuned-tagbar-nerd-font (tuned-panel--nerd-font))))))

;; The author's F7 and F8, from configs/xueliang-commands.el.
(defvar eshell-mode-hook nil)
(ert-deftest tuned-panel-author-f7-tagbar-left-and-f8-git-status-toggle ()
  (require 'tuned-git-status)
  (require 'tuned-tagbar)
  ;; Its eshell hook needs Evil, so it must not outlive the load.
  (let ((eshell-mode-hook eshell-mode-hook))
    (load (expand-file-name
           "../configs/xueliang-commands.el"
           (file-name-directory
            (symbol-file 'tuned-panel-author-f7-tagbar-left-and-f8-git-status-toggle
                         'ert--test)))
          nil t t))
  (tuned-panel-tests--with-panels
    (let ((tuned-tagbar-side tuned-tagbar-side))
      (xueliang-panel-layout-setup)
      (should (eq 'left (tuned-panel--role-side 'tagbar)))
      (should (eq 'right (tuned-panel--role-side 'git-status)))
      ;; Stands in for `SPC g g', so that no git process runs.
      (cl-letf (((symbol-function 'xueliang-git-status-window)
                 (lambda ()
                   (interactive)
                   (tuned-windows-display-buffer
                    (tuned-panel-tests--buffer "*git-status: f8*"
                                               #'tuned-git-status-mode)))))
        (let ((source (selected-window)))
          (xueliang-git-status-toggle)
          (should (tuned-panel-window 'right))
          (should (eq (selected-window) (tuned-panel-window 'right)))
          (xueliang-git-status-toggle)
          (should-not (tuned-panel-window 'right))
          (should (eq (selected-window) source))
          (xueliang-git-status-toggle)
          (should (eq (selected-window) (tuned-panel-window 'right))))))))

;; The author's F8, from configs/xueliang-commands.el.
(ert-deftest tuned-panel-author-f8-scratch-toggle ()
  "F8 and SPC b s show the scratch buffer in an ordinary split, not a panel."
  (require 'tuned-scratch-buffer)
  (let ((eshell-mode-hook eshell-mode-hook))
    (load (expand-file-name
           "../configs/xueliang-commands.el"
           (file-name-directory
            (symbol-file 'tuned-panel-author-f8-scratch-toggle 'ert--test)))
          nil t t))
  (tuned-panel-tests--with-panels
    (let ((text (tuned-panel-tests--buffer "*notes: f8*" #'text-mode))
          (tuned-scratch-buffer-file (make-temp-name
                                      (expand-file-name
                                       "tuned-f8-" temporary-file-directory))))
      (when (get-buffer tuned-scratch-buffer-name)
        (kill-buffer tuned-scratch-buffer-name))
      (switch-to-buffer text)
      (let ((source (selected-window)))
        (dotimes (_ 2)
          (xueliang-scratch-toggle)
          (should (equal tuned-scratch-buffer-name (buffer-name)))
          (should-not (tuned-panel-window 'right))
          (should-not (window-parameter nil 'window-side))
          (should-not tuned-panel-buffer-mode)
          (should (eq (window-in-direction 'right source) (selected-window)))
          ;; The panels' own upkeep leaves it where it is.
          (tuned-panel--fix)
          (should (equal tuned-scratch-buffer-name (buffer-name)))
          (xueliang-scratch-toggle)
          (should-not (get-buffer-window tuned-scratch-buffer-name))
          (should (eq (selected-window) source))
          (should (eq text (window-buffer source))))
        ;; SPC b s from inside a panel: beside the source, the panel stays.
        (let* ((git (tuned-panel-tests--buffer "*git-status: repo*"))
               (panel (tuned-panel-show git t)))
          (xueliang-open-scratch-buffer-window)
          (let ((window (selected-window)))
            (should (equal tuned-scratch-buffer-name (buffer-name)))
            (should-not (window-parameter window 'window-side))
            (should (eq (window-in-direction 'right source) window))
            (should (eq git (window-buffer panel)))
            ;; Again, from the source: the same window, no second split.
            (select-window source)
            (xueliang-open-scratch-buffer-window)
            (should (eq window (selected-window)))
            (should (= 1 (length (get-buffer-window-list
                                  tuned-scratch-buffer-name)))))
          ;; F8 closes the window SPC b s made.
          (xueliang-scratch-toggle)
          (should-not (get-buffer-window tuned-scratch-buffer-name))
          (should (eq text (window-buffer source)))
          (should (= 2 (length (window-list nil 'nomini)))) ; source and panel
          ;; With the panel filling the frame, the panel goes back first.
          (select-window (tuned-panel-window 'right))
          (tuned-panel-maximize)
          (xueliang-open-scratch-buffer-window)
          (should (equal tuned-scratch-buffer-name (buffer-name)))
          (should-not (window-parameter nil 'window-side))
          (should (eq git (window-buffer (tuned-panel-window 'right))))
          (should (get-buffer-window text))))
      (kill-buffer tuned-scratch-buffer-name))))

(provide 'tuned-panel-tests)
;;; tuned-panel-tests.el ends here
