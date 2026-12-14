;;; tuned-home.el --- The tuned-emacs home screen  -*- lexical-binding: t; -*-

;; Author: Xueliang Zhong
;; Version: 0.1.0
;; Package-Requires: ((emacs "30.1"))
;; Keywords: convenience

;; `tuned-home' draws and shows it; `SPC b h' and the start of Emacs call it.

;;; Code:

(require 'seq)
(require 'recentf)
(require 'tuned-core) ; tuned-lisp-dir, for the native-compile list
(require 'tuned-async) ; the selection is scanned in a child Emacs
(require 'tuned-spinner) ; the loader shown while it scans
(require 'evil nil t) ; optional: digit keys in normal and motion state

(autoload 'tuned-jobs "tuned-jobs" nil t)
(autoload 'tuned-perf-trace-show-folder "tuned-perf-trace" nil t)
(autoload 'tuned-describe-all-key-bindings "tuned-key-bindings" nil t)
(autoload 'tuned-doctor "tuned-doctor")

;; ============================================================
;; Options
;; ============================================================

(defgroup tuned-home nil
  "The tuned-emacs home screen."
  :group 'convenience)

(defcustom tuned-home-recent-count 9
  "How many recent files the home screen lists.  At most 9 have a key."
  :type 'natnum)

(defface tuned-home-greeting
  '((t (:inherit font-lock-comment-face :weight bold :height 1.5)))
  "The greeting at the top of the home screen.")

(defconst tuned-home-buffer-name "*Tuned Emacs*")

;; ============================================================
;; Drawing
;; ============================================================

(defvar-local tuned-home--files nil "The recent files listed, in key order.")

(defvar tuned-home-panel-help)

(defun tuned-home--split-help (line)
  "LINE of `tuned-home-panel-help' as (KEY . TEXT), or (nil . LINE).
Two or more spaces, or a tab, separate the key from what it does."
  (if (string-match "\\`\\(.*?\\)\\(?:  +\\|\t\\)\\(.*\\)\\'" line)
      (cons (match-string 1 line) (match-string 2 line))
    (cons nil line)))

(defun tuned-home--insert-centered (text face)
  "Insert TEXT in FACE, centred in the window, then a newline.
Centred by pixel width, so a variable-pitch or larger face is centred too."
  (let ((width (string-pixel-width (propertize text 'face face))))
    (insert (propertize " " 'display `(space :align-to (- center (,(/ width 2))))))
    (insert (propertize text 'face face) "\n")))

(defun tuned-home--insert-head ()
  "Insert the greeting."
  (tuned-home--insert-centered "Welcome to Tuned Emacs" 'tuned-home-greeting))

(defvar tuned-home--recentf-unclean nil
  "Non-nil while the start-up cleanup of `recentf-list' is still to run.")

(defun tuned-home--recent-files ()
  "Return the first `tuned-home-recent-count' files of `recentf-list'.
While the cleanup is still to run, files it would drop are skipped, so
only the few files listed are looked up on disk."
  (if (not tuned-home--recentf-unclean)
      (seq-take recentf-list tuned-home-recent-count)
    (let ((rest recentf-list)
          (count 0)
          files)
      (while (and rest (< count tuned-home-recent-count))
        (let* ((file (pop rest))
               (full (recentf-expand-file-name file)))
          (when (and (recentf-include-p full) (recentf-keep-p full))
            (push file files)
            (setq count (1+ count)))))
      (nreverse files))))

(defun tuned-home--recentf-cleanup ()
  "Run the cleanup of `recentf-list' that the start put off."
  (setq tuned-home--recentf-unclean nil)
  (let ((inhibit-message t))
    (recentf-cleanup)))

(defun tuned-home--enable-recentf ()
  "Turn `recentf-mode' on, leaving its cleanup for the first idle time.
By default enabling the mode looks up every saved file there and then,
which is a large part of the start.  Any other `recentf-auto-cleanup'
setting is left as it is."
  (if (or recentf-mode (not (eq recentf-auto-cleanup 'mode)))
      (recentf-mode 1)
    (let ((recentf-auto-cleanup 'never))
      (recentf-mode 1))
    (setq tuned-home--recentf-unclean t)
    (run-with-idle-timer 3 nil #'tuned-home--recentf-cleanup)))

(defun tuned-home--insert-recent ()
  "Insert the recent files, each with the digit that opens it."
  ;; One spelling per file: /Users/me/x and ~/x are the same entry.
  (setq recentf-list (seq-uniq (mapcar #'abbreviate-file-name recentf-list)))
  (setq tuned-home--files (tuned-home--recent-files))
  (when tuned-home--files
    (fancy-splash-insert :face '(variable-pitch font-lock-string-face italic)
                         "\nRecent Files:\n")
    (seq-do-indexed
     (lambda (file i)
       (fancy-splash-insert
        :face 'default (if (< i 9) (format "[%d] " (1+ i)) " ")
        :link (list file (lambda (_button) (find-file file)))
        "\n"))
     tuned-home--files)))

(defvar tuned-root)

(defun tuned-home--jobs-label ()
  "Return the text of the home screen's link to `*Tuned Jobs*'.
The name alone: the buffer, not the home screen, carries the counts, so
the home screen never has to redraw when a task starts or ends."
  "Async Jobs Report")

(defun tuned-home--open-personal-config ()
  "Open the folder of the personal config files, configs/, in Dired."
  (interactive)
  (dired (expand-file-name "configs/" tuned-root)))

(defconst tuned-home--actions
  `(("A" ,(tuned-home--jobs-label) tuned-jobs
     "Open *Tuned Jobs*: running, queued and failed tasks, with their logs")
    ("D" "Tuned Doctor Report" tuned-doctor
     "Show what is wrong: version, load failures, packages and startup")
    ("T" "Perf Trace Folder" tuned-perf-trace-show-folder
     "Open the trace folder; drag a trace file into ui.perfetto.dev"))
  "Quick links at the bottom of the home screen.
Each entry is (KEY LABEL COMMAND HELP).  KEY opens COMMAND, the way
the digit keys open the listed recent files.  The keys are capitals: they
are the tool's initial, not an order.  The compile links are in
`tuned-home--compile-actions', below a separator.")

(defconst tuned-home--compile-actions
  '(("B" "Byte Compilation Selection" tuned-byte-compile-selection
     "Choose which packages to byte-compile, one line each"))
  "The compile links, listed after the quick links, as (KEY LABEL COMMAND HELP).
The native compilation selection has no link here; M-x runs it.")

(defcustom tuned-home-panel-help
  '("SPC o h    show or hide the left panel"
    "SPC o j    show or hide the bottom panel"
    "SPC o l    show or hide the right panel"
    "SPC o o    go to the source window")
  "The lines shown under \"Side Panels:\", while `tuned-panel-mode' is on.
A configuration with its own keys for the panel's tools lists them here.
They are text only: the home screen binds none of them."
  :type '(repeat string))

(defvar tuned-panel-mode)

(defun tuned-home--quick-actions ()
  "The quick links in order: `tuned-home--actions', then the compile links."
  (append tuned-home--actions tuned-home--compile-actions))

(defconst tuned-home--start-actions
  '(("O" "Open a File" find-file)
    ("P" "Personal Configs" tuned-home--open-personal-config)
    ("?" "Universal Key Bindings Help" tuned-describe-all-key-bindings))
  "Links under \"To start\", one per line, as (KEY LABEL COMMAND).
The side-panel keys are not among them: they are listed below them, under
their own heading, while the panel is on (see `tuned-home--insert-tail').")

(defconst tuned-home--native-compile-major-modes
  '(("Emacs Lisp" . "elisp-mode.el")
    ("Org" . "org.el")
    ("Markdown" . "markdown-mode.el")
    ("Text" . "text-mode.el")
    ("Dired" . "dired.el")
    ("Eshell" . "esh-mode.el")
    ("Magit" . "magit.el")
    ("Diff" . "diff-mode.el")
    ("Help" . "help-mode.el")
    ("Info" . "info.el")
    ("Python" . "python.el")
    ("Ruby (tree-sitter)" . "ruby-ts-mode.el")
    ("Go (tree-sitter)" . "go-ts-mode.el")
    ("JavaScript" . "js.el")
    ("CSS" . "css-mode.el")
    ("C" . "cc-mode.el")
    ("Shell" . "sh-script.el")
    ("Lua" . "lua-mode.el")
    ("Just" . "just-mode.el")
    ("Graphviz" . "graphviz-dot-mode.el")
    ("CMake" . "cmake-mode.el")
    ("Dockerfile" . "dockerfile-mode.el"))
  "Major modes worth native-compiling, as (LABEL . LIBRARY).")

(defconst tuned-home--native-compile-minor-modes
  '(("Evil" . "evil.el")
    ("Evil Collection" . "evil-collection.el")
    ("Evil Surround" . "evil-surround.el")
    ("Evil Escape" . "evil-escape.el")
    ("Evil Nerd Commenter" . "evil-nerd-commenter.el")
    ("Evil Org" . "evil-org.el")
    ("Evil Ex" . "evil-ex.el")
    ("Which-key" . "which-key.el")
    ("Golden Ratio" . "golden-ratio.el")
    ("Winum" . "winum.el")
    ("Avy" . "avy.el")
    ("Ivy" . "ivy.el")
    ("Counsel" . "counsel.el")
    ("Swiper" . "swiper.el")
    ("Cape" . "cape.el")
    ("Yasnippet" . "yasnippet.el")
    ("Denote" . "denote.el")
    ("Org Superstar" . "org-superstar.el")
    ("Org Indent" . "org-indent.el")
    ("Org Appear" . "org-appear.el")
    ("Pyim" . "pyim.el")
    ("Pyim Basedict" . "pyim-basedict.el")
    ("Persistent Scratch" . "persistent-scratch.el")
    ("Posframe" . "posframe.el")
    ("Spacemacs Theme" . "spacemacs-common.el")
    ("Doom Themes" . "doom-themes.el")
    ("Dash" . "dash.el")
    ("Magit Section" . "magit-section.el")
    ("With-Editor" . "with-editor.el")
    ("Async" . "async.el")
    ("Cond-let" . "cond-let.el")
    ("Goto-chg" . "goto-chg.el")
    ("Llama" . "llama.el")
    ("XR" . "xr.el"))
  "Minor modes and packages worth native-compiling, as (LABEL . LIBRARY).")

(defun tuned-home--own-modules ()
  "The (LABEL . LIBRARY) pairs of tuned-emacs's own modules in lisp/.
The generated autoloads file is left out."
  (when (file-directory-p tuned-lisp-dir)
    (mapcar (lambda (file) (cons (file-name-sans-extension file) file))
            (seq-remove (lambda (file) (equal file "tuned-autoloads.el"))
                        (sort (directory-files tuned-lisp-dir nil
                                               "\\`tuned-.*\\.el\\'")
                              #'string<)))))

(defun tuned-home--native-compiled-p (source)
  "Non-nil when SOURCE already has a native-compiled file that is not stale.
The .eln is looked up where Emacs would load it from."
  (let ((eln (ignore-errors (comp-el-to-eln-filename source))))
    (and eln
         (file-exists-p eln)
         (not (file-newer-than-file-p source eln)))))

(defun tuned-home--byte-compiled-p (source)
  "Non-nil when SOURCE already has a .elc that is not older than it."
  (let ((elc (concat source "c")))
    (and (file-exists-p elc)
         (not (file-newer-than-file-p source elc)))))

(defun tuned-home--no-byte-compile-p (source)
  "Non-nil when SOURCE asks not to be byte-compiled.
That is `no-byte-compile: t' in its first line (the -*- cookie) or in its
Local Variables block at the end.  A file that cannot be read says no."
  (and (file-readable-p source)
       (with-temp-buffer
         (insert-file-contents source)
         (goto-char (point-min))
         (or (let ((first (buffer-substring (point-min) (line-end-position))))
               (and (string-match-p "-\\*-.*no-byte-compile:[ \t]*t" first) t))
             (and (re-search-forward "^;; Local Variables:" nil t)
                  (re-search-forward "no-byte-compile:[ \t]*t\\_>" nil t)
                  t)))))

(defun tuned-home--byte-compilable-p (source)
  "Non-nil when SOURCE is an .el whose .elc folder is writable.
Emacs's own libraries are .el.gz in a read-only install folder: they are
listed as comments instead."
  (and (string-suffix-p ".el" source)
       (file-writable-p (concat source "c"))))

(defun tuned-home--compile-text (kind)
  "The text of the selection buffer for compilations of KIND, `native' or `byte'.
Each installed package is one live form, so the user chooses by evaluating
the lines they want (for example with `eval-region').  A package that is
not installed is listed as a comment."
  (let ((profile (format "%S" (file-name-as-directory
                               (expand-file-name user-emacs-directory))))
        (native (eq kind 'native)))
    (cond
     ((and native (not (native-comp-available-p)))
      ";; This emacs doesn't have native-compile support enabled.\n;; Use `tuned-byte-compile-selection' instead.\n")
     (t
      (concat
       (if native
           ";; Evaluate the lines you want (e.g. select them and use eval-region).\n;; Each live line native-compiles that package in a child Emacs, in the background.\n;; A package shown as a comment needs nothing: it is not installed or already\n;; native-compiled.\n"
         ";; Evaluate the lines you want (e.g. select them and use eval-region).\n;; Each live line byte-compiles that package in a child Emacs, in the background.\n;; A package shown as a comment needs nothing: it is not installed, already\n;; compiled, or read-only.\n")
       (tuned-home--compile-section
        kind "Major modes" tuned-home--native-compile-major-modes profile)
       (tuned-home--compile-section
        kind "Minor modes and packages" tuned-home--native-compile-minor-modes profile)
       (tuned-home--compile-section
        kind "tuned-emacs modules" (tuned-home--own-modules) profile))))))

(defun tuned-home--native-compile-text ()
  "The text of the native-compilation selection buffer."
  (tuned-home--compile-text 'native))

(defun tuned-home--compile-section (kind title packages profile)
  "The text for TITLE: one line per package in PACKAGES, for PROFILE, as KIND."
  (concat
   (format "\n;; == %s ==\n" title)
   (mapconcat
    (lambda (package)
      (let* ((label (car package))
             (library (cdr package))
             (source (locate-library library))
             (native (eq kind 'native)))
        (cond
         ((null source)
          (format "\n;; %s: not installed (%s)\n" label library))
         ((tuned-home--no-byte-compile-p source)
          (format "\n;; %s: no-byte-compile, nothing to do\n" label))
         ((and native (tuned-home--native-compiled-p source))
          (format "\n;; %s: already native-compiled, nothing to do\n" label))
         ((and (not native) (not (tuned-home--byte-compilable-p source)))
          (format "\n;; %s: read-only, nothing to do (%s)\n" label source))
         ((and (not native) (tuned-home--byte-compiled-p source))
          (format "\n;; %s: already byte-compiled, nothing to do\n" label))
         (t (format "\n;; %s\n(%s (locate-library %S) nil :profile %s)\n"
                    label
                    (if native "tuned-async-native-compile" "tuned-async-byte-compile")
                    library profile)))))
    packages
    "")))

(defun tuned-native-compile-selection ()
  "Open a Lisp buffer with one native-compile line per important package.
Evaluate the lines you want; nothing is compiled until you do."
  (interactive)
  (tuned-home--open-selection "*Native Compile Selection*" 'native
                              'native-compile "Native Compile"))

(defun tuned-byte-compile-selection ()
  "Open a Lisp buffer with one byte-compile line per important package.
Evaluate the lines you want; each one byte-compiles that package in the
background, as `tuned-native-compile-selection' does.  Works on every Emacs."
  (interactive)
  (tuned-home--open-selection "*Byte Compile Selection*" 'byte
                              'byte-compile "Byte Compile"))

(declare-function tuned-panel-pin "tuned-panel" (buffer role label))
(declare-function tuned-panel-show "tuned-panel" (buffer &optional select))

(defconst tuned-home--text-begin "<<<TUNED-HOME-SELECTION"
  "Marks the start of the selection text in a child's output.")

(defconst tuned-home--text-end "TUNED-HOME-SELECTION>>>"
  "Marks the end of the selection text in a child's output.")

(defun tuned-home--scan-command (kind)
  "The command line of a child Emacs that builds the selection text of KIND.
The child gets this Emacs's load path and profile folder, so it lists the
packages this Emacs sees.  Its text is printed between two markers, so any
message the child prints around it is ignored."
  (append (list (expand-file-name invocation-name invocation-directory) "-Q" "--batch")
          (apply #'append
                 (mapcar (lambda (dir) (list "-L" dir))
                         (seq-filter #'stringp load-path)))
          (list "--eval"
                (format (concat "(progn (setq user-emacs-directory %S)"
                                " (require 'tuned-home)"
                                " (princ (concat %S (tuned-home--compile-text '%s) %S)))")
                        (expand-file-name user-emacs-directory)
                        tuned-home--text-begin kind tuned-home--text-end))))

(defun tuned-home--scan-result (output)
  "Return the selection text between the markers in OUTPUT, or nil."
  (when (string-match (concat (regexp-quote tuned-home--text-begin)
                              "\\(\\(?:.\\|\n\\)*?\\)"
                              (regexp-quote tuned-home--text-end))
                      output)
    (match-string 1 output)))

(defvar-local tuned-home--scanning nil
  "Non-nil while the selection buffer waits for its scan.")

(defvar-local tuned-home--scan-center nil
  "Overlay drawing the scan loader in the middle of the selection buffer.")

(defun tuned-home--draw-scan-center (frame)
  "Draw FRAME in the middle of the selection window while the scan runs.
As the GBlame loader does: an empty body keeps the lines still, and the
loader is a `before-string' on the middle line.  nil removes it."
  (if (not (and frame tuned-home--scanning))
      (when (overlayp tuned-home--scan-center)
        (delete-overlay tuned-home--scan-center)
        (setq tuned-home--scan-center nil))
    (when-let* ((window (get-buffer-window (current-buffer) t)))
      (let* ((text (concat frame "  scanning packages…"))
             (pad (max 0 (/ (- (window-body-width window) (string-width text)) 2)))
             (pos (save-excursion
                    (goto-char (window-start window))
                    (forward-line (/ (window-body-height window) 2))
                    (line-beginning-position))))
        (unless (overlayp tuned-home--scan-center)
          (setq tuned-home--scan-center (make-overlay pos pos)))
        (move-overlay tuned-home--scan-center pos pos)
        (overlay-put tuned-home--scan-center 'before-string
                     (concat (make-string pad ?\s) text))))))

(defun tuned-home--fill-selection (buffer output code)
  "Put the scanned selection text from OUTPUT (exit CODE) into BUFFER.
The mode-line loader that ran during the scan ends here: with an error it
shows the error, as the git buffers do."
  (when (buffer-live-p buffer)
    (with-current-buffer buffer
      (setq tuned-home--scanning nil)
      (tuned-home--draw-scan-center nil)
      (let* ((inhibit-read-only t)
             (text (tuned-home--scan-result output)))
        (erase-buffer)
        (if text
            (insert text)
          (insert (format ";; The scan of the packages failed (exit %s).\n" code))))
      (goto-char (point-min))
      (if (tuned-home--scan-result output)
          (tuned-spinner-mode-line-stop)
        (tuned-spinner-mode-line-stop
         (propertize (format "package scan failed (exit %s)" code) 'face 'error))))))

(defun tuned-home--open-selection (name kind role label)
  "Show the selection buffer NAME with the lines for compilations of KIND.
The packages are scanned in a child Emacs, so the screen does not wait for
them: the buffer says so at first, and its lines arrive when the scan ends.
A new scan replaces an old one still running.  With `tuned-panel-mode' on,
the buffer is a panel tab of ROLE, labelled LABEL, and is selected there;
otherwise it is popped up as before."
  (let ((buffer (get-buffer-create name)))
    (with-current-buffer buffer
      (let ((inhibit-read-only t))
        (erase-buffer)
        (insert "\n"))
      (emacs-lisp-mode)
      (goto-char (point-min))
      ;; The same loader as the git buffers: in the mode line, and in the
      ;; middle of the blank body, on the same clock.
      (setq tuned-home--scanning t)
      (tuned-spinner-mode-line-install)
      (tuned-spinner-mode-line-start "Scanning packages"
                                     :also #'tuned-home--draw-scan-center))
    (tuned-async-run
     :name (format "tuned-home-scan-%s" kind)
     :command (tuned-home--scan-command kind)
     :owner buffer
     :slot (intern (format "scan-%s" kind))
     :on-done (lambda (output code)
                (tuned-home--fill-selection buffer output code)))
    (if (bound-and-true-p tuned-panel-mode)
        (tuned-panel-show (tuned-panel-pin buffer role label) t)
      (pop-to-buffer buffer))))

(defun tuned-home--insert-start-link (action key)
  "Insert the \"To start\" link ACTION, shown as [KEY] on its own line."
  (let ((command (nth 2 action)))
    (fancy-splash-insert
     :face 'variable-pitch
     (concat "\n[" key "] ")
     :link (append (list (nth 1 action)
                         (lambda (_button) (call-interactively command)))
                   (and (nth 3 action) (list (nth 3 action)))))))

(defun tuned-home--insert-tail ()
  "Insert the quick links, the distro links and the startup time."
  (fancy-splash-insert :face '(variable-pitch font-lock-string-face italic)
                       "To start:")
  (dolist (action tuned-home--start-actions)
    (tuned-home--insert-start-link action (nth 0 action)))
  (when (bound-and-true-p tuned-panel-mode)
    (insert "\n")
    (fancy-splash-insert :face '(variable-pitch font-lock-string-face italic)
                         "\nSide Panels:")
    (dolist (line tuned-home-panel-help)
      (pcase-let ((`(,key . ,text) (tuned-home--split-help line)))
        (fancy-splash-insert
         :face 'variable-pitch
         (concat "\n" (if key (concat "[" key "] ") "")
                 text)))))
  (insert "\n")
  (fancy-splash-insert :face '(variable-pitch font-lock-string-face italic)
                       "\nQuick Links:")
  (dolist (action (tuned-home--quick-actions))
    (let ((command (nth 2 action)))
      (fancy-splash-insert
       :face 'variable-pitch
       (concat "\n[" (nth 0 action) "] ")
       :link (list (nth 1 action)
                   (lambda (_button) (funcall command))
                   (nth 3 action)))))
  (insert "\n")
  (fancy-splash-insert :face '(variable-pitch font-lock-string-face italic)
                       "\nStartup Time:")
  (fancy-splash-insert
   :face '(variable-pitch font-lock-comment-face italic)
   (format "\nEmacs started in %.3f seconds\n"
           (float-time (time-subtract (or tuned-ready-time after-init-time)
                                      before-init-time)))))

;; ============================================================
;; The buffer
;; ============================================================

(defvar-keymap tuned-home-mode-map
  :parent special-mode-map
  "TAB" #'forward-button
  "<backtab>" #'backward-button)

(define-derived-mode tuned-home-mode special-mode "Home"
  "The tuned-emacs home screen.
\\<tuned-home-mode-map>Keys 1 to 9 open the listed recent files; the letter
in brackets opens the link beside it.  \\[forward-button] moves to the next
link and \\[revert-buffer] redraws."
  (setq-local revert-buffer-function (lambda (&rest _) (tuned-home--draw)))
  (setq tab-width 22))

;; One named command per digit, not a lambda: a perf trace names the command
;; that a key ran, and "(anonymous command)" says nothing about which key.
(defmacro tuned-home--define-open-recent (digit)
  "Define `tuned-home-open-recent-DIGIT', which opens that listed recent file."
  (let ((name (intern (format "tuned-home-open-recent-%d" digit))))
    `(defun ,name ()
       ,(format "Open the recent file that key %d lists." digit)
       (interactive)
       (when-let* ((file (nth ,(1- digit) tuned-home--files)))
         (find-file file)))))

(tuned-home--define-open-recent 1)
(tuned-home--define-open-recent 2)
(tuned-home--define-open-recent 3)
(tuned-home--define-open-recent 4)
(tuned-home--define-open-recent 5)
(tuned-home--define-open-recent 6)
(tuned-home--define-open-recent 7)
(tuned-home--define-open-recent 8)
(tuned-home--define-open-recent 9)

(defun tuned-home--bind-actions ()
  "Bind the action keys, in Emacs and in Evil's normal and motion states."
  (dolist (action (tuned-home--quick-actions))
    (let ((key (kbd (nth 0 action)))
          (command (nth 2 action)))
      (local-set-key key command)
      (when (fboundp 'evil-local-set-key)
        (dolist (state '(normal motion))
          (evil-local-set-key state key command))))))

(defun tuned-home--bind-start-actions ()
  "Bind the keys of the \"To start\" links, in Emacs and in Evil.
They are bound in Evil's normal and motion states too.  The side-panel keys
are text only, not bound here."
  (dolist (action tuned-home--start-actions)
    (let ((key (kbd (nth 0 action)))
          (command (nth 2 action)))
      (local-set-key key command)
      (when (fboundp 'evil-local-set-key)
        (dolist (state '(normal motion))
          (evil-local-set-key state key command))))))

(defun tuned-home--bind-digits ()
  "Bind 1 to 9 in this buffer, in Emacs and in Evil's normal and motion states."
  (dotimes (n 9)
    (let ((key (number-to-string (1+ n)))
          (command (intern (format "tuned-home-open-recent-%d" (1+ n)))))
      (local-set-key (kbd key) command)
      (when (fboundp 'evil-local-set-key)
        (dolist (state '(normal motion))
          (evil-local-set-key state (kbd key) command)))))
  (when (fboundp 'evil-local-set-key)
    (dolist (state '(normal motion))
      (evil-local-set-key state (kbd "TAB") #'forward-button)
      (evil-local-set-key state (kbd "<backtab>") #'backward-button))))

(defun tuned-home--draw ()
  "Draw the home screen into the current buffer."
  (let ((inhibit-read-only t))
    (erase-buffer)
    (tuned-home--insert-head)
    (tuned-home--insert-recent)
    (insert "\n")
    (tuned-home--insert-tail)
    (set-buffer-modified-p nil)
    ;; Start on the first link, the guide, as Crafted's screen did.
    (goto-char (point-min))
    (ignore-errors (forward-button 1))))

;;;###autoload
(defun tuned-home ()
  "Draw the home screen, show it and return its buffer."
  (interactive)
  (let ((buffer (get-buffer-create tuned-home-buffer-name)))
    (with-current-buffer buffer
      (unless (derived-mode-p 'tuned-home-mode) (tuned-home-mode))
      (setq default-directory command-line-default-directory)
      ;; Draw once the buffer is in a window: centring needs the window width.
      (switch-to-buffer buffer)
      (tuned-home--draw)
      (tuned-home--bind-digits)
      (tuned-home--bind-start-actions)
      (tuned-home--bind-actions))
    buffer))

;; The home screen lists recent files, so recentf must be on before it draws.
;; Its size and cleanup settings are personal, in configs/xueliang-config.el.
(tuned-home--enable-recentf)

(provide 'tuned-home)
;;; tuned-home.el ends here
