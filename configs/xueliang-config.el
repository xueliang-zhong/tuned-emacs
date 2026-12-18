;;; xueliang-config.el --- my settings, in a window and in a terminal -*- lexical-binding: t; -*-

;;; Commentary:

;; One file for both.  `emacs -nw' sets `tuned-term-session' (see init.el and
;; `tuned-term-session-p'): then the distribution is not loaded, what only a
;; window needs is skipped, and the rest loads lazily (the last section).
;; TUNED_TERM=0 starts the full profile in a terminal instead.
;;
;; A terminal start must stay fast: nothing is loaded ahead of its use there,
;; Org included.  tests/tuned-config-parity-tests.el fails when the two differ
;; anywhere not listed there with its reason.

;;; Code:

;; ============================================================
;; Platform, Paths and Appearance
;; ============================================================
(defconst xueliang-mac-p (eq system-type 'darwin))
(defconst xueliang-win-p (eq system-type 'windows-nt))
(defconst xueliang-linux-p (eq system-type 'gnu/linux))
;; The same font weight looks different per platform: `semi-bold' is right on
;; macOS, while Windows needs `medium' to get the same visual weight.
(defconst xueliang-font-weight (if xueliang-win-p 'medium 'medium))
(defconst xueliang-term-p (bound-and-true-p tuned-term-session)
  "Non-nil in the light terminal editor.")
;; The leader keys and their commands.  A terminal loads them after its first
;; screen (`xueliang-term-keys').
(unless xueliang-term-p
  (load (expand-file-name "xueliang-editing"
                          (file-name-directory (or load-file-name buffer-file-name)))
        nil t)
  (load (expand-file-name "xueliang-commands"
                          (file-name-directory (or load-file-name buffer-file-name)))
        nil t))
;; ============================================================
;; Util functions
;; ============================================================

;; Set by config.el; declared here so the byte compiler knows them.
(defvar xueliang-dotfiles-dir)
(defvar xueliang-links-file)
(defvar xueliang-macism)

;; ============================================================
;; macOS: insert # with a key chord
;; ============================================================

;; ============================================================
;; First-use latency - pay one-time costs while idle
;; ============================================================
;; Emacs cannot load packages asynchronously in-process.
;; Idle timers are the safe compromise: they run only when you are not typing.
(defun xueliang-require-silently (feature)
  "Require FEATURE without echo-area or *Messages* output."
  (let ((inhibit-message t) (message-log-max nil)) (ignore-errors (require feature))))

(defun xueliang-idle-require--load (package)
  "Load PACKAGE for `xueliang-idle-require', reporting a failure.
Named, not a lambda, so a profiler or a perf trace shows which package it loads."
  ;; Outside the silent `let' in the helper, so a failure still shows.
  (unless (xueliang-require-silently package)
    (message "xueliang-idle-require: could not load %s" package)))

(defun xueliang-idle-require (package priority)
  "Load PACKAGE once Emacs has been idle for PRIORITY half-seconds.
PRIORITY 0 or below disables the load: no timer is registered, so a
line can be switched off without deleting it."
  ;; Deliberately a plain `when': Emacs treats a zero or negative idle
  ;; delay as "ripe now", the opposite of switching the load off.
  (when (> priority 0)
    (run-with-idle-timer (* 0.5 priority) nil
                         #'xueliang-idle-require--load package)))

(defun xueliang-ime-english ()
  "Switch the macOS input source to the British layout, without waiting.
`macism' needs about 75 ms (it starts a process and asks the system to
switch), and `call-process' put that time between ESC and normal state:
every insert-state exit froze for that long after typing CJK text.  Nothing
depends on the result, so start the process and return."
  (when xueliang-macism
    (make-process :name "xueliang-macism" :noquery t :buffer nil
                  :command (list xueliang-macism "com.apple.keylayout.British"))))

;; ============================================================
;; Input method - pyim behind one key
;; ============================================================
;; pyim runs the input method in Emacs Lisp, so the macOS IME never has to
;; talk to Emacs while a key is being read.  These helpers keep it out of the
;; way where the keys are commands rather than text.
(declare-function evil-insert-state-p "evil")
(declare-function evil-replace-state-p "evil")

(defun xueliang-pyim-english-p ()
  "Non-nil when pyim should pass keys through as English.
CJK input is for typing text: pyim stays out of the minibuffer, out of
isearch, and out of every Evil state except insert and replace."
  (or (minibufferp)
      (bound-and-true-p isearch-mode)
      (and (bound-and-true-p evil-mode)
           (not (or (evil-insert-state-p) (evil-replace-state-p))))))

(defun xueliang-toggle-chinese-input ()
  "Turn pyim on or off and say which one is active (F2).
Turning it on also switches the macOS input source to English: a system
IME left active would consume the keys before pyim sees them."
  (interactive)
  (toggle-input-method)
  (if (equal current-input-method "pyim")
      (progn (xueliang-ime-english)
             (message "中文输入 (pyim)"))
    (message "English")))

(defun xueliang-chinese-input-title ()
  "Frame-title prefix while pyim is the buffer's input method.
The mode line's \"PYIM\" is easy to miss, the frame title is not."
  (if (equal current-input-method "pyim") "(中文拼音) " ""))

(defun xueliang-refresh-frame-title (&rest _)
  "Recompute the frame title, which shows the pyim state.
Runs from `input-method-activate-hook' and `input-method-deactivate-hook';
the title is evaluated at the next redisplay, after the state changed."
  (force-mode-line-update t))

;; ============================================================
;; Dabbrev for CJK and large buffers
;; ============================================================
;; cape supplies the candidate sources for `completion-at-point'.  Crafted's
;; completion module that used to load it is no longer loaded, so require it.
(unless xueliang-term-p (require 'cape nil t))

;; `cape-dabbrev' scans the whole buffer for every candidate list, so the
;; query grows with the file: 20 ms in a 1.2 MB Org file.  In CJK text a
;; "word" has no spaces around it, so the only candidates are whole
;; sentences: useless and slow.  Skip both cases; `M-/' completes on demand.
(defvar xueliang-cape-dabbrev-max-buffer-size 200000
  "Buffers larger than this do not complete from dabbrev automatically.
Above this size the full-buffer scan costs several milliseconds per
query; set it higher only if completion matters more than the lag.")

(declare-function cape-dabbrev "cape")
(declare-function cape-capf-super "cape")
(declare-function cape-file "cape")

(defun xueliang--cjk-word-char-p (char)
  "Non-nil when CHAR is a word character of a CJK script."
  (and char
       (memq (char-syntax char) '(?w ?_))
       (memq (aref char-script-table char)
             '(han kana bopomofo hangul cjk-misc))))

(defun xueliang-cape-dabbrev ()
  "Complete from buffer words, where that is cheap and useful.
Acts like `cape-dabbrev' except after a CJK word, where the candidates
would be whole sentences, and in buffers larger than
`xueliang-cape-dabbrev-max-buffer-size'."
  (unless (or (> (buffer-size) xueliang-cape-dabbrev-max-buffer-size)
              (xueliang--cjk-word-char-p (char-before)))
    (cape-dabbrev)))

;; `emacs-lisp-mode' installs its own buffer-local CAPF, so the global
;; dabbrev entry never runs. Merge it in: symbols typed in this file (even
;; before they are evaluated) now complete too.
(defun xueliang-elisp-completion-setup ()
  "Merge buffer words into Emacs Lisp completion."
  (setq-local completion-at-point-functions
              (list (cape-capf-super #'elisp-completion-at-point
                                     #'xueliang-cape-dabbrev
                                     #'cape-file)
                    t)))

;; ============================================================
;; Eshell Settings - Shell keys like in a terminal
;; ============================================================

(defun xueliang-org-open-at-point ()
  "Open Org links, otherwise keep normal RET behavior." (interactive)
  (if (and (derived-mode-p 'org-mode)
           (eq (org-element-type (org-element-context)) 'link))
      (org-open-at-point)
    (evil-ret)))

;; Links to notes open in a split so the current note stays visible
(defun xueliang-org-open-at-point-split-advice (orig-fn &optional arg)
  "Open Org links with RET in a split, except web URLs and files."
  (let* ((ret-pressed (member (key-description (this-single-command-keys))
                              '("RET" "<return>")))
         (context (and (derived-mode-p 'org-mode) (org-element-context)))
         (linkp (and context (eq (org-element-type context) 'link)))
         (web-linkp (member (and linkp (org-element-property :type context))
                            '("http" "https" "file"))))
    (when (and (null arg) ret-pressed linkp (not web-linkp))
      (select-window (or (ignore-errors (split-window-right)) (split-window-below))))
    (funcall orig-fn arg)))

;; ============================================================
;; Helper functions
;; ============================================================

(declare-function tuned-panel-window "tuned-panel" (&optional side frame))
(declare-function tuned-panel-toggle "tuned-panel" ())
(declare-function tuned-panel-toggle-side "tuned-panel" (side))
(declare-function tuned-panel--role-side "tuned-panel" (role))
(defvar tuned-panel-buffer-mode-map)

(declare-function tuned-panel--buffers "tuned-panel" (&optional side))
(declare-function tuned-panel-show "tuned-panel" (buffer &optional select))

(declare-function tuned-tagbar-toggle "tuned-tagbar" ())

(defun xueliang-sum-numbers-in-region (start end)
  (interactive "r")
  (message "Sum: %s" (apply #'+ (mapcar #'string-to-number
                                        (split-string (buffer-substring start end))))))

(declare-function tuned-scratch-buffer "tuned-scratch-buffer" ())

;; ============================================================
;; org-indent spinner - a single dot after the buffer name while it works
;; ============================================================
;; org-indent initializes a buffer in idle slices (see `org-indent-agent-active-delay'
;; in config.el).  While a buffer is still on its list, a single-dot spinner
;; is its `tuned-modeline-busy' mark, so the work is visible.
;; Spinner animation for the loaders: 'random (a different one each start), 'auto (dot wave), 'dots, 'pacman, 'bounce, 'spin, 'ascii.
(defvar tuned-spinner-style)
(setq tuned-spinner-style 'random)
(defvar org-indent-agentized-buffers)

(defvar org-indent-mode)
(defvar tuned-modeline-busy)

(defun xueliang-org-indent--draw (frame)
  "Make FRAME this buffer's busy mark in the mode line; nil clears it."
  (setq-local tuned-modeline-busy frame)
  (force-mode-line-update))

(defun xueliang-org-indent--around (original buffer delay)
  "Run ORIGINAL on BUFFER for DELAY, with a spinner while org-indent is busy."
  (when (buffer-live-p buffer)
    (with-current-buffer buffer
      ;; With the mode off org-indent indexes nothing, yet keeps the buffer
      ;; on its list: a spinner started then would never stop.
      (when (and org-indent-mode
                 (not (tuned-spinner-running-p nil #'xueliang-org-indent--draw)))
        (tuned-spinner-start #'xueliang-org-indent--draw
                          :frames tuned-spinner-one-dot-frames
                          :interval tuned-spinner-one-dot-interval))))
  (unwind-protect
      (funcall original buffer delay)
    (when (buffer-live-p buffer)
      (with-current-buffer buffer
        (unless (memq buffer org-indent-agentized-buffers)
          (tuned-spinner-stop nil #'xueliang-org-indent--draw))))))

(defun xueliang-org-indent--stop ()
  "Stop the spinner when `org-indent-mode' goes off: no later slice would."
  (unless org-indent-mode
    (tuned-spinner-stop nil #'xueliang-org-indent--draw)))

(defun xueliang-org-indent-spinner-install ()
  "Show a spinner while org-indent initializes a buffer."
  (require 'tuned-spinner)
  (advice-add 'org-indent-initialize-buffer :around #'xueliang-org-indent--around)
  (add-hook 'org-indent-mode-hook #'xueliang-org-indent--stop))

;; ============================================================
;; Big org files skip folding at startup
;; ============================================================
;; `org-startup-folded' 'content folds every heading when a file opens: on a
;; 5 MB file with 12000 headings that is about 340 ms of the open time.  For
;; buffers at least `xueliang-org-big-buffer-size' characters, the fold is
;; skipped for that open.  A #+STARTUP: line in the file still wins.
(defvar org-startup-folded)

(defvar xueliang-org-big-buffer-size (* 1024 1024)
  "Org buffers at least this many characters open unfolded.")

(defun xueliang-org--around-mode (original &rest args)
  "Run ORIGINAL (`org-mode') with folding off when the buffer is big."
  (let ((org-startup-folded
         (if (>= (buffer-size) xueliang-org-big-buffer-size)
             'showeverything
           org-startup-folded)))
    (apply original args)))

(with-eval-after-load 'org
  (advice-add 'org-mode :around #'xueliang-org--around-mode))

;; TAB's normal behaviour, and the Org template check that must
;; win even while the menu is open.
(defvar tuned-completion-tab-fallback)
(defvar tuned-completion-tab-before)
(setq tuned-completion-tab-fallback #'xueliang-tab-indent
      tuned-completion-tab-before #'xueliang-org-tempo-expand)

;; Symbols and icons the main font lacks.  Without a font named for them
;; macOS searches every installed font the first time one appears, about
;; 300 ms: the window number ❶ does it on the first split of a session, an
;; icon on the first eshell.  Naming fonts for some characters only moves the
;; search to the next one, so whole blocks are mapped, each to the fonts that
;; cover it, tried in turn.
(defvar xueliang-mac-symbol-fonts
  '(((#x2000 . #x2bff)                  ; punctuation, arrows, maths, shapes
     "Apple Symbols" "Zapf Dingbats" "Apple Braille" "Menlo" "STIX Two Math"
     "Arial Unicode MS")
    ((#x1d400 . #x1d7ff) "STIX Two Math")        ; 𝑥
    ((#xe000 . #xf8ff) "Symbols Nerd Font Mono")) ; icons, when installed
  "Entries (RANGE FAMILY...): the macOS fonts for the characters in RANGE.")

(unless xueliang-term-p
  ;; First installed font wins, so the same file works on macOS, Windows, Linux.
  ;; Every text face uses it: `fixed-pitch', `fixed-pitch-serif' and
  ;; `variable-pitch' carry families of their own ("Monospace", "Sans Serif"),
  ;; so the home buffer, Info and prose would otherwise use other fonts.
  ;; Only `default' gets the height; the others inherit it, so text scaling
  ;; still applies to them all.
  (when (display-graphic-p)
    (when-let* ((font (seq-find (lambda (f) (find-font (font-spec :name f)))
                                '("JetBrains Mono" "Menlo" "Consolas" "DejaVu Sans Mono"))))
      (dolist (face '(default fixed-pitch fixed-pitch-serif variable-pitch))
        (set-face-attribute face nil :family font :weight xueliang-font-weight))
      (set-face-attribute 'default nil
                          :height (if xueliang-win-p 110 180)))
    (setq-default line-spacing 0.06)
    ;; Direct CJK and symbol fallback on MacOS: avoids a slow full
    ;; system-font scan when drawing at the first time
    (when xueliang-mac-p
      (set-fontset-font t 'han (font-spec :family "PingFang SC"))
      (set-fontset-font t 'cjk-misc (font-spec :family "PingFang SC"))
      (set-fontset-font t '(#x4dc0 . #x4dff) (font-spec :family "Apple Symbols"))
      (pcase-dolist (`(,range . ,families) xueliang-mac-symbol-fonts)
        ;; The first replaces Emacs's own choices for the block, which end in
        ;; the search of every font; the others follow it.
        (let ((add nil))
          (dolist (family families)
            (when (find-font (font-spec :family family))
              (set-fontset-font t range (font-spec :family family) nil add)
              (setq add 'append))))))
    (set-frame-parameter nil 'fullscreen 'maximized))

  (add-to-list 'default-frame-alist '(fullscreen . maximized)) ; new frames too

  ;; Bold text is too heavy here: every face a theme makes bold (keywords,
  ;; the `bold' face, Org markup) is drawn at `xueliang-font-weight' instead.
  ;; Themes set faces again whenever they are enabled, so the change runs on
  ;; `enable-theme-functions' as well as now.
  (defun xueliang-faces-medium-weight (&rest _)
    "Draw every face heavier than medium at `xueliang-font-weight'."
    (dolist (face (face-list))
      (when (memq (face-attribute face :weight nil t)
                  '(semi-bold bold extra-bold ultra-bold))
        (set-face-attribute face nil :weight xueliang-font-weight))))
  (add-hook 'enable-theme-functions #'xueliang-faces-medium-weight)
  (xueliang-faces-medium-weight))

(unless xueliang-term-p
  ;; Themes:
  ;; The `spacemacs-theme` passes :background nil unless this is
  ;; non-nil, which Emacs 31 warns about. Load with highlights on, then
  ;; clear them below.
  (setq spacemacs-theme-org-highlight t)

  ;; Themes per platform: Windows starts from a light theme, macOS and Linux
  ;; from a dark one.  Each list is a fallback chain, so a missing theme falls
  ;; through to the next.
  (when xueliang-win-p
    (or (ignore-errors (load-theme 'doom-acario-light t))
        (ignore-errors (load-theme 'doom-moonlight t))
        (ignore-errors (load-theme 'spacemacs-dark t))
        (ignore-errors (load-theme 'doom-tokyo-night t))))

  (when xueliang-mac-p
    (or (ignore-errors (load-theme 'doom-moonlight t))
        (ignore-errors (load-theme 'spacemacs-dark t))
        (ignore-errors (load-theme 'doom-dark+ t))
        (ignore-errors (load-theme 'doom-tokyo-night t))))

  (when xueliang-linux-p
    (or (ignore-errors (load-theme 'doom-tokyo-night t))
        (ignore-errors (load-theme 'doom-moonlight t))
        (ignore-errors (load-theme 'doom-dark+ t))
        (ignore-errors (load-theme 'spacemacs-dark t))))

  ;; Remove the muddy background strip behind comments in `spacemacs-dark'
  (set-face-attribute 'font-lock-comment-face nil :background 'unspecified)
  ;; The theme also passes nil for these two; Emacs 31 warns about nil values.
  (set-face-attribute 'trailing-whitespace nil :foreground 'unspecified :background 'unspecified)
  (set-face-attribute 'which-key-separator-face nil :background 'unspecified)

  ;; Priority Suggestions: 1 = high, 2 = medium, 3 = low
  (xueliang-idle-require 'org      0.5)   ; org-mode and its library, before the first .org file
  (xueliang-idle-require 'evil-org 0.5)

  ;; Garbage collection: keep the allocation budget high while working and
  ;; collect when Emacs loses the focus.  tuned-early.el sets 128 MiB after
  ;; startup; raise it here so a burst of typing does not collect in the
  ;; middle of a redisplay.
  ;;
  ;; The collection takes about 100 ms and costs the same whenever it runs: the
  ;; time follows the live data, not the garbage, so a smaller budget would
  ;; only repeat it.  It used to run from an idle timer, a second after the
  ;; last key, and a key pressed during it waited for the whole pause, at a
  ;; moment nobody could predict.  Now it runs when no frame has the focus:
  ;; the user is in another application and nothing can wait for it.  It runs
  ;; only when enough was allocated since the last collection to be worth it.
  ;; Idle Emacs allocates almost nothing, so it does not collect.
  (defconst xueliang-gc-cons-threshold (* 256 1024 1024)
    "Allocation budget while working, in bytes.")

  (defconst xueliang-gc-idle-min-allocated (* 32 1024 1024)
    "Bytes allocated since the last collection before a focus-loss one runs.")

  (defun xueliang-gc-allocated ()
    "Return an estimate of the bytes allocated since Emacs started.
  `memory-use-counts' counts objects; each is weighted by its size."
    (pcase-let ((`(,conses ,floats ,vector-cells ,symbols ,string-chars
                   ,intervals ,strings)
                 (memory-use-counts)))
      (+ (* 16 conses) (* 16 floats) (* 8 vector-cells) (* 48 symbols)
         string-chars (* 56 intervals) (* 32 strings))))

  (defvar xueliang-gc-allocated-at-last (xueliang-gc-allocated)
    "`xueliang-gc-allocated' when the last collection finished.")

  (defun xueliang-gc-note-collection ()
    "Remember how much was allocated when the last collection finished."
    (setq xueliang-gc-allocated-at-last (xueliang-gc-allocated)))

  (defun xueliang-gc-raise-threshold ()
    "Raise the allocation budget after startup."
    (setq gc-cons-threshold xueliang-gc-cons-threshold))

  (defun xueliang-gc-collect-when-unfocused ()
    "Collect garbage when no frame has the focus, if there is enough of it.
  A collection in the minibuffer is skipped: the next focus loss does it."
    (when (and (not (seq-some #'frame-focus-state (frame-list)))
               (not (active-minibuffer-window))
               (> (- (xueliang-gc-allocated) xueliang-gc-allocated-at-last)
                  xueliang-gc-idle-min-allocated))
      (garbage-collect)))

  (add-hook 'post-gc-hook #'xueliang-gc-note-collection)
  ;; Append: tuned-early.el also sets the threshold from `emacs-startup-hook',
  ;; and `add-hook' puts a new function at the front, so ours must come after.
  (add-hook 'emacs-startup-hook #'xueliang-gc-raise-threshold t)
  ;; Keep a per-file record of every start slower than this, not only of the
  ;; 3 s ones: ~/.emacs.d/startup-slow.log, overwritten by the next slow start.
  (defvar tuned-slow-start-seconds)
  (setq tuned-slow-start-seconds 1.2)
  (add-function :after after-focus-change-function #'xueliang-gc-collect-when-unfocused))

;; ============================================================
;; Global Settings
;; ============================================================
(setq initial-major-mode 'text-mode         ; *scratch* is notes
      initial-scratch-message nil)          ; *scratch* starts empty, no boilerplate

;; No beeps: C-g, reaching a buffer edge and similar errors stay silent
(setq ring-bell-function #'ignore
      visible-bell nil)

;; Recent files: keep a long history and never prune it silently
(setq recentf-max-saved-items 1000
      recentf-max-menu-items 50
      recentf-auto-cleanup 'never)

;; Backups: numbered copies in one folder instead of foo~ next to every file
(setq backup-directory-alist `(("." . ,(expand-file-name "backups" user-emacs-directory)))
      backup-by-copying t
      version-control t
      delete-old-versions t
      kept-new-versions 6
      kept-old-versions 2)

;; Performance: read more from subprocesses (git, rg, LSP) per chunk
(setq read-process-output-max (* 1024 1024))

;; Performance: while keys are waiting, skip font-lock so typing stays
;; responsive in big or complex buffers (Prelude does the same)
(setq redisplay-skip-fontification-on-input t)

;; ffap must not ping a host name under point to check it exists: that
;; causes network lookups and freezes.  `reject' keeps only known files/URLs.
(setq ffap-machine-p-known 'reject)

;; Better help and discoverability: which-key pops up fast, keys in order
(setq which-key-idle-delay 0.3
      which-key-sort-order 'which-key-key-order
      which-key-sort-uppercase-first nil
      which-key-add-column-padding 1)

;; Small defaults from Crafted's newcomers settings, kept here so they are
;; visible and easy to revert.  Column number in the mode line and the compact
;; mode line come from `crafted-defaults-config'; imenu rescans on every call;
;; compile output scrolls to the first error.
(setq mode-line-compact 'long
      imenu-auto-rescan t
      compilation-scroll-output 'first-error)

;; Performance: Disable bidirectional text for speed
;; Fewer layout passes: a window is sized in pixels in one pass instead of whole
;; columns and rows in several, and the frame keeps its size when a font, menu
;; bar or tool bar changes.  The font caches are not compacted at each
;; collection; with CJK text they are large, and compacting them is slow.
(setq window-resize-pixelwise t
      frame-resize-pixelwise t
      frame-inhibit-implied-resize t
      inhibit-compacting-font-caches t)

(setq-default bidi-display-reordering nil
              bidi-paragraph-direction 'left-to-right
              scroll-margin 0)

;; Keep indentation and tab behaviour consistent
(setq-default indent-tabs-mode nil
              tab-width 2
              standard-indent 2)

;; Split side by side only on wide frames; works better for org-timestamp
(setq-default split-width-threshold 160)

(unless xueliang-term-p (recentf-mode 1)) ; a terminal turns it on when idle
(global-hl-line-mode -1)                ; no current-line highlight

;; ============================================================
;; Evil Mode Settings
;; ============================================================
;; IME: back to the English layout when leaving insert state (macOS + macism)
(defvar xueliang-macism (or (executable-find "macism")
                      (car (file-expand-wildcards "~/.local/bin/macism"))))

(with-eval-after-load 'evil
  (unless xueliang-term-p (xueliang-editing-setup))
  (setq evil-flash-delay 0.15)
  (when xueliang-macism (add-hook 'evil-insert-state-exit-hook #'xueliang-ime-english)))

;; ============================================================
;; Ivy Stack - minibuffer completion (tuned-ivy does the setup)
;; ============================================================
;; ivy lists, counsel commands, swiper search: see lisp/tuned-ivy.el.  The
;; additions to it are here.
(unless xueliang-term-p (require 'ivy))   ; `SPC r l': `ivy-resume' reopens the last list

;; ============================================================
;; Completion in buffers - cape sources, no popup
;; ============================================================
(unless xueliang-term-p
  ;; Corfu is not installed (`tuned-crafted-select-packages' drops it); the
  ;; generic entry point is `completion-at-point' (C-M-i).  Crafted points
  ;; `completion-in-region-function' at ivy (tuned-ivy), so the candidates appear
  ;; in an ivy list, as M-x does.  File names (C-x C-f) and whole lines (C-x C-l)
  ;; have their own keys in Evil insert state; both are minibuffer lists too.

  ;; Buffers match by prefix (completion-styles `basic'): a style that matches
  ;; every candidate cost three times as much on the hundreds a backend hands
  ;; over per query (20 ms against 6 ms).  The minibuffer uses orderless's
  ;; matching, through ivy (`tuned-ivy').
  (setq completion-styles '(basic))

  ;; Text modes (org, markdown, text) put `ispell-completion-at-point' in
  ;; `completion-at-point-functions'.  Each query starts a spell checker
  ;; (about 230 ms here), so C-M-i in notes stalled.  Take it out of
  ;; completion; `ispell-complete-word' still works on demand.
  (add-hook 'text-mode-hook
            (lambda ()
              (remove-hook 'completion-at-point-functions
                           #'ispell-completion-at-point t)))

  ;; `cape-dabbrev' scans every buffer with the same major mode for candidates
  ;; by default.  Cape's own docstring recommends against that for completion;
  ;; it is a major source of input lag, especially on Windows.  Complete from
  ;; the current buffer only.
  (setq cape-dabbrev-buffer-function #'current-buffer)

  ;; Crafted adds cape-dabbrev and cape-file with `add-to-list', which changes
  ;; the buffer current at load time: *scratch* (lisp-interaction-mode has its
  ;; own local value), not the global default.  Add them globally here.
  ;; `xueliang-cape-dabbrev' skips CJK words (where dabbrev's candidates are
  ;; whole sentences) and very large buffers (where the scan is slow), so it
  ;; replaces Crafted's plain `cape-dabbrev'.
  (remove-hook 'completion-at-point-functions #'cape-dabbrev)
  (add-hook 'completion-at-point-functions #'xueliang-cape-dabbrev t)
  (add-hook 'completion-at-point-functions #'cape-file t)

  ;; Vim-like word completion: C-n/C-p insert and cycle through buffer words,
  ;; and a small menu shows the candidates.  The prefix style below opens the
  ;; menu by itself after a typing pause, once the word is 2 characters long;
  ;; TAB, C-n and C-p still accept and cycle.  This does not use a CAPF popup.
  ;; See lisp/tuned-completion.el.
  (setopt tuned-completion-style 'prefix)
  (setopt tuned-completion-auto-prefix 2)
  (tuned-completion-mode 1)

  (add-hook 'emacs-lisp-mode-hook #'xueliang-elisp-completion-setup))

;; ============================================================
;; Input method - pyim, in Lisp instead of the macOS IME
;; ============================================================
(unless xueliang-term-p
  ;; The macOS input method handles each key inside Emacs's C key handler,
  ;; synchronously; the first key after switching languages waited for it
  ;; (about 200 ms, and a Lisp trace cannot see the wait).  pyim runs the
  ;; input method in Lisp: no system round trip, and the tracer sees every
  ;; step.  Its stock dictionary is small (about 100,000 words, from
  ;; libpinyin), so candidates are plainer than Apple's; a larger dictionary
  ;; or the Rime backend can be added later.  Keep the macOS input source on
  ;; English (see `xueliang-ime-english'): an active system IME would consume
  ;; the keys before pyim ever sees them.
  (require 'pyim-basedict nil t)           ; registers the dictionary, lazily
  (when (featurep 'pyim-basedict) (pyim-basedict-enable))
  ;; A second, bigger word list (THUOCL, fetched from Git by init.el): the small
  ;; dictionary ranks 进天/术入发/北经大学 where this one gives 今天/输入法/北京大学.
  ;; Without it pyim still works; the require below is then just nil.
  (when (require 'pyim-tsinghua-dict nil t)
    (pyim-tsinghua-dict-enable))
  ;; The first activation reads the basic dictionary (about 220 ms).  Do that
  ;; once while idle, so the first F2 is quick; the input method is switched
  ;; straight back off, and only when nothing is in use.
  (run-with-idle-timer 3 nil
                       (lambda ()
                         (when (and (require 'pyim nil t) (not current-input-method))
                           (activate-input-method "pyim")
                           (deactivate-input-method))))
  (setq default-input-method "pyim"
        pyim-default-scheme 'quanpin
        pyim-page-length 9
        ;; candidate popup at point in a child frame; the minibuffer if missing
        pyim-page-tooltip '(posframe minibuffer)
        ;; searching the buffer for words stalls on large Org files
        pyim-candidates-search-buffer-p nil)
  ;; F2 turns it on and off (C-\ works too, it is Emacs's own binding).
  ;; `xueliang-pyim-english-p' passes keys through in the minibuffer, in
  ;; isearch and in Evil normal/visual state, so commands stay commands.
  (setq-default pyim-english-input-switch-functions
                '(xueliang-pyim-english-p))

  ;; The mode line's "PYIM" is small; put the state in the frame title too.
  ;; Crafted sets `frame-title-format' to "%b", so keep the buffer name and
  ;; prefix a marker while pyim is active.  The title is re-evaluated on
  ;; redisplay; these hooks ask for one when the input method changes.
  (setq frame-title-format
        '((:eval (xueliang-chinese-input-title)) "%b"))
  (add-hook 'input-method-activate-hook #'xueliang-refresh-frame-title)
  (add-hook 'input-method-deactivate-hook #'xueliang-refresh-frame-title))

;; ============================================================
;; Snippets - SPC i s, like the Spacemacs auto-completion layer
;; ============================================================
;; yasnippet loads on first use, so it costs nothing at startup.  Turning
;; on `yas-minor-mode' loads the snippets for the current mode; the
;; completing prompt displays them in Vertico.
(setq yas-prompt-functions '(yas-completing-prompt))

;; ============================================================
;; Dired Settings
;; ============================================================
(unless xueliang-term-p (xueliang-dired-setup))

;; ============================================================
;; Org Mode Settings - Enhanced appearance
;; ============================================================
;; Set once when org loads (not on every org buffer); only buffer-local
;; work happens in `xueliang-org-setup'
(with-eval-after-load 'org
  (setq org-superstar-headline-bullets-list '("◉" "●" "○" "◆" "●" "○" "◆")
        ;; changes +/- symbols in item lists
        org-superstar-item-bullet-alist '((?* . ?•) (?+ . ?➜) (?- . ?✓))
        org-ellipsis " ▶"
        org-log-done nil
        org-hide-emphasis-markers nil   ; Crafted hides *bold* markers; show them
        org-todo-keywords '((sequence "FOCUS(f)" "TODO(t)" "STORY(s)" "PROG(p)" "|" "DONE(d)"))
        org-startup-folded 'content
        org-cycle-separator-lines 2
        org-src-fontify-natively t
        org-src-tab-acts-natively t
        org-pretty-entities nil
        org-confirm-babel-evaluate nil  ; run shell blocks without asking
        ;; SVG links open in the system viewer, everything else in Emacs
        org-file-apps '(("\\.svg\\'" . default) (auto-mode . emacs)
                        (directory . emacs) (remote . emacs)))
  ;; keep Org's load light, but bring back its structure templates:
  ;; `org-tempo' makes `<s' + TAB expand to a src block, as before.
  (setq org-modules nil)
  (require 'org-tempo)
  (when xueliang-term-p (tuned-load-module 'tuned-org-babel-async))

  ;; org-babel improvements
  (org-babel-do-load-languages 'org-babel-load-languages '((shell . t)))
  ;; shell blocks run in the background unless a block says `:async no'
  (setq org-babel-default-header-args:bash '((:async . "yes"))
        org-babel-default-header-args:sh   '((:async . "yes")))
  ;; better org-mode CMD key behaviour on MacOS
  (define-keymap :keymap org-mode-map
    "s-<right>"  #'org-metaright
    "s-<left>"   #'org-metaleft
    "s-<return>" #'org-meta-return)
  ;; RET on a link follows it; anywhere else it is a normal RET
  ;; A file named on the command line of a terminal comes before Evil.
  (with-eval-after-load 'evil
    (evil-define-key* 'normal org-mode-map
      (kbd "<return>") #'org-open-at-point
      (kbd "RET")      #'org-open-at-point))
  ;; Face settings: headings same size and weight as body text
  (dolist (face '(org-level-1 org-level-2 org-level-3 org-level-4 org-level-5
                  org-level-6 org-link org-table))
    (set-face-attribute face nil :bold nil :height 1.0 :weight xueliang-font-weight))
  ;; `spacemacs-theme-org-highlight' is enabled only to avoid nil face specs;
  ;; keep headings without the theme's background highlight.
  (dolist (face '(org-level-1 org-level-2 org-level-3 org-level-4))
    (set-face-attribute face nil :background 'unspecified))
  (advice-add 'org-open-at-point :around #'xueliang-org-open-at-point-split-advice))

;; org-indent keeps the indentation of every line up to date in idle time.  Its
;; default slice is up to 2 s, which freezes Emacs for that long on a large file
;; (1.4 s on a 2 MB file).  A 0.1 s slice does the same work in short pieces.
(with-eval-after-load 'org-indent
  (setq org-indent-agent-active-delay '(0 0 60000)))

;; tuned-org-indent replaces org-indent's per-line pass (about 6x faster on a 2 MB file,
;; same text properties) and indents the windows first.
(with-eval-after-load 'org-indent
  (require 'tuned-org-indent)
  (tuned-org-indent-mode 1))

;; The single-dot spinner that shows org-indent working: see the Util functions in this file.
(with-eval-after-load 'org-indent (xueliang-org-indent-spinner-install))

(defun xueliang-org-setup ()
  "Indent, bullets and Evil's Org keys, those that are there yet."
  (org-indent-mode 1)
  (when (fboundp 'org-superstar-mode) (org-superstar-mode 1))
  (when (fboundp 'evil-org-mode) (evil-org-mode 1)))
(add-hook 'org-mode-hook #'xueliang-org-setup)

;; ============================================================
;; Git settings - Improve magit experience
;; ============================================================
(setq magit-display-buffer-function #'display-buffer
      magit-diff-refine-hunk t)         ; refine only the current hunk

;; Vim-style navigation in Magit: h,j,k,l stay for moving around
(with-eval-after-load 'magit
  (define-keymap :keymap magit-mode-map
    "h" #'evil-backward-char
    "j" #'magit-next-line
    "k" #'magit-previous-line
    "l" #'evil-forward-char))

(declare-function tuned-panel--role "tuned-panel" (buffer))
(defvar tuned-panel--opening-tool)

;; ============================================================
;; Persistent scratch - like Doom's scratch notes
;; ============================================================
;; `persistent-scratch' restores *scratch* at startup and saves it when
;; Emacs is idle and on exit, so notes survive restarts.  C-x C-s in
;; scratch saves it immediately instead of asking for a file name.
(defvar persistent-scratch-save-file)
(defvar persistent-scratch-autosave-interval)
(setq persistent-scratch-save-file
      (expand-file-name "persistent-scratch.eld" user-emacs-directory)
      persistent-scratch-autosave-interval '(idle . 30))

(defun xueliang-persistent-scratch-drop-empty-modes ()
  "Forget the major mode saved for an empty scratch buffer.
`persistent-scratch-restore' calls the saved mode even when the buffer is
empty.  A *scratch* saved as `org-mode' therefore loads all of Org during
startup: about 120 ms for a buffer with no text.  Drop an autoloaded mode
from every saved empty buffer; a buffer with text keeps its mode, and a
built-in mode such as `text-mode' costs nothing and is kept."
  (when (and persistent-scratch-save-file
             (file-readable-p persistent-scratch-save-file))
    (condition-case nil
        (let ((data (with-temp-buffer
                      (insert-file-contents persistent-scratch-save-file)
                      (read (current-buffer))))
              (changed nil))
          (dolist (buffer data)
            (when (and (vectorp buffer) (>= (length buffer) 4)
                       (equal (aref buffer 1) "")
                       (let ((mode (aref buffer 3)))
                         (and (symbolp mode) (fboundp mode)
                              (autoloadp (symbol-function mode)))))
              (aset buffer 3 nil)
              (setq changed t)))
          (when changed
            (with-temp-file persistent-scratch-save-file
              (let ((print-length nil) (print-level nil))
                (prin1 data (current-buffer))))))
      (error nil))))

;; Only interactive sessions read/write the save file: `just emacs-test'
;; and other batch runs must not overwrite the real scratch notes.
(unless (or noninteractive xueliang-term-p)
  (require 'persistent-scratch)
  (xueliang-persistent-scratch-drop-empty-modes)
  (persistent-scratch-setup-default)
  (with-current-buffer (get-scratch-buffer-create)
    (persistent-scratch-mode 1)))

(defun xueliang-replace-tab-trailing-spaces () (interactive)
  (untabify (point-min) (point-max)) (delete-trailing-whitespace))
(defun xueliang-dired-jump () (interactive)
  (tuned-dired default-directory) (dired-hide-details-mode -1) (hl-line-mode 1))

(defun xueliang-daily-websites ()
  "Run the `daily-websites' recipe, asynchronously."
  (interactive)
  (xueliang-just-run "daily-websites"))

;; Some useful alias
(defalias 'xueliang-what-face  #'describe-face)
(defalias 'xueliang-cap-region #'capitalize-region)
(defalias 'xueliang-org-sort   #'org-sort)

;; ============================================================
;; Function keys - match Vim, plus F2 for the input method
;; ============================================================
(unless xueliang-term-p
  (keymap-global-set "<f2>" #'xueliang-toggle-chinese-input) ; pyim on/off, see above
  (xueliang-function-keys-setup))

;; Tools in panels, as in an IDE: Dired (F6) and the tagbar (F7) on the left,
;; quickfix and eshell (F5) at the bottom, the Git status (F8) and the rest on
;; the right, each panel with a tab per buffer.  C-<tab> or gt switches tabs, SPC .
;; hides and shows the panels, SPC o h/j/l one of them.  See lisp/tuned-panel.el.
(when (and (not xueliang-term-p) (fboundp 'tuned-panel-mode))
  (tuned-panel-mode 1))
;; The + on the panel's tab line lists these, with the keys bound to them:
;; my own commands, so it shows F6, F5 and SPC ' rather than the defaults.
(setq tuned-panel-tools
      '((dired "Dired" xueliang-dired-sidebar)
        (git-status "Git status" xueliang-git-status-window)
        (tagbar "Tags" xueliang-tagbar)
        (eshell "Shell" xueliang-eshell-popup)
        (scratch "Scratch" xueliang-open-scratch-buffer-window)
        (jobs "Jobs" tuned-jobs)
        (doctor "Doctor" tuned-doctor)
        (byte-compile "Byte Compile" tuned-byte-compile-selection)
        (native-compile "Native Compile" tuned-native-compile-selection)))

;; ============================================================
;; Leader keys on top of the Spacemacs defaults
;; ============================================================

(unless xueliang-term-p (xueliang-leader-setup))

;; ============================================================
;; Opening files without waiting for git
;; ============================================================
;; `vc-refresh-state' is on `find-file-hook'.  It asks git for the file's state
;; and waits for the answer: about 33 ms on every file opened, even when run
;; from an idle timer, where a key typed meanwhile waits for it.  Nothing here
;; needs that answer: the mode line reads the branch from .git/HEAD itself, and
;; the C-x v commands ask git when they are used.  What would be lost is
;; following a symbolic link into a repository (`vc-follow-symlinks'), which
;; `vc-refresh-state' does, so it still runs for links, once Emacs is idle.
(defvar xueliang-vc-idle-delay 0
  "Seconds of idle time before a newly opened link's VC state is refreshed.")

(defun xueliang-vc-refresh-when-idle ()
  "Refresh VC once Emacs is idle, when the file visited is a symbolic link."
  (when (and buffer-file-name (file-symlink-p buffer-file-name))
    (let ((buffer (current-buffer)))
      (run-with-idle-timer
       xueliang-vc-idle-delay nil
       (lambda ()
         (when (buffer-live-p buffer)
           (with-current-buffer buffer (vc-refresh-state))))))))

;; vc-hooks puts `vc-refresh-state' on the hook when it loads, so the change
;; waits for it.  A terminal has its own, in the last section.
(unless xueliang-term-p
  (with-eval-after-load 'vc-hooks
    (remove-hook 'find-file-hook #'vc-refresh-state)
    (add-hook 'find-file-hook #'xueliang-vc-refresh-when-idle)))

;; ============================================================
;; The terminal editor: emacs -nw
;; ============================================================
;; A light code editor with Evil, and the tuned Git status and Dired: no
;; Crafted, no package activation, no eshell or Org ahead of use.  Only what
;; the first screen needs loads before it: the theme, the file and the mode
;; line.  Evil loads right after that screen is drawn, keys typed meanwhile
;; wait in the input queue.  The rest loads on first use.
(defvar recentf-max-saved-items)
(defvar recentf-auto-cleanup)
(defvar evil-want-keybinding)
(defvar evil-want-integration)
(defvar evil-respect-visual-line-mode)
(defvar evil-want-C-i-jump)
(defvar evil-want-Y-yank-to-eol)
(defvar evil-undo-system)
(defvar evil-intercept-esc)
(defvar ivy-minibuffer-map)
(defvar evil-insert-state-map)
(defvar xterm-extra-capabilities)
(declare-function evil-mode "evil")
(declare-function evil-global-set-key "evil-core")
(declare-function evil-select-search-module "evil-search")
(declare-function evil-define-key* "evil-core")
(declare-function evil-ex-define-cmd "evil-ex")
(declare-function tuned-windows-mode "tuned-windows")

;; Point places and recent files are shared with the full profile.  The first
;; file needs `save-place' at once; `recentf' costs more and waits until idle.
(defun xueliang-term-remember-places ()
  "Turn on `save-place-mode' and `recentf-mode' for the first file."
  (remove-hook 'find-file-hook #'xueliang-term-remember-places)
  (save-place-mode 1)
  (save-place-find-file-hook)
  (run-with-idle-timer 0.5 nil #'xueliang-term-recentf))
(declare-function save-place-find-file-hook "saveplace")

(defun xueliang-term-recentf ()
  "Turn on `recentf-mode', with the files already open."
  (setq recentf-max-saved-items 1000
        recentf-auto-cleanup 'never)
  (let ((inhibit-message t))
    (recentf-mode 1))
  (dolist (buffer (reverse (buffer-list)))
    (when-let* ((file (buffer-file-name buffer)))
      (recentf-add-file file))))
(declare-function recentf-add-file "recentf")
;; Asking git for a file's state costs about 37 ms: do it once idle.
(defun xueliang-term-vc-when-idle ()
  "Refresh this buffer's VC state after a moment of idle time."
  (let ((buffer (current-buffer)))
    (run-with-idle-timer
     0.3 nil (lambda ()
               (when (buffer-live-p buffer)
                 (with-current-buffer buffer (vc-refresh-state)))))))
;; ============================================================
;; Packages: only their directories, no activation
;; ============================================================
(defun xueliang-term-add-packages (directory names)
  "Add the newest version of each of NAMES in DIRECTORY to `load-path'."
  (when (file-directory-p directory)
    (let ((installed (directory-files directory nil "-[0-9][0-9.]*\\'")))
      (dolist (name names)
        (let ((regexp (concat "\\`" (regexp-quote name) "-[0-9]"))
              found)
          (dolist (entry installed)
            (when (string-match-p regexp entry)
              (setq found entry)))
          (when found
            (add-to-list 'load-path (expand-file-name found directory))))))))

(defconst xueliang-term-key-packages
  '("evil" "goto-chg" "evil-surround" "evil-escape" "evil-nerd-commenter"
    "ivy" "swiper" "counsel" "orderless" "avy" "winum" "golden-ratio"
    "yasnippet" "yasnippet-snippets" "spacemacs-theme"
    "evil-collection" "magit" "magit-section" "dash" "transient" "with-editor" "llama"
    "cond-let" "compat" "cape" "org-superstar" "evil-org")
  "The packages the keys call, activated after the first screen.")

;; Magit's autoloads turn on `magit-auto-revert-mode', which loads all of
;; Magit (200 ms) before the first key is read.  `global-auto-revert-mode',
;; on once idle, does its work.
(defvar magit-auto-revert-mode nil)

(defun xueliang-term-activate-packages ()
  "Add `xueliang-term-key-packages' to `load-path' and read their autoloads."
  (xueliang-term-add-packages package-user-dir xueliang-term-key-packages)
  (dolist (directory load-path)
    (when (string-prefix-p package-user-dir directory)
      (let ((name (replace-regexp-in-string
                   "-[0-9][0-9.]*\\'" "" (file-name-nondirectory directory))))
        (when (member name xueliang-term-key-packages)
          (load (expand-file-name (concat name "-autoloads") directory)
                t t))))))

;; ============================================================
;; Minibuffer: ivy, loaded once idle or by the first command that needs it
;; ============================================================
(defconst xueliang-term-ivy-remaps
  '((ivy-switch-buffer . xueliang-term-switch-buffer)
    (find-file . xueliang-term-find-file)
    (counsel-recentf . xueliang-term-recent)
    (project-find-file . xueliang-term-project-file)
    (execute-extended-command . xueliang-term-M-x)
    (swiper . xueliang-term-swiper))
  "Commands whose keys load ivy first, while it is not loaded.")

(defun xueliang-term-ivy ()
  "Load `tuned-ivy' if its packages are installed."
  (unless (featurep 'tuned-ivy)
    (with-demoted-errors "tuned-ivy: %S"
      (require 'tuned-ivy)
      (pcase-dolist (`(,command . ,_) xueliang-term-ivy-remaps)
        (keymap-global-unset (format "<remap> <%s>" command) t)))))

(defmacro xueliang-term-defcommand (name command fallback)
  "Define NAME to run the ivy COMMAND, or FALLBACK when ivy is missing."
  `(defun ,name ()
     ,(format "Run `%s', loading ivy first." command)
     (interactive)
     (xueliang-term-ivy)
     (call-interactively (if (fboundp ',command) #',command #',fallback))))

(xueliang-term-defcommand xueliang-term-switch-buffer
                          ivy-switch-buffer switch-to-buffer)
(xueliang-term-defcommand xueliang-term-find-file counsel-find-file find-file)
(xueliang-term-defcommand xueliang-term-recent counsel-recentf recentf-open)
(xueliang-term-defcommand xueliang-term-project-file
                          project-find-file project-find-file)
(xueliang-term-defcommand xueliang-term-M-x
                          counsel-M-x execute-extended-command)
(xueliang-term-defcommand xueliang-term-swiper swiper isearch-forward)

(defun xueliang-term-search-project ()
  "Search the project, with ripgrep through counsel when both exist."
  (interactive)
  (xueliang-term-ivy)
  (if (and (fboundp 'counsel-rg) (executable-find "rg"))
      (counsel-rg nil (when-let* ((project (project-current)))
                        (project-root project)))
    (call-interactively #'project-find-regexp)))
(declare-function counsel-rg "counsel")
(declare-function project-root "project")


;; ============================================================
;; The mode line: the full profile's, on the first screen
;; ============================================================
;; It is drawn before Evil loads, so it never changes its looks on the way:
;; it shows the state Evil will start in, and Evil is not to put its own tag
;; into it.
(defvar tuned-modeline-icons)
(defvar tuned-modeline-pending-state)
(defvar evil-mode-line-format)
(setq evil-mode-line-format nil)
(declare-function tuned-modeline-mode "tuned-modeline")
(declare-function tuned-git-gutter-mode "tuned-git-gutter")
(declare-function tuned-context-mode "tuned-context")

(defun xueliang-term-modeline ()
  "Turn on `tuned-modeline-mode'."
  ;; A terminal cannot say what its font has; this one has a Nerd Font.
  (setq tuned-modeline-icons t
        tuned-modeline-pending-state 'normal)
  (when (tuned-load-module 'tuned-modeline)
    (tuned-protect "tuned-modeline-mode" (lambda () (tuned-modeline-mode 1)))))

;; ============================================================
;; Evil and the keys
;; ============================================================
;; The same start as Crafted gives the full profile.
;; Evil reads this as it loads (see `xueliang-editing-setup').
(setq evil-want-Y-yank-to-eol t
      evil-want-keybinding nil
      evil-want-integration t
      evil-want-C-i-jump nil            ; TAB indents, as in the full profile
      evil-respect-visual-line-mode t
      evil-undo-system 'undo-redo
      ;; A terminal sends ESC as the Meta prefix.  Read a lone ESC as the
      ;; Escape key everywhere, the minibuffer included, as Vim does.
      evil-intercept-esc 'always)

(defun xueliang-term-completion ()
  "The completion menu and keys of the full profile.
The menu opens by itself two characters into a word; C-n, C-p and TAB move
in it; its insert-state keys are in `xueliang-editing-setup'."
  (require 'tuned-completion)
  (setq tuned-completion-tab-fallback #'xueliang-tab-indent)
  ;; `setq', not `setopt', which loads Customize: the mode installs the
  ;; style's hook.
  (setq tuned-completion-style 'prefix
        tuned-completion-auto-prefix 2)
  (tuned-completion-mode 1))
(defvar tuned-completion-tab-fallback)
(defvar tuned-completion-style)
(defvar tuned-completion-auto-prefix)
(declare-function tuned-completion-mode "tuned-completion")

(defun xueliang-term-keys ()
  "Load Evil and every SPC key of the full profile."
  (xueliang-term-activate-packages)
  (if (not (tuned-load-module 'evil))
      (message "Evil is not installed; run `bin/tuned install'")
    (evil-mode 1)
    (setq tuned-modeline-pending-state nil)
    ;; Crafted's comment keys.  Not `evilnc-default-hotkeys', which loads the
    ;; package now (30 ms) and whose `,' keys the key bindings take over.
    (keymap-global-set "M-;" #'evilnc-comment-or-uncomment-lines)
    (keymap-global-set "C-c l" #'evilnc-quick-comment-or-uncomment-to-the-line)
    (keymap-global-set "C-c c" #'evilnc-copy-and-comment-lines)
    (keymap-global-set "C-c p" #'evilnc-comment-or-uncomment-paragraphs)
    (tuned-load-module 'tuned-key-bindings)
    (tuned-load-file (expand-file-name "configs/xueliang-commands" tuned-root)
                     "xueliang-commands.el")
    (tuned-load-file (expand-file-name "configs/xueliang-editing" tuned-root)
                     "xueliang-editing.el")
    (tuned-protect "leader keys" #'xueliang-leader-setup)
    ;; F3 to F12 and C-F4, as in the full profile.  F5 and F12 reach Emacs
    ;; through tmux only when tmux.conf passes them on.
    (tuned-protect "function keys" #'xueliang-function-keys-setup)
    (evil-select-search-module 'evil-search-module 'evil-search)
    ;; Crafted's: j and k move by screen lines.
    (evil-global-set-key 'motion "j" #'evil-next-visual-line)
    (evil-global-set-key 'motion "k" #'evil-previous-visual-line)
    (keymap-global-set "C-M-u" #'universal-argument)
    (keymap-global-set "M-#" #'dictionary-lookup-definition)
    (keymap-global-set "<f2>" #'xueliang-term-chinese-input)
    ;; Crafted's window keys.
    (keymap-global-set "C-c w" (define-keymap
                                 "u" #'winner-undo "r" #'winner-redo
                                 "n" #'windmove-down "p" #'windmove-up
                                 "b" #'windmove-left "f" #'windmove-right))
    (keymap-global-set "<remap> <list-buffers>" #'ibuffer-list-buffers)
    ;; Commands without an autoload of their own: SPC ; and SPC w u/U.
    (autoload 'evilnc-comment-operator "evil-nerd-commenter-operator" nil t)
    ;; SPC n s: the full profile has Org loaded by now, a terminal on demand.
    (autoload 'org-narrow-to-subtree "org" nil t)
    ;; The home screen is SPC b h; a terminal starts in *scratch* or the file.
    (setq initial-buffer-choice nil)
    ;; SPC . and SPC o: the panels, as in the full profile.
    (tuned-protect "tuned-windows-mode" (lambda () (tuned-windows-mode 1)))
    (tuned-protect "tuned-panel-mode" (lambda () (tuned-panel-mode 1)))
    ;; `evil-collection' registers Dired's keys before mine are, so mine win.
    (setq evil-collection-key-blacklist '("SPC" ","))
    (when (require 'evil-collection nil t)
      (tuned-protect "evil-collection dired"
                     (lambda () (evil-collection-init 'dired))))
    (xueliang-term-my-keys)
    ;; Org files opened before the packages were there.
    (dolist (buffer (buffer-list))
      (with-current-buffer buffer
        (when (derived-mode-p 'org-mode)
          (tuned-protect "org setup" #'xueliang-org-setup))))
    (tuned-protect "completion" #'xueliang-term-completion)
    ;; C-w on into tmux panes, the system clipboard, changed files.
    (when (tuned-load-module 'tuned-tmux-terminal)
      (tuned-protect "tuned-tmux-terminal-mode"
                     (lambda () (tuned-tmux-terminal-mode 1))))
    (if noninteractive
        (xueliang-term-load-rest)
      (run-with-idle-timer 0.1 nil #'xueliang-term-load-rest))))

(defun xueliang-term-chinese-input ()
  "Say how Chinese is typed here: F2's pyim is not loaded in a terminal."
  (interactive)
  (message "In a terminal, use the system's input method"))

(defun xueliang-term-my-keys ()
  "The full profile's own keys and editing behaviour."
  (tuned-protect "dired keys" #'xueliang-dired-setup)
  (tuned-protect "editing" #'xueliang-editing-setup))
(declare-function xueliang-editing-setup "xueliang-editing")

(defun xueliang-term-comment-objects ()
  "Load the commenter and add its text object, as in `dac' and `dic'."
  (when (tuned-load-module 'evil-nerd-commenter)
    (keymap-set evil-inner-text-objects-map evilnc-comment-text-object
                #'evilnc-inner-commenter)
    (keymap-set evil-outer-text-objects-map evilnc-comment-text-object
                #'evilnc-outer-commenter)))
(defvar evilnc-comment-text-object)
(defvar evil-inner-text-objects-map)
(defvar evil-outer-text-objects-map)

(defun xueliang-term-load-rest ()
  "Load what the full profile has that the first keys do not need."
  (tuned-load-module 'tuned-git-commands)    ; :Gstatus, :Gwrite, :Gcommit
  (when (tuned-load-module 'tuned-context)    ; the enclosing definitions on top
    (tuned-protect "tuned-context-mode" (lambda () (tuned-context-mode 1))))
  (when (tuned-load-module 'tuned-git-gutter) ; change signs in the margin
    (tuned-protect "tuned-git-gutter-mode" (lambda () (tuned-git-gutter-mode 1))))
  (tuned-protect "comment text object" #'xueliang-term-comment-objects)
  ;; Evil's keys in the other modes.  SPC and , stay the leader keys.
  (when (require 'evil-collection nil t)
    (tuned-protect "evil-collection" #'evil-collection-init)
    ;; Mine again, over the collection's.
    (xueliang-term-my-keys))
  ;; After the collection, whose [q and ]q these replace.
  (tuned-load-module 'tuned-quickfix)        ; :copen, [q, ]q
  (tuned-protect "global-auto-revert-mode"
                 (lambda () (global-auto-revert-mode 1)))
  ;; winner.el loads Customize, so not before the first key.
  (tuned-protect "winner-mode" (lambda () (winner-mode 1)))
  (tuned-protect "which-key-mode" (lambda () (which-key-mode 1)))
  (tuned-protect "repeat-mode" (lambda () (repeat-mode 1)))
  (xueliang-term-ivy)
  ;; Personal files add their own SPC keys (SPC y).
  (xueliang-term-load-personal))
(declare-function xueliang-leader-setup "xueliang-commands")
(defvar evil-collection-key-blacklist)
(declare-function xueliang-tab-indent "xueliang-editing")
(declare-function xueliang-function-keys-setup "xueliang-commands")
(declare-function xueliang-dired-setup "xueliang-commands")
(declare-function tuned-sk-restore-restart "tuned-key-bindings")
(declare-function tuned-panel-mode "tuned-panel")
(declare-function evil-collection-init "evil-collection")
(declare-function tuned-tmux-terminal-mode "tuned-tmux-terminal")
(defvar xueliang-personal-el-pattern)

(defun xueliang-term-load-personal ()
  "Load the files of `xueliang-personal-el-pattern'."
  (dolist (file (sort (file-expand-wildcards xueliang-personal-el-pattern)
                      #'string<))
    (tuned-load-file file (file-name-nondirectory file))))

(defun xueliang-term-after-first-screen ()
  "Draw the file, then load the keys before any typed one is read."
  (fset 'display-startup-echo-area-message #'ignore)
  ;; Now that the terminal has its colours.
  (xueliang-term-modeline)
  (redisplay t)
  (xueliang-term-keys)
  ;; SPC q r comes back to its file.  The keys load too late for the hooks
  ;; that do this in the full profile.
  (when (fboundp 'tuned-sk-restore-restart)
    (tuned-protect "restart place" #'tuned-sk-restore-restart))
  ;; The start the home screen reports ends here, where typed keys are read.
  (setq tuned-ready-time (current-time)))

(defun xueliang-term-start ()
  "Set the terminal editor up.  The order is the order of the start."
  ;; Emacs asks the terminal about itself while starting and waits for the
  ;; answers: 200 ms or more when the terminal (or tmux) is silent.  Ask
  ;; nothing, and turn the mouse on here, which skips the last query.
  (setq xterm-extra-capabilities '(modifyOtherKeys setSelection)
        frame-background-mode 'dark)
  (unless noninteractive
    (xterm-mouse-mode 1))
  (menu-bar-mode -1)
  (setq inhibit-startup-screen t
        initial-scratch-message nil
        ring-bell-function #'ignore
        inhibit-startup-echo-area-message t)

  ;; The settings the full profile gets from Crafted and from early startup.
  (setq scroll-conservatively 101)
  (delete-selection-mode 1)
  (column-number-mode 1)
  ;; Crafted's defaults that change what keys and commands do.  The panels
  ;; need the first two: `switch-to-buffer' then follows their display rules.
  (setq switch-to-buffer-obey-display-actions t
        switch-to-buffer-in-dedicated-window 'pop
        tab-always-indent 'complete
        completion-cycle-threshold 3
        dired-dwim-target t)

  (add-hook 'find-file-hook #'xueliang-term-remember-places)

  (with-eval-after-load 'vc-hooks
    (remove-hook 'find-file-hook #'vc-refresh-state)
    (add-hook 'find-file-hook #'xueliang-term-vc-when-idle))

  ;; Needed before the first screen.
  (xueliang-term-add-packages package-user-dir '("doom-themes" "markdown-mode"))

  ;; Eshell (F5, SPC ') gets the full profile's defaults when it loads.
  (with-eval-after-load 'eshell
    (tuned-load-module 'tuned-eshell))

  ;; Generated from the `;;;###autoload' cookies: the Git status, blame and
  ;; Dired load on first use.
  (tuned-load-file (expand-file-name "tuned-autoloads" tuned-lisp-dir)
                   "tuned-autoloads")
  (with-eval-after-load 'tuned-git-status
    (tuned-protect "tuned-windows-mode" (lambda () (tuned-windows-mode 1))))

  (autoload 'markdown-mode "markdown-mode" nil t)
  (add-to-list 'auto-mode-alist '("\\.\\(?:md\\|markdown\\)\\'" . markdown-mode))
  (add-hook 'markdown-mode-hook #'tuned-markdown-math-mode)
  ;; Installed tree-sitter grammars.  Loading `tuned-languages' brings in
  ;; treesit and Customize (45 ms): only when there are grammars to map, and
  ;; only when the first file needs its mode.
  (defun xueliang-term-languages (&rest _)
    "Map the installed tree-sitter grammars, once."
    (advice-remove 'set-auto-mode #'xueliang-term-languages)
    (with-demoted-errors "tuned-languages: %S"
      (require 'tuned-languages)
      (tuned-languages-enable)))
  (declare-function tuned-languages-enable "tuned-languages")
  (when (file-directory-p (locate-user-emacs-file "tree-sitter"))
    (advice-add 'set-auto-mode :before #'xueliang-term-languages))

  ;; A theme from the installed doom-themes, else a built-in one.
  (add-to-list 'custom-theme-load-path
               (or (seq-find (lambda (dir) (string-match-p "doom-themes" dir))
                             load-path)
                   data-directory))
  ;; On Emacs 31 a doom theme stops half way at a `:style none' box unless
  ;; `tuned-themes' drops it.  A theme that fails is reported, not only
  ;; replaced.
  (tuned-load-module 'tuned-themes)
  (unless (tuned-protect "theme"
                         (lambda ()
                           (load-theme (if xueliang-linux-p
                                           'doom-tokyo-night
                                         'doom-moonlight)
                                       t)))
    (load-theme 'wombat t))

  (keymap-set minibuffer-local-map "<escape>" #'abort-recursive-edit)
  (with-eval-after-load 'ivy
    (keymap-set ivy-minibuffer-map "<escape>" #'minibuffer-keyboard-quit))

  ;; Until ivy is loaded these keys run wrappers that load it first; after
  ;; that they name ivy's own commands, as in the full profile.
  (pcase-dolist (`(,command . ,wrapper) xueliang-term-ivy-remaps)
    (keymap-global-set (format "<remap> <%s>" command) wrapper))

  ;; Batch Emacs has no first screen.
  (if noninteractive
      (progn (xueliang-term-modeline)
             (xueliang-term-keys))
    (add-hook 'window-setup-hook #'xueliang-term-after-first-screen)))

;; ============================================================
;; Modules outside this repo
;; ============================================================
;; A folder outside this repo may hold Emacs Lisp that builds on these
;; settings.  `file-expand-wildcards' returns nothing when the folder or the
;; files are missing, so a fresh machine still starts; the files load in name
;; order, so a file can rely on another loading first.  Errors inside such a
;; file still surface, so a failure is not silent.
(unless xueliang-term-p
  (dolist (file (sort (file-expand-wildcards xueliang-personal-el-pattern) #'string<))
    (load file nil 'nomessage)))

(when xueliang-term-p (xueliang-term-start))

(provide 'xueliang-config)
;;; xueliang-config.el ends here
