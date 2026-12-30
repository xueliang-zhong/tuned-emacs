;;; tuned-completion.el --- Vim-like completion with a floating menu -*- lexical-binding: t; -*-

;; Author: Xueliang Zhong
;; Version: 0.1.0
;; Package-Requires: ((emacs "30.1"))
;; Keywords: convenience

;; Commentary:
;; C-n / C-p complete the word at point like Vim: the first press inserts a
;; candidate and later presses cycle through the rest.  A small menu shows the
;; candidates around the selection, and typing while it is open narrows them
;; in place, as in Vim.
;;
;; Which gesture starts the menu is `tuned-completion-style':
;;
;;   tab     TAB starts it, like shell completion (the default).
;;   vim     C-n / C-p only, like Vim's insert mode.
;;   prefix  It opens by itself after a typing pause, once the word has
;;           `tuned-completion-auto-prefix' characters (2 by default).
;;
;; C-n and C-p start and cycle the menu in every style.  The prefix style's
;; automatic menu is a preview: it highlights the first candidate without
;; changing the buffer until C-n, C-p or TAB accepts it.
;;
;; Candidates come from a bounded region of the current buffer and, when
;; `tuned-completion-other-windows' is on, from the visible regions of the
;; other visible windows, so a word you can see in another split
;; is available without reading that whole file.
;;
;; On a graphical display the menu is a posframe child frame, so it floats
;; over the text and the lines below the cursor do not move.  A terminal draws
;; it with overlays on top of the lines next to the cursor, so nothing moves
;; there either; see `tuned-completion-renderer'.
;;
;; This deliberately does not use a CAPF popup or
;; completion-at-point: a candidate scan is bounded to
;; `tuned-completion-manual-window' characters and
;; `tuned-completion-manual-limit' candidates, so an explicit keypress costs
;; about a millisecond instead of scanning the whole buffer on every
;; character.  The prefix style uses the smaller
;; `tuned-completion-auto-window' and `tuned-completion-auto-limit' so a
;; pause stays cheap too.
;;
;; `tuned-perf-probes' records the scan, menu draw, typing hook, refilter and
;; insertion on the completion track during a perfetto recording.  The module
;; itself never loads the recorder.

;;; Code:

(eval-when-compile (require 'tuned-tel))

(declare-function posframe-show "posframe")
(declare-function posframe-hide "posframe")
(declare-function posframe-poshandler-point-bottom-left-corner "posframe")
(declare-function posframe-poshandler-absolute-x-y "posframe")
;; Defined below by `define-minor-mode', and by Evil; read before then.
(defvar tuned-completion-mode)
(defvar evil-complete-next-func)
(defvar evil-complete-previous-func)
;; Defined by the options below; the helpers that run from a `:set'
;; function come first.
(defvar tuned-completion-style)
(defvar tuned-completion--pending)

(defgroup tuned-completion nil
  "Vim-like in-buffer completion with a menu."
  :group 'convenience
  :prefix "tuned-completion-")

(defun tuned-completion--prefix-style-p ()
  "Non-nil when the selected style opens the menu by itself."
  (eq tuned-completion-style 'prefix))

(defun tuned-completion--apply-style ()
  "Install the hooks and timers the selected style needs.
The `prefix' style needs `post-self-insert-hook' even with no menu open, so
that typing can schedule the preview.  The other styles only need it while
a session is open, and `tuned-completion--start' adds it then."
  (when (and (bound-and-true-p tuned-completion--session)
             (plist-get tuned-completion--session :preview)
             (not (tuned-completion--prefix-style-p)))
    (tuned-completion--quit))
  (let ((prefix (and (bound-and-true-p tuned-completion-mode)
                     (tuned-completion--prefix-style-p)))
        (session (bound-and-true-p tuned-completion--session)))
    (unless prefix
      (when (bound-and-true-p tuned-completion--timer)
        (cancel-timer tuned-completion--timer)
        (setq tuned-completion--timer nil))
      (setq tuned-completion--pending nil))
    (if (or prefix session)
        (add-hook 'post-self-insert-hook #'tuned-completion--post-self-insert)
      (remove-hook 'post-self-insert-hook #'tuned-completion--post-self-insert))))

(defun tuned-completion--set-style (symbol value)
  "Set SYMBOL to VALUE and install the hooks the style needs."
  (set-default symbol value)
  (tuned-completion--apply-style))

(defcustom tuned-completion-style 'tab
  "Which gesture starts the completion menu.
`tab' starts it with TAB, like shell completion.  `vim' leaves it to C-n
and C-p, as in Vim's insert mode.  `prefix' opens it by itself after
`tuned-completion-auto-delay' seconds without a keypress, once the word
being typed is `tuned-completion-auto-prefix' characters long.

Set this with Customize or `setopt' rather than `setq': the style also
installs the typing hook the `prefix' preview needs."
  :type '(choice (const :tag "Shell: TAB starts completion" tab)
                 (const :tag "Vim: only C-n and C-p" vim)
                 (const :tag "Automatic after a prefix" prefix))
  :set #'tuned-completion--set-style)

(defcustom tuned-completion-auto-delay 0.10
  "Seconds of idle time before the `prefix' style opens its preview."
  :type 'number)

(defcustom tuned-completion-auto-prefix 2
  "Minimum word prefix the `prefix' style waits for.
Two characters mean the menu does not flash open after the first letter of
every word."
  :type 'integer)

(defcustom tuned-completion-auto-window 200000
  "Characters before point the `prefix' style scan may search.
The scan stops at this distance from point; completion still works in
buffers of any size, it just sees nearby words rather than the whole file."
  :type 'integer)

(defcustom tuned-completion-auto-limit 50
  "Maximum candidates the `prefix' style scan collects from this buffer."
  :type 'integer)

(defcustom tuned-completion-manual-window nil
  "Characters before point a C-n/C-p scan may search.
nil searches the whole accessible buffer, which is fine for an explicit
keypress; set it to a number to bound manual completion too."
  :type '(choice (const :tag "Whole buffer" nil) integer))

(defcustom tuned-completion-manual-limit 200
  "Maximum candidates a C-n/C-p scan collects from this buffer."
  :type 'integer)

(defcustom tuned-completion-other-windows t
  "Also complete from words visible in other windows.
Each other visible window contributes its visible region, not its whole
buffer, so a word you can see in another split is available without
reading that file."
  :type 'boolean)

(defcustom tuned-completion-other-windows-limit 20
  "Maximum candidates added from other windows.
They come on top of `tuned-completion-manual-limit'."
  :type 'integer)

(defcustom tuned-completion-time-limit 0.02
  "Hard time budget for one candidate scan, in seconds."
  :type 'number)

(defcustom tuned-completion-menu-height 8
  "Maximum number of candidates shown in the menu."
  :type 'integer)

(defcustom tuned-completion-max-width 60
  "Maximum display width of one candidate in the menu."
  :type 'integer)

(defcustom tuned-completion-renderer 'auto
  "How to draw the completion menu.
`auto' uses a posframe child frame on a graphical display, so the menu
floats over the text without moving lines, and an overlay in a terminal.
`posframe' and `overlay' force one of them."
  :type '(choice (const :tag "Automatic" auto)
                 (const :tag "Posframe child frame" posframe)
                 (const :tag "Overlay" overlay)))

(defcustom tuned-completion-tab-fallback #'indent-for-tab-command
  "Command run by `tuned-completion-tab' when the menu is closed.
Set it to the command TAB should normally run in your editing style."
  :type 'function)

(defcustom tuned-completion-tab-before nil
  "Function tried before `tuned-completion-tab' cycles the menu.
It is called with no arguments and should return non-nil when it handled
TAB itself, for example by expanding an Org structure template."
  :type '(choice (const :tag "None" nil) function))

(defcustom tuned-completion-excluded-modes
  '(eshell-mode comint-mode inferior-emacs-lisp-mode shell-mode
    term-mode dired-mode)
  "Modes where completion never starts."
  :type '(repeat symbol))

(defface tuned-completion-menu
  '((t :inherit tooltip))
  "Face for the completion menu."
  :group 'tuned-completion)

(defface tuned-completion-selected
  '((t :inherit highlight))
  "Face for the selected completion candidate."
  :group 'tuned-completion)

(defvar tuned-completion--session nil
  "Active completion session, a plist, or nil.
Keys: :buffer, :window, :start (marker), :prefix, :all, :candidates,
:index, :preview and :overlay, the list of overlays drawing the menu.")

(defvar tuned-completion--timer nil
  "Pending idle timer that opens the `prefix' style preview.")

(defvar tuned-completion--pending nil
  "Buffer and point captured when the idle timer was scheduled.")

(defconst tuned-completion--posframe-buffer " *tuned-completion*"
  "Buffer shown in the posframe, hidden from the buffer list.")

(defun tuned-completion--posframe-p ()
  "Non-nil when the menu should use a posframe child frame."
  (pcase tuned-completion-renderer
    ('overlay nil)
    ('posframe (require 'posframe nil t))
    (_ (and (display-graphic-p) (require 'posframe nil t)))))

;; ============================================================
;; Prefix and candidate scan
;; ============================================================
(defun tuned-completion--word-char-p (char)
  "Non-nil when CHAR belongs to the word being completed.
`_' counts even in modes such as Markdown, where it is punctuation,
so `ARM_All_Applications' is one token."
  (or (eq char ?_)
      (memq (char-syntax char) '(?w ?_))))

(defun tuned-completion--cjk-word-char-p (char)
  "Non-nil when CHAR is a word character of a CJK script."
  (and char
       (memq (char-syntax char) '(?w ?_))
       (memq (aref char-script-table char)
             '(han kana bopomofo hangul cjk-misc))))

(defun tuned-completion--prefix-bounds ()
  "Return (BEG . POINT) for the word before point, or nil.
Uses the syntax table, so hyphens complete in Emacs Lisp and stop at
punctuation in text modes, like dabbrev.  An underscore always belongs to
the word, even where the syntax table calls it punctuation."
  (let ((end (point)))
    (save-excursion
      (skip-syntax-backward "w_")
      (while (and (> (point) (point-min)) (eq (char-before) ?_))
        (backward-char 1)
        (skip-syntax-backward "w_"))
      (when (< (point) end)
        (cons (point) end)))))

(defun tuned-completion--scan (prefix limit window)
  "Return up to LIMIT expansions of PREFIX, nearest first.
Search backward from the word being typed, then forward.  WINDOW limits
the search to that many characters around point; nil searches the whole
accessible buffer.  Other visible windows then add up to
`tuned-completion-other-windows-limit' words from their visible regions.
The scan stops at `tuned-completion-time-limit'."
  (let* ((case-fold-search t)
         (re (concat "\\(?:^\\|[^[:alnum:]_]\\)"
                     "\\(" (regexp-quote prefix)
                     "\\(?:\\w\\|\\s_\\|_\\)*\\)"))
         (origin (point))
         (start (max (point-min) (- origin (length prefix))))
         (stop (if window (max (point-min) (- origin window)) (point-min)))
         (fstop (if window (min (point-max) (+ origin window)) (point-max)))
         (deadline (+ (float-time) tuned-completion-time-limit))
         (seen (make-hash-table :test #'equal))
         found)
    (save-match-data
      (save-excursion
        ;; Preceding words, nearest first.
        (goto-char (max (point-min) (1- start)))
        (while (and (< (hash-table-count seen) limit)
                    (> (point) stop)
                    (< (float-time) deadline)
                    (re-search-backward re stop t))
          (let ((word (match-string-no-properties 1)))
            (unless (or (equal word prefix)
                        (gethash word seen))
              (puthash word t seen)
              (push word found))))
        ;; Following words only fill the remaining space.
        (goto-char origin)
        (while (and (< (hash-table-count seen) limit)
                    (< (point) fstop)
                    (< (float-time) deadline)
                    (re-search-forward re fstop t))
          (let ((word (match-string-no-properties 1)))
            (unless (or (equal word prefix)
                        (gethash word seen))
              (puthash word t seen)
              (push word found))))))
    (setq found (nreverse found))
    (when (and tuned-completion-other-windows
               (> tuned-completion-other-windows-limit 0)
               (< (float-time) deadline))
      (setq found
            (append found
                    (tuned-completion--scan-other-windows
                     prefix re tuned-completion-other-windows-limit
                     seen deadline))))
    found))

(defun tuned-completion--scan-other-windows (prefix re limit seen deadline)
  "Return up to LIMIT words starting with PREFIX visible in other windows.
RE is the scan regexp.  SEEN deduplicates candidates and is shared with
the current buffer.  DEADLINE bounds the whole scan."
  (let ((visited (make-hash-table :test #'equal))
        (count 0)
        found)
    (dolist (frame (frame-list))
      (when (and (eq (frame-visible-p frame) t)
                 (not (frame-parameter frame 'parent-frame)))
        (dolist (window (window-list frame 'no-minibuffer))
          (unless (eq window (selected-window))
            (let* ((buffer (window-buffer window))
                   (start (window-start window))
                   (end (or (window-end window) (window-end window t)))
                   (key (and buffer start (cons buffer start))))
              (when (and key
                         (not (gethash key visited))
                         (buffer-live-p buffer)
                         end
                         (> end start))
                (puthash key t visited)
                (with-current-buffer buffer
                  (save-match-data
                    (save-excursion
                      (goto-char (max (point-min) (1- start)))
                      (while (and (< count limit)
                                  (< (float-time) deadline)
                                  (re-search-forward re end t))
                        (let ((word (match-string-no-properties 1)))
                          (unless (or (equal word prefix)
                                      (gethash word seen))
                            (puthash word t seen)
                            (push word found)
                            (setq count (1+ count))))))))))))))
    (nreverse found)))

;; ============================================================
;; Session
;; ============================================================
(defun tuned-completion--set (key value)
  "Set KEY to VALUE in the current session."
  (setq tuned-completion--session
        (plist-put tuned-completion--session key value)))

(defun tuned-completion--live-p (session)
  "Non-nil when SESSION still belongs to the current buffer and point."
  (and session
       (buffer-live-p (plist-get session :buffer))
       (eq (plist-get session :buffer) (current-buffer))
       (let ((start (plist-get session :start)))
         (and (markerp start)
              (marker-position start)
              (<= (marker-position start) (point))))))

(defun tuned-completion--quit ()
  "Close the menu, cancel the timer and forget the session."
  (when tuned-completion--timer
    (cancel-timer tuned-completion--timer)
    (setq tuned-completion--timer nil))
  (setq tuned-completion--pending nil)
  (let ((session tuned-completion--session))
    (when session
      (mapc #'delete-overlay (plist-get session :overlay))
      (let ((start (plist-get session :start)))
        (when (markerp start)
          (set-marker start nil)))
      (let ((buffer (plist-get session :buffer)))
        (when (buffer-live-p buffer)
          (with-current-buffer buffer
            (tuned-completion-active-mode -1))))))
  (setq tuned-completion--session nil)
  (when (fboundp 'posframe-hide)
    (posframe-hide tuned-completion--posframe-buffer))
  (remove-hook 'post-command-hook #'tuned-completion--post-command)
  ;; The `prefix' style keeps the typing hook installed between sessions so
  ;; that the next typed word can schedule its preview.
  (unless (and (bound-and-true-p tuned-completion-mode)
               (tuned-completion--prefix-style-p))
    (remove-hook 'post-self-insert-hook #'tuned-completion--post-self-insert)))

(defun tuned-completion--insert-current ()
  "Replace the text being completed with the selected candidate."
  (let* ((session tuned-completion--session)
         (start (plist-get session :start))
         (candidate (nth (plist-get session :index)
                         (plist-get session :candidates))))
    (when (and (markerp start) (marker-position start))
      (delete-region start (point))
      (insert candidate))))

(defun tuned-completion--wrap-index (index delta count)
  "Return INDEX moved by DELTA modulo COUNT, as the menu wraps.
The result is in [0, COUNT) when COUNT is positive; moving by zero leaves
an index in range alone, and two moves compose as one with the sum of
their deltas."
  (declare (ftype (function (integer integer natnum) integer)))
  (mod (+ index delta) count))

(tel-declare tuned-completion--wrap-index
  ((index int) (delta int) (count nat)) int
  :requires (> count 0))

(tel-theorem wrap-index-bounds ((index int) (delta int) (count nat))
  :prop (implies (> count 0)
                 :then (and (<= 0 (tuned-completion--wrap-index index delta count))
                            (< (tuned-completion--wrap-index index delta count)
                               count)))
  :by ((intro h)
       (unfold tuned-completion--wrap-index)
       (grind mod)))

(tel-theorem wrap-index-zero ((index int) (count nat))
  :prop (implies (and (> count 0) (<= 0 index) (< index count))
                 :then (= (tuned-completion--wrap-index index 0 count) index))
  :by ((intro h)
       (unfold tuned-completion--wrap-index)
       (lean "simpa using Int.emod_eq_of_lt h.2.1 h.2.2")))

(tel-theorem wrap-index-compose
    ((index int) (delta1 int) (delta2 int) (count nat))
  :prop (implies (> count 0)
                 :then (= (tuned-completion--wrap-index
                           (tuned-completion--wrap-index index delta1 count)
                           delta2 count)
                          (tuned-completion--wrap-index index
                                                       (+ delta1 delta2) count)))
  :by ((intro h)
       (unfold tuned-completion--wrap-index)
       (grind mod)))

(tel-theorem wrap-index-previous-from-zero ()
  :prop (= (tuned-completion--wrap-index 0 -1 5) 4)
  :by (decide))

(tel-theorem wrap-index-next-from-last ()
  :prop (= (tuned-completion--wrap-index 4 1 5) 0)
  :by (decide))

(tel-theorem wrap-index-one-element ((delta int))
  :prop (= (tuned-completion--wrap-index 0 delta 1) 0)
  :by ((unfold tuned-completion--wrap-index) (grind mod)))

(tel-theorem wrap-index-full-turn ()
  :prop (= (tuned-completion--wrap-index 3 5 5) 3)
  :by (decide))

(tel-theorem wrap-index-negative-delta ()
  :prop (= (tuned-completion--wrap-index 0 -7 5) 3)
  :by (decide))

(defun tuned-completion--move (delta)
  "Move DELTA candidates, wrapping around, and insert the result."
  (let* ((session tuned-completion--session)
         (count (length (plist-get session :candidates)))
         (index (tuned-completion--wrap-index
                 (plist-get session :index) delta count)))
    (tuned-completion--set :index index)
    (tuned-completion--insert-current)
    (tuned-completion--show)))

(defun tuned-completion--pad-right (string width)
  "Return STRING padded with spaces to display WIDTH."
  (concat string (make-string (max 0 (- width (string-width string))) ?\s)))

(defun tuned-completion--face-color (face attribute fallback)
  "Return FACE's ATTRIBUTE as a color, or FALLBACK when unspecified."
  (let ((value (face-attribute face attribute nil 'default)))
    (if (or (null value)
            (eq value 'unspecified)
            (eq value 'unspecified-bg)
            (eq value 'unspecified-fg))
        fallback
      value)))

(defun tuned-completion--posframe-position (position window)
  "Return frame pixel (X . Y) for buffer POSITION in WINDOW, or nil.
The position is computed from WINDOW directly, so a child frame that
became the selected window cannot make posframe measure the menu itself."
  (let* ((posn (ignore-errors (posn-at-point position window)))
         (x-y (and posn (posn-x-y posn)))
         (object-x-y (and posn (posn-object-x-y posn)))
         (frame (window-frame window)))
    (when x-y
      (cons (+ (car (window-inside-pixel-edges window))
               (- (car x-y) (or (and object-x-y (car object-x-y)) 0)))
            (+ (cadr (window-pixel-edges window))
               (if (fboundp 'window-tab-line-height)
                   (window-tab-line-height window)
                 0)
               (window-header-line-height window)
               (- (cdr x-y) (or (and object-x-y (cdr object-x-y)) 0))
               (frame-char-height frame))))))

(defun tuned-completion--show-posframe (body position window)
  "Show BODY in a posframe at buffer POSITION.
POSITION is the first character of the word, not point, so the menu stays
in place while more characters are typed.  WINDOW is the editing window;
select it first, because a child frame can otherwise become the selected
window and the next posframe would be positioned relative to itself.  A
child frame floats over the text, so the lines below the cursor do not
move: an inline overlay would push them down and leave a gap."
  (let* ((window (if (window-live-p window) window (selected-window)))
         (absolute (tuned-completion--posframe-position position window)))
    (select-frame (window-frame window))
    (select-window window)
    (posframe-show tuned-completion--posframe-buffer
                   :string body
                   :position (or absolute position)
                   :poshandler (if absolute
                                   #'posframe-poshandler-absolute-x-y
                                 #'posframe-poshandler-point-bottom-left-corner)
                   :background-color (tuned-completion--face-color
                                      'tooltip :background
                                      (face-attribute 'default :background nil 'default))
                   :foreground-color (tuned-completion--face-color
                                      'tooltip :foreground
                                      (face-attribute 'default :foreground nil 'default))
                   :border-width 1
                   :border-color (tuned-completion--face-color
                                  'vertical-border :foreground
                                  (face-attribute 'default :foreground nil 'default))
                   :x-pixel-offset 0
                   :y-pixel-offset 1
                   :accept-focus nil)))

(defun tuned-completion--window (index height count)
  "Return (FIRST . ROWS) of the menu drawn around INDEX.
HEIGHT is the configured menu height and COUNT the number of candidates.
Every drawn row is a candidate and the selected candidate is among them;
a list that fits starts at the top, and moving the selection by one moves
the window by at most one row."
  (declare (ftype (function (integer integer integer) cons)))
  (let* ((rows (min height count))
         (first (max 0 (min (- index (/ rows 2)) (- count rows)))))
    (cons first rows)))

(tel-declare tuned-completion--window
  ((index int) (height int) (count int)) (cons int int))

(tel-theorem window-rows-in-range ((index int) (height int) (count int))
  :prop (implies (and (> count 0) (> height 0))
                 :then (and (<= 0 (car (tuned-completion--window index height count)))
                            (<= (+ (car (tuned-completion--window index height count))
                                   (cdr (tuned-completion--window index height count)))
                                count)
                            (= (cdr (tuned-completion--window index height count))
                               (min height count))))
  :by ((intro h)
       (unfold tuned-completion--window)
       (grind)))

(tel-theorem window-selected-is-drawn ((index int) (height int) (count int))
  :prop (implies (and (<= 0 index) (< index count) (> height 0))
                 :then (and (<= (car (tuned-completion--window index height count)) index)
                            (< index (+ (car (tuned-completion--window index height count))
                                        (cdr (tuned-completion--window index height count))))))
  :by ((intro h)
       (unfold tuned-completion--window)
       (grind)))

(tel-theorem window-short-list-starts-at-zero ((index int) (height int) (count int))
  :prop (implies (and (<= 0 index) (< index count) (<= count height))
                 :then (= (car (tuned-completion--window index height count)) 0))
  :by ((intro h)
       (unfold tuned-completion--window)
       (grind)))

(tel-theorem window-first-candidate-at-top ((height int) (count int))
  :prop (implies (and (> count 0) (> height 0))
                 :then (= (car (tuned-completion--window 0 height count)) 0))
  :by ((intro h)
       (unfold tuned-completion--window)
       (grind)))

(tel-theorem window-last-candidate-at-bottom ((height int) (count int))
  :prop (implies (and (> count 0) (> height 0))
                 :then (= (+ (car (tuned-completion--window (- count 1) height count))
                             (cdr (tuned-completion--window (- count 1) height count)))
                          count))
  :by ((intro h)
       (unfold tuned-completion--window)
       (grind)))

(tel-theorem window-centre-example ()
  :prop (= (car (tuned-completion--window 5 4 10)) 3)
  :by (decide))

(tel-theorem window-scroll-step-at-most-one ((index int) (height int) (count int))
  :prop (implies (and (<= 0 index) (< (+ index 1) count) (> height 0))
                 :then (and (<= 0 (- (car (tuned-completion--window (+ index 1) height count))
                                     (car (tuned-completion--window index height count))))
                            (<= (- (car (tuned-completion--window (+ index 1) height count))
                                   (car (tuned-completion--window index height count)))
                                1)))
  :by ((intro h)
       (unfold tuned-completion--window)
       (grind)))

;; ============================================================
;; Overlay menu, drawn over the text
;; ============================================================
(defun tuned-completion--text-width ()
  "Columns a screen line of the selected window can show.
The last column is left for the continuation or truncation mark."
  (max 1 (- (window-body-width)
            (if (bound-and-true-p display-line-numbers)
                (+ 2 (line-number-display-width))
              0)
            1)))

(defun tuned-completion--side (wanted row below)
  "Return (ABOVE . ROWS) for a menu of WANTED rows.
ROW and BELOW are the screen lines above and below point's.  The menu goes
below when it fits there, otherwise on the side with more room."
  (declare (ftype (function (integer integer integer) cons)))
  (let ((above (and (> wanted below) (> row below))))
    (cons above (max 1 (min wanted (if above row below))))))

(tel-declare tuned-completion--side
  ((wanted int) (row int) (below int)) (cons bool int))

(tel-theorem completion-side-fits
    ((wanted int) (row int) (below int))
  :prop (implies (and (<= 0 row) (<= 0 below) (< 0 wanted)
                      (or (< 0 row) (< 0 below)))
                 :then (<= (cdr (tuned-completion--side wanted row below))
                           (if (car (tuned-completion--side wanted row below))
                               row below)))
  :by ((intro h) (unfold tuned-completion--side) (split) (all-goals (grind))))

(tel-theorem completion-side-rows ((wanted int) (row int) (below int))
  :prop (implies (< 0 wanted)
                 :then (and (< 0 (cdr (tuned-completion--side wanted row below)))
                            (<= (cdr (tuned-completion--side wanted row below)) wanted)))
  :by ((intro h) (unfold tuned-completion--side) (split) (all-goals (grind))))

(tel-theorem completion-side-below ((wanted int) (row int) (below int))
  :prop (implies (and (< 0 wanted) (<= wanted below))
                 :then (equal (tuned-completion--side wanted row below)
                              (cons nil wanted)))
  :by ((intro h) (unfold tuned-completion--side) (split) (all-goals (grind))))

(tel-theorem completion-side-level ((wanted int) (row int))
  :prop (implies (< 0 wanted)
                 :then (and (equal (car (tuned-completion--side wanted row row)) nil)
                            (equal (cdr (tuned-completion--side wanted row row))
                                   (max 1 (min wanted row)))))
  :by ((intro h) (unfold tuned-completion--side) (split) (all-goals (grind))))

(tel-theorem completion-side-above-rows
    ((wanted int) (row int) (below int))
  :prop (implies (and (< 0 wanted) (< below wanted) (< below row))
                 :then (equal (cdr (tuned-completion--side wanted row below))
                              (max 1 (min wanted row))))
  :by ((intro h) (unfold tuned-completion--side) (split) (all-goals (grind))))

(defun tuned-completion--placement (wanted)
  "Return (ABOVE . ROWS) for a menu of WANTED rows next to point."
  (let* ((bol (save-excursion (vertical-motion 0) (point)))
         (row (if (< (window-start) bol)
                  (count-screen-lines (window-start) bol nil (selected-window))
                0))
         (below (- (floor (window-screen-lines)) row 1)))
    (tuned-completion--side wanted row below)))

(defun tuned-completion--line-starts (above rows)
  "Return the starts of up to ROWS screen lines next to point's, top first.
ABOVE non-nil takes the lines before point's screen line, otherwise those
after it.  Fewer are returned where the buffer ends."
  (save-excursion
    (vertical-motion 0)
    (let (starts)
      (if above
          (dotimes (_ rows)
            (when (/= (vertical-motion -1) 0)
              (push (point) starts)))
        (dotimes (_ rows)
          (let ((from (point)))
            (vertical-motion 1)
            (when (and (> (point) from)
                       ;; The end of the last line is not a line of its own.
                       (or (< (point) (point-max)) (eq (char-before) ?\n)))
              (push (point) starts))))
        (setq starts (nreverse starts)))
      starts)))

(defun tuned-completion--line-prefix (position)
  "Return the width of the prefix drawn before the screen line at POSITION."
  (let ((prefix (get-char-property
                 position
                 (if (or (= position (point-min))
                         (eq (char-before position) ?\n))
                     'line-prefix
                   'wrap-prefix))))
    (if (stringp prefix) (string-width prefix) 0)))

(defun tuned-completion--visible-text (beg end)
  "Return the text from BEG to END as it looks, keeping its faces.
Invisible text is left out and tabs become spaces.  On a continued line the
tab stops count from the start of the whole line, as Emacs draws them."
  (let ((column (save-excursion
                  (goto-char beg)
                  (if (bolp) 0 (current-column))))
        (position beg)
        parts)
    (while (< position end)
      (let ((next (next-single-char-property-change position 'invisible nil end)))
        (unless (invisible-p position)
          (let ((pieces (split-string (buffer-substring position next) "\t")))
            (while pieces
              (let ((piece (pop pieces)))
                (push piece parts)
                (setq column (+ column (string-width piece)))
                (when pieces
                  (let ((spaces (- tab-width (% column tab-width))))
                    (push (make-string spaces ?\s) parts)
                    (setq column (+ column spaces))))))))
        (setq position next)))
    (let ((text (apply #'concat (nreverse parts))))
      ;; The covered line still draws its own prefix.  A copy of it in the
      ;; overlay string would be drawn a second time.
      (remove-text-properties 0 (length text)
                              '(line-prefix nil wrap-prefix nil) text)
      text)))

(defun tuned-completion--compose (text column row)
  "Return TEXT with ROW drawn over it from display column COLUMN."
  (let ((width (string-width text))
        (end (+ column (string-width row))))
    (concat (truncate-string-to-width text column 0 ?\s)
            row
            (if (> width end)
                (truncate-string-to-width text width end ?\s)
              ""))))

(defun tuned-completion--make-overlay (beg end property string)
  "Return an overlay from BEG to END showing STRING through PROPERTY.
The default face goes under STRING's own faces, so that the faces of the
covered text do not show through."
  (let ((overlay (make-overlay beg end)))
    (add-face-text-property 0 (length string) 'default t string)
    (overlay-put overlay 'priority 100)
    (overlay-put overlay 'window (selected-window))
    (overlay-put overlay property string)
    overlay))

(defun tuned-completion--draw-overlay (rows above start)
  "Draw the menu ROWS over the lines next to point and return the overlays.
ABOVE non-nil draws them over the lines before point.  START is where the
word begins, which gives the menu its column.  Rows that fall after the end
of the buffer are added there; no text follows them that could move."
  (let* ((width (apply #'max (mapcar #'string-width rows)))
         (column (save-excursion
                   (goto-char start)
                   (vertical-motion 0)
                   (+ (tuned-completion--line-prefix (point))
                      (string-width
                       (tuned-completion--visible-text (point) start)))))
         ;; A truncated line may be scrolled sideways.
         (column (max 0 (min column (- (+ (window-hscroll)
                                          (tuned-completion--text-width))
                                       width))))
         (starts (tuned-completion--line-starts above (length rows)))
         overlays)
    (while (and rows starts)
      (let* ((beg (pop starts))
             (end (save-excursion
                    (goto-char beg)
                    (vertical-motion 1)
                    (if (eq (char-before) ?\n) (max beg (1- (point))) (point))))
             (prefix (tuned-completion--line-prefix beg))
             (string (and (< beg (point-max))
                          (tuned-completion--compose
                           (tuned-completion--visible-text beg end)
                           (max 0 (- column prefix))
                           (pop rows)))))
        (when string
          (push (tuned-completion--make-overlay
                 beg end
                 ;; An empty line has no text to replace.
                 (if (= beg end) 'before-string 'display)
                 string)
                overlays))))
    (when rows
      (let* ((max (point-max))
             (own-line (and (> max (point-min))
                            (eq (char-before max) ?\n)
                            (not (= (point) max))))
             (pad (make-string column ?\s))
             (string (concat (if own-line "" "\n")
                             (mapconcat (lambda (row) (concat pad row))
                                        rows "\n"))))
        ;; Keep the cursor at the typed text.  Without this, an
        ;; after-string at point puts the cursor after the whole menu.
        (put-text-property 0 1 'cursor t string)
        (push (tuned-completion--make-overlay max max 'after-string string)
              overlays)))
    overlays))

(defun tuned-completion--show ()
  "Draw or refresh the completion menu in the selected window."
  (let* ((session tuned-completion--session)
         (candidates (plist-get session :candidates))
         (count (length candidates)))
    (when (> count 0)
      ;; The overlays of the last draw would change what a screen line is.
      (mapc #'delete-overlay (plist-get session :overlay))
      (tuned-completion--set :overlay nil)
      (let* ((index (plist-get session :index))
             (start (plist-get session :start))
             (use-posframe (tuned-completion--posframe-p))
             (placement (and (not use-posframe)
                             (tuned-completion--placement
                              (min count tuned-completion-menu-height))))
             (geometry (tuned-completion--window
                        index
                        (if placement (cdr placement) tuned-completion-menu-height)
                        count))
             (height (cdr geometry))
             (first (car geometry))
             (max-width (min tuned-completion-max-width
                             (max 10 (- (window-width) 4))))
             (lines nil))
        (dotimes (offset height)
          (let* ((i (+ first offset))
                 (selected (= i index))
                 (text (concat (if selected "> " "  ")
                               (truncate-string-to-width
                                (string-replace "\t" " " (nth i candidates))
                                max-width nil nil "…"))))
            (push (cons selected text) lines)))
        (setq lines (nreverse lines))
        (let* ((width (apply #'max
                             (mapcar (lambda (line) (string-width (cdr line)))
                                     lines)))
               (rows (mapcar
                      (lambda (line)
                        (propertize
                         (concat (tuned-completion--pad-right (cdr line) width)
                                 " ")
                         'face (if (car line)
                                   'tuned-completion-selected
                                 'tuned-completion-menu)))
                      lines))
               (begin (or (and (markerp start) (marker-position start))
                          (point))))
          (if use-posframe
              (tuned-completion--show-posframe
               (string-join rows "\n") begin (plist-get session :window))
            (tuned-completion--set
             :overlay (tuned-completion--draw-overlay
                       rows (car placement) begin))))))))

;; ============================================================
;; Starting and stepping
;; ============================================================
(defun tuned-completion--excluded-mode-p ()
  "Non-nil in a mode where completion must stay closed."
  (or (minibufferp)
      (seq-some #'derived-mode-p tuned-completion-excluded-modes)))

(defun tuned-completion--start (direction &optional preview)
  "Start completion in DIRECTION, `next' or `previous'.
PREVIEW non-nil only highlights the first candidate; otherwise it is
inserted at once."
  (tuned-completion--quit)
  (let* ((bounds (tuned-completion--prefix-bounds))
         (beg (car bounds))
         (prefix (and beg (buffer-substring-no-properties beg (point)))))
    (when (and beg
               prefix
               (not buffer-read-only)
               (not (tuned-completion--excluded-mode-p))
               (>= (length prefix) (if preview tuned-completion-auto-prefix 1))
               (string-match-p "[[:alnum:]]" prefix)
               (not (string-match-p "\\cc" prefix)))
      (let* ((candidates
              (tuned-completion--scan
               prefix
               (if preview tuned-completion-auto-limit
                 tuned-completion-manual-limit)
               (if preview tuned-completion-auto-window
                 tuned-completion-manual-window)))
             (count (length candidates)))
        (when (> count 0)
          (setq tuned-completion--session
                (list :buffer (current-buffer)
                      :window (selected-window)
                      :start (copy-marker beg)
                      :prefix prefix
                      :all candidates
                      :candidates candidates
                      :index (if (eq direction 'previous) (1- count) 0)
                      :preview preview
                      :overlay nil))
          (unless preview
            (tuned-completion--insert-current))
          (tuned-completion--show)
          (tuned-completion-active-mode 1)
          (add-hook 'post-command-hook #'tuned-completion--post-command)
          (add-hook 'post-self-insert-hook #'tuned-completion--post-self-insert)
          t)))))

(defun tuned-completion--typed-first-p (session)
  "Non-nil when the text typed so far is the first candidate of SESSION.
Then the first candidate is already the one the user has, and TAB should
go on to the next one rather than insert the same word again."
  (let* ((start (plist-get session :start))
         (candidates (plist-get session :candidates)))
    (and (markerp start) (marker-position start)
         (> (length candidates) 1)
         (equal (buffer-substring-no-properties (marker-position start) (point))
                (car candidates)))))

(defun tuned-completion--step (direction)
  "Complete in DIRECTION, `next' or `previous'."
  (let ((session tuned-completion--session))
    (cond
     ((and session (tuned-completion--live-p session))
      (if (plist-get session :preview)
          (cond
           ;; The typed word is the first candidate: it is selected already.
           ((and (eq direction 'next) (tuned-completion--typed-first-p session))
            (tuned-completion--set :preview nil)
            (tuned-completion--move 1))
           (t
            (tuned-completion--set :preview nil)
            (when (eq direction 'previous)
              (tuned-completion--set
               :index (1- (length (plist-get session :candidates)))))
            (tuned-completion--insert-current)
            (tuned-completion--show)))
        (tuned-completion--move (if (eq direction 'next) 1 -1))))
     (t
      (tuned-completion--quit)
      (tuned-completion--start direction)))))

(defun tuned-completion-next (&optional _arg)
  "Complete to the next candidate, like Vim's C-n."
  (interactive "P")
  (tuned-completion--step 'next))

(defun tuned-completion-previous (&optional _arg)
  "Complete to the previous candidate, like Vim's C-p."
  (interactive "P")
  (tuned-completion--step 'previous))

(defun tuned-completion-tab ()
  "Start or cycle the completion menu, or run `tuned-completion-tab-fallback'.
`tuned-completion-tab-before' gets the first chance, so an Org structure
template can expand even while the menu is open.  In the `tab' style TAB
starts the menu when none is open, like shell completion."
  (interactive)
  (cond
   ((and tuned-completion-tab-before (funcall tuned-completion-tab-before))
    (tuned-completion--quit))
   ((and tuned-completion--session
         (tuned-completion--live-p tuned-completion--session))
    (tuned-completion--step 'next))
   ((and (eq tuned-completion-style 'tab)
         (tuned-completion--start 'next))
    nil)
   (t
    (call-interactively tuned-completion-tab-fallback))))

(defun tuned-completion-return ()
  "Accept the completion menu without inserting a newline.
With the menu open, insert the selected candidate if it is only a preview,
then close the menu.  RET outside the menu keeps its normal meaning; this
command is only bound while the menu is open."
  (interactive)
  (if (and tuned-completion--session
           (tuned-completion--live-p tuned-completion--session))
      (progn
        (when (plist-get tuned-completion--session :preview)
          (tuned-completion--insert-current))
        (tuned-completion--quit))
    (call-interactively #'newline)))

(defvar-keymap tuned-completion-active-map
  :doc "Keys captured while the completion menu is open."
  "RET" #'tuned-completion-return
  "<return>" #'tuned-completion-return
  "<up>" #'tuned-completion-previous
  "<down>" #'tuned-completion-next)

(define-minor-mode tuned-completion-active-mode
  "Buffer-local keymap while the completion menu is open.
It captures RET (accept without a newline) and Up/Down (previous and next
candidate, like C-p and C-n).  Any other key keeps its normal binding."
  :lighter nil
  :group 'tuned-completion
  :keymap tuned-completion-active-map)

(defun tuned-completion ()
  "Start completion in the current buffer."
  (interactive)
  (tuned-completion--start 'next))

;; ============================================================
;; Narrowing, and the prefix style's preview
;; ============================================================
(defun tuned-completion--refilter ()
  "Narrow the open menu to the text typed since it opened."
  (let* ((session tuned-completion--session)
         (start (plist-get session :start))
         (prefix (and (marker-position start)
                      (buffer-substring-no-properties start (point))))
         (matches (and prefix
                       (seq-filter (lambda (candidate)
                                     (string-prefix-p prefix candidate t))
                                   (plist-get session :all)))))
    (if matches
        (progn
          (tuned-completion--set :prefix prefix)
          (tuned-completion--set :candidates matches)
          (tuned-completion--set :index 0)
          (tuned-completion--show))
      (tuned-completion--quit)
      (when (tuned-completion--prefix-style-p)
        (tuned-completion--schedule)))))

(defun tuned-completion--auto-p ()
  "Non-nil when point is after a prefix the `prefix' style may complete."
  (let ((bounds (tuned-completion--prefix-bounds)))
    (when bounds
      (let* ((beg (car bounds))
             (prefix (buffer-substring-no-properties beg (point))))
        (and (>= (length prefix) tuned-completion-auto-prefix)
             (string-match-p "[[:alnum:]]" prefix)
             (not (string-match-p "\\cc" prefix)))))))

(defun tuned-completion--schedule ()
  "Open the preview after a short idle pause."
  (when tuned-completion--timer
    (cancel-timer tuned-completion--timer))
  (setq tuned-completion--pending (list (current-buffer) (point)))
  (setq tuned-completion--timer
        (run-with-idle-timer tuned-completion-auto-delay nil
                             #'tuned-completion--auto-show)))

(defun tuned-completion--auto-show ()
  "Open the preview if the style wants it and the buffer and point are unchanged."
  (when tuned-completion--timer
    ;; Harmless when the idle timer itself is calling us; it keeps a direct
    ;; call (tests, M-x) from leaving a second timer behind.
    (cancel-timer tuned-completion--timer))
  (setq tuned-completion--timer nil)
  (let ((pending tuned-completion--pending))
    (setq tuned-completion--pending nil)
    (when (and pending
               (buffer-live-p (car pending))
               (eq (car pending) (current-buffer))
               (= (cadr pending) (point))
               (bound-and-true-p tuned-completion-mode)
               (tuned-completion--prefix-style-p)
               (not tuned-completion--session)
               (not buffer-read-only)
               (not (tuned-completion--excluded-mode-p))
               (tuned-completion--word-char-p (char-before))
               (not (tuned-completion--cjk-word-char-p (char-before)))
               (tuned-completion--auto-p))
      (tuned-completion--start 'next t))))

(defun tuned-completion--post-self-insert ()
  "Narrow the menu after a typed character, or schedule the prefix preview.
The hook stays installed between sessions only in the `prefix' style; the
other styles install it when a session starts."
  (let ((session tuned-completion--session)
        (char (char-before)))
    (cond
     ((null session)
      (when (and char
                 (tuned-completion--prefix-style-p)
                 (not (tuned-completion--excluded-mode-p))
                 (tuned-completion--word-char-p char)
                 (not (tuned-completion--cjk-word-char-p char))
                 (tuned-completion--auto-p))
        (tuned-completion--schedule)))
     ((tuned-completion--excluded-mode-p)
      (tuned-completion--quit))
     ((not (and char (tuned-completion--word-char-p char)))
      ;; A space or punctuation ends the word: close a stale menu.
      (tuned-completion--quit))
     ((tuned-completion--cjk-word-char-p char)
      (tuned-completion--quit))
     (t
      (tuned-completion--refilter)))))

(defun tuned-completion--typing-p ()
  "Non-nil when the last command inserted text.
Modes such as Org remap `self-insert-command' to a command of their own
(`org-self-insert-command'), so the command before remapping counts as
typing too.  Otherwise the menu would close on the first character typed
into it instead of narrowing its candidates."
  (or (eq this-command 'self-insert-command)
      (eq this-original-command 'self-insert-command)))

(defun tuned-completion--post-command ()
  "Close the menu when a command other than completion or typing runs."
  (cond
   ((null tuned-completion--session)
    (remove-hook 'post-command-hook #'tuned-completion--post-command))
   ((or (tuned-completion--typing-p)
        (memq this-command
              '(evil-complete-next evil-complete-previous
                tuned-completion-tab
                tuned-completion-next tuned-completion-previous)))
    nil)
   (t
    (tuned-completion--quit))))

;; ============================================================
;; Mode and Evil integration
;; ============================================================
(defvar tuned-completion--evil-next-original nil
  "Evil's `evil-complete-next-func' before this mode replaced it.")

(defvar tuned-completion--evil-previous-original nil
  "Evil's `evil-complete-previous-func' before this mode replaced it.")

(defun tuned-completion--set-evil-funcs (enable)
  "Point Evil's C-n/C-p at this completion when ENABLE is non-nil."
  (when (boundp 'evil-complete-next-func)
    (if enable
        (progn
          (unless (eq evil-complete-next-func #'tuned-completion-next)
            (setq tuned-completion--evil-next-original evil-complete-next-func))
          (unless (eq evil-complete-previous-func #'tuned-completion-previous)
            (setq tuned-completion--evil-previous-original
                  evil-complete-previous-func))
          (setq evil-complete-next-func #'tuned-completion-next
                evil-complete-previous-func #'tuned-completion-previous))
      (when (eq evil-complete-next-func #'tuned-completion-next)
        (setq evil-complete-next-func tuned-completion--evil-next-original))
      (when (eq evil-complete-previous-func #'tuned-completion-previous)
        (setq evil-complete-previous-func
              tuned-completion--evil-previous-original)))))

;;;###autoload
(define-minor-mode tuned-completion-mode
  "Vim-like in-buffer completion with a small menu.
`tuned-completion-style' decides which gesture starts it: C-n/C-p (vim),
also TAB (tab), or an automatic preview after a prefix (prefix).  In Evil
C-n and C-p are already the completion keys.  While the menu is open, the
mode's hooks narrow it as you type."
  :global t
  :lighter nil
  :group 'tuned-completion
  (if tuned-completion-mode
      (tuned-completion--set-evil-funcs t)
    (tuned-completion--quit)
    (tuned-completion--set-evil-funcs nil))
  (tuned-completion--apply-style))

;; If the mode was enabled before Evil loaded, install the keys now.  Keep
;; Evil's own commands, their `:repeat change' and the minibuffer variants;
;; only the in-buffer completion function changes.
(with-eval-after-load 'evil
  (when tuned-completion-mode
    (tuned-completion--set-evil-funcs t)))

;;; ============================================================
;;; completion-at-point (C-M-i) in ivy
;;; ============================================================
;; The menu above is this module's own.  `completion-at-point' (C-M-i, and the
;; Evil C-x C-f file names) still lists in ivy; these fix ivy 0.15 there.

(declare-function ivy-completion-in-region "ivy" (start end collection &optional predicate))
(defvar ivy--all-candidates)

(defun tuned-completion--candidates (start end collection predicate)
  "Return (BASE . CANDIDATES) for the text from START to END in COLLECTION.
BASE is where the completed part starts: a file source completes only the
last part of a path.  CANDIDATES are plain strings, without duplicates."
  (let* ((string (buffer-substring-no-properties start end))
         (all (completion-all-completions string collection predicate
                                          (- end start)))
         (last (last all))
         (base (or (and (consp last) (cdr last)) 0)))
    (when (consp last) (setcdr last nil))
    (cons (+ start base)
          (delete-dups (mapcar #'substring-no-properties all)))))

(defun tuned-completion-in-region (start end collection &optional predicate)
  "List in ivy the candidates COLLECTION gives for the text from START to END.
The candidates are worked out here and ivy gets the list.  Given the
collection itself in an Emacs Lisp buffer, ivy 0.15 asks it again for every
candidate of an empty prefix, which drops the words the other sources
found (cape's dabbrev), and anchors the input with a \"^\".  PREDICATE
filters the candidates, as in `completion-in-region'."
  (pcase-let ((`(,base . ,candidates)
               (tuned-completion--candidates start end collection predicate)))
    (if candidates
        (ivy-completion-in-region base end candidates)
      (unless completion-fail-discreetly
        (minibuffer-message "No matches"))
      nil)))

(defun tuned-completion--drop-anchor (args)
  "Drop the \"^\" ivy put before typed text that matched no candidate.
ARGS are those of `ivy-completion-in-region-action'.  In an Emacs Lisp
buffer ivy starts the input with \"^\"; when RET takes the input itself,
the anchor would be inserted into the buffer with it."
  (let ((text (car args)))
    (if (and (stringp text)
             (string-prefix-p "^" text)
             (not (member text ivy--all-candidates)))
        (cons (substring text 1) (cdr args))
      args)))

(with-eval-after-load 'ivy
  (advice-add 'ivy-completion-in-region-action :filter-args
              #'tuned-completion--drop-anchor)
  ;; `ivy-mode' made ivy the list of `completion-at-point' (C-M-i); this
  ;; version gives it the candidates instead of the table.
  (when (eq completion-in-region-function #'ivy-completion-in-region)
    (setq completion-in-region-function #'tuned-completion-in-region)))

(provide 'tuned-completion)
;;; tuned-completion.el ends here
