;;; tuned-panel.el --- a side panel with tabs for the tool buffers -*- lexical-binding: t; -*-

;; Author: Xueliang Zhong
;; Version: 0.1.0
;; Package-Requires: ((emacs "30.1") (tuned-windows "0.1.0"))
;; Keywords: windows, convenience

;;; Commentary:

;; Dired, the Git status and the tagbar are tools, not the files being
;; edited; so are the shell and *tuned-scratch* when `tuned-eshell' and
;; `tuned-scratch-buffer' open them.  The stock `eshell' and `scratch-buffer'
;; are left alone.  With `tuned-panel-mode' on the tools share one panel on the
;; right of the frame, as the side panel of Claude Code does, and the source
;; windows keep the rest of the frame; `tuned-panel-side' can put it on the
;; left, at the top or at the bottom instead, and in the panel Evil's C-w H,
;; J, K and L move it to that side for the session.  Their keys are the same in the panel as anywhere: Dired's
;; l opens and h goes up a folder on either side.
;;
;; The panel is a side window `tuned-panel-width' wide (`tuned-panel-height'
;; high at the top or bottom).  Splitting the source windows never moves it,
;; and `display-buffer' never puts a file in it.  Its top line is a tab line (Emacs's own `tab-line-mode') with one tab per live
;; tool buffer, so a click switches between them, and the x on the selected
;; tab closes it (kills its buffer); see `tuned-panel-close-button'.  C-<tab>
;; and C-S-<tab> (or C-<next> and C-<prior>), or gt and gT in Evil's normal
;; state, switch tabs from the keyboard, and C-t opens a new tab, as in
;; Chrome on Windows (its C-w would take Evil's window keys, C-w h from the
;; panel to the source window among them).  The + at the end of the tab line
;; opens a page in the panel, as the new tab of the Claude app does: every
;; tool the panel can show,
;; with the keys that open it.  RET or a click opens the tool, which takes
;; the page's place.  The tools are `tuned-panel-tools'.  SPC .
;; (`tuned-panel-toggle') hides the panel and brings it back with the tab last
;; shown.  A Dired listing in the narrow panel shows the file names only;
;; `(' shows the details again.  Which buffers count as tools is
;; `tuned-panel-roles', a list of `tuned-windows' roles.
;;
;; The panel follows the window policy of `tuned-windows': every command that
;; shows a tool buffer through `display-buffer' or the policy's functions puts
;; it in the panel.  A tool buffer that ends up in a source window anyway (a
;; buffer switch, say) is moved to the panel, and a file that ends up in the
;; panel is moved to a source window, so the two never mix.  When the buffer a
;; tab shows is killed, the panel shows another tab, or closes when it was the
;; last one.
;;
;; The mode is off by default; with it off, windows behave as `tuned-windows'
;; describes.

;;; Code:

(require 'seq)
(require 'tab-line)
(require 'tuned-windows)
(require 'tuned-help) ; the ? key on the launcher page

(defgroup tuned-panel nil
  "A side panel with tabs for the tool buffers."
  :group 'tuned-windows
  :prefix "tuned-panel-")

(defcustom tuned-panel-roles '(dired git-status tagbar)
  "Window roles whose buffers are shown in the panel, in tab order.
The roles are the symbols `tuned-windows-buffer-role' returns.  A buffer
that its own command pins with `tuned-panel-pin' is a tab too, whatever
its role; the shell and *scratch* are pinned that way."
  :type '(repeat symbol)
  :group 'tuned-panel)

(defcustom tuned-panel-side 'right
  "Side of the frame the panel is on: `right', as in Claude Code, `left',
`top' or `bottom'.  A panel on the left or right is `tuned-panel-width'
wide, one at the top or bottom `tuned-panel-height' high.  The tools keep
their keys on every side: Dired's l opens and h goes up."
  :type '(choice (const right) (const left) (const top) (const bottom))
  :group 'tuned-panel)

(defcustom tuned-panel-height 0.3
  "Height of a panel at the top or bottom of the frame.
A fraction of the frame height, or a number of lines."
  :type '(choice (float :tag "Fraction of the frame")
                 (integer :tag "Lines"))
  :group 'tuned-panel)

(defcustom tuned-panel-width 0.4
  "Width of a panel on the left or right of the frame.
A fraction of the frame width, or a number of columns."
  :type '(choice (float :tag "Fraction of the frame")
                 (integer :tag "Columns"))
  :group 'tuned-panel)

(defcustom tuned-panel-tools
  '((dired "Dired" tuned-panel-dired)
    (git-status "Git status" tuned-git-status)
    (tagbar "Tags" tuned-tagbar-toggle)
    (eshell "Shell" tuned-eshell)
    (scratch "Scratch" tuned-scratch-buffer)
    (jobs "Jobs" tuned-jobs)
    (doctor "Doctor" tuned-doctor)
    (byte-compile "Byte Compile" tuned-byte-compile-selection)
    (native-compile "Native Compile" tuned-native-compile-selection))
  "The tools the + on the panel's tab line offers, as (ROLE LABEL COMMAND).
ROLE is the `tuned-windows' role of the tool's buffers: when one is open,
choosing the tool shows its tab; otherwise COMMAND runs, from the source
window, and opens it.  The list shows the keys bound to each COMMAND, so a
configuration that opens a tool with a command of its own names that
command here."
  :type '(repeat (list (symbol :tag "Role")
                       (string :tag "Label")
                       (function :tag "Command")))
  :group 'tuned-panel)

(defcustom tuned-panel-multiple-roles '(eshell)
  "Roles that the + page opens afresh each time, instead of showing the open one.
A shell is one of several: choosing Shell on the + page makes another, as
`tuned-eshell' does, while the other tools show the tab they already have."
  :type '(repeat symbol)
  :group 'tuned-panel)

(defcustom tuned-panel-close-button 'selected
  "Which panel tabs show an x that closes them.
`selected' shows it on the selected tab only, so four tabs still fit the
narrow panel; click a tab, then its x.  t shows it on every tab, which
makes the tab line scroll once the tabs no longer fit.  nil shows none."
  :type '(choice (const :tag "On the selected tab" selected)
                 (const :tag "On every tab" t)
                 (const :tag "None" nil))
  :group 'tuned-panel)

(defvar tuned-panel--last nil
  "The tool buffer the panel showed last, shown again when it reopens.")

(defvar tuned-panel-mode) ; defined at the end, read by the fixes before it

;;; Which buffers are tools

(defconst tuned-panel--launcher-name "*tuned-panel*"
  "Name of the page the + opens in the panel.")

(defun tuned-panel--launcher-p (buffer)
  "Non-nil when BUFFER is the live launcher page."
  (and (buffer-live-p buffer)
       (eq (buffer-local-value 'major-mode buffer) 'tuned-panel-launcher-mode)))

(defvar tuned-panel--pins nil
  "Buffers that their own commands pinned as tabs, as (BUFFER ROLE LABEL).
A pinned buffer is a tab while it lives, whatever its mode.  The window
policy does not move it, so the stock `eshell' and `scratch-buffer' keep
their windows.")

(defun tuned-panel-pin (buffer role label)
  "Make BUFFER a tab of the panel, of ROLE, labelled LABEL.  Return BUFFER.
A tool command calls this before it shows BUFFER in the panel."
  (setq tuned-panel--pins
        (cons (list buffer role label)
              (seq-remove (lambda (pin)
                            (or (eq (car pin) buffer)
                                (not (buffer-live-p (car pin)))))
                          tuned-panel--pins)))
  buffer)

(defun tuned-panel--pin (buffer)
  "Return BUFFER's pin, (BUFFER ROLE LABEL), or nil."
  (assq buffer tuned-panel--pins))

(defun tuned-panel--role (buffer)
  "Return the panel role of BUFFER: its pin's role, else its window role."
  (or (nth 1 (tuned-panel--pin buffer))
      (tuned-windows-buffer-role buffer)))

(defun tuned-panel-buffer-p (buffer)
  "Non-nil when BUFFER is a live buffer the window policy puts in the panel:
a tool of `tuned-panel-roles', or the launcher page the + opens."
  (and (buffer-live-p buffer)
       (or (memq (tuned-panel--role buffer) tuned-panel-roles)
           (tuned-panel--launcher-p buffer))))

(defun tuned-panel--tab-p (buffer)
  "Non-nil when BUFFER is a tab of the panel: a tool, or a pinned buffer."
  (and (buffer-live-p buffer)
       (or (tuned-panel-buffer-p buffer)
           (and (tuned-panel--pin buffer) t))))

(defun tuned-panel--rank (buffer)
  "Return BUFFER's place in the tab order: its role's, or last for the page."
  (or (seq-position tuned-panel-roles (tuned-panel--role buffer))
      (length tuned-panel-roles)))

(defun tuned-panel--buffers ()
  "Return the live tool buffers, in the order of `tuned-panel-roles'.
Buffers of one role are in the order of their names, so the tabs do not
move when a buffer is selected.  Hidden buffers, whose names start with a
space, are left out."
  (let ((buffers (seq-filter
                  (lambda (buffer)
                    (and (tuned-panel--tab-p buffer)
                         (not (string-prefix-p " " (buffer-name buffer)))))
                  (buffer-list))))
    (sort buffers
          (lambda (a b)
            (let ((ra (tuned-panel--rank a))
                  (rb (tuned-panel--rank b)))
              (if (= ra rb)
                  (string< (buffer-name a) (buffer-name b))
                (< ra rb)))))))

(defun tuned-panel--shell-label (buffer place buffers)
  "The tab label of the shell BUFFER: \"Shell\" and the folder it is in.
Its folder is its own `default-directory', which `cd' can change, so the
label follows it.  When other shells in BUFFERS, the tabs, are in the same
folder, this one is numbered from its *eshell<N>* name, so the tabs stay apart."
  (let* ((folder (buffer-local-value 'default-directory buffer))
         (siblings (seq-count
                    (lambda (other)
                      (and (eq (tuned-panel--role other) 'eshell)
                           (equal (buffer-local-value 'default-directory other)
                                  folder)))
                    (or buffers (list buffer))))
         (number (if (string-match "<\\([0-9]+\\)>\\'" (buffer-name buffer))
                     (match-string 1 (buffer-name buffer))
                   "1")))
    (if (> siblings 1)
        (format "Shell %s %s" place number)
      (concat "Shell " place))))

(defun tuned-panel--tab-name (buffer &optional buffers)
  "Return the tab label of BUFFER: what kind of tool it is, and on what.
The panel is narrow, so a label is short: Dired names its directory, which
changes as you move around; the Git status names its repository only when
BUFFERS, the tabs, hold more than one."
  (with-current-buffer buffer
    (let* ((role (tuned-panel--role buffer))
           (place (file-name-nondirectory (directory-file-name default-directory)))
           (same (seq-count (lambda (other) (eq (tuned-panel--role other) role))
                            (or buffers (list buffer))))
           (pin (tuned-panel--pin buffer)))
      (format " %s "
              (cond
               ((and pin (nth 2 pin)) (nth 2 pin))
               (t
                (pcase role
                  ('dired (concat "Dired " place))
                  ('git-status (if (> same 1) (concat "Git " place) "Git"))
                  ('tagbar "Tags")
                  ('eshell (tuned-panel--shell-label buffer place buffers))
                  (_ (if (tuned-panel--launcher-p buffer)
                         "New tab"
                       (buffer-name buffer))))))))))

;;; The panel window

(defvar tuned-panel--maximized nil
  "The window the panel fills, after `tuned-panel-maximize', or nil.
It is the frame's only window then, and it shows the panel's tabs.")

(defvar tuned-panel--maximized-previous nil
  "The buffer the source window showed before the panel filled the frame.")

(defvar tuned-panel--switching nil
  "Non-nil while the panel switches between its own tabs.
A maximized panel stays maximized then; another tool opened from outside
brings the side panel back.")

(defun tuned-panel-window (&optional frame)
  "Return the panel window of FRAME, or of the selected frame, or nil.
The panel is the window marked `tuned-panel'.  Should a command rebuild the
side windows without that mark, a side window that shows a panel buffer is
the panel: it is marked again and returned.  When the panel fills the frame,
that window is the panel."
  (let ((windows (window-list frame 'nomini)))
    (or (and (memq tuned-panel--maximized windows) tuned-panel--maximized)
        (seq-find (lambda (window) (window-parameter window 'tuned-panel)) windows)
        (and (bound-and-true-p tuned-panel-mode)
             (when-let* ((window (seq-find
                                  (lambda (window)
                                    (and (window-parameter window 'window-side)
                                         (tuned-panel--tab-p (window-buffer window))))
                                  windows)))
               (set-window-parameter window 'tuned-panel t)
               window)))))

(defvar-keymap tuned-panel-buffer-mode-map
  :doc "Keys of a tool buffer while it has the panel's tab line.
They are Chrome's tab keys on Windows and Linux: C-<tab> and C-S-<tab> or
C-<next> and C-<prior> switch tabs, and C-t opens a new tab (the + page).
Chrome's closing keys are left out: C-w starts Evil's window keys, such as
C-w h from the panel to the source window, and C-<f4> is often a key of
its own; the x on the tab closes it."
  ;; C-<next> and C-<prior> first: `where-is-internal' lists the later
  ;; binding first, and the + page should show C-<tab> before them.
  "C-<next>" #'tuned-panel-next-tab
  "C-<prior>" #'tuned-panel-previous-tab
  "C-<tab>" #'tuned-panel-next-tab
  "C-S-<tab>" #'tuned-panel-previous-tab
  "C-<iso-lefttab>" #'tuned-panel-previous-tab
  "C-t" #'tuned-panel-new-tab
  ;; Evil's C-w H, J, K and L (and SPC w H...) move a window to a side of the
  ;; frame; a side window cannot move, so in the panel they move the panel.
  "<remap> <evil-window-move-far-left>" #'tuned-panel-move-left
  "<remap> <evil-window-move-far-right>" #'tuned-panel-move-right
  "<remap> <evil-window-move-very-top>" #'tuned-panel-move-top
  "<remap> <evil-window-move-very-bottom>" #'tuned-panel-move-bottom)

(declare-function dired-hide-details-mode "dired" (&optional arg))
(declare-function tuned-tagbar-close "tuned-tagbar" ())

(defun tuned-panel--close-tab (tab)
  "Close TAB, the tab whose x was clicked: kill its buffer.
The panel then shows another tab, or closes after its last one.  The
tagbar closes through `tuned-tagbar-close', which also stops following
its source buffer."
  (let ((buffer (if (bufferp tab) tab (alist-get 'buffer tab))))
    (when (buffer-live-p buffer)
      (if (and (eq (tuned-panel--role buffer) 'tagbar)
               (fboundp 'tuned-tagbar-close))
          (tuned-tagbar-close)
        (kill-buffer buffer)))))

(define-minor-mode tuned-panel-buffer-mode
  "The panel's tab line and tab keys, in one tool buffer."
  :keymap tuned-panel-buffer-mode-map
  (if tuned-panel-buffer-mode
      (progn
        (setq-local tab-line-tabs-function #'tuned-panel--buffers
                    tab-line-tab-name-function #'tuned-panel--tab-name
                    tab-line-close-button-show tuned-panel-close-button
                    tab-line-close-tab-function #'tuned-panel--close-tab
                    tab-line-new-button-show t
                    tab-line-new-tab-choice #'tuned-panel-new-tab
                    ;; tab-line draws the + only for the tab functions named
                    ;; here.
                    tab-line-new-button-functions
                    (cons #'tuned-panel--buffers
                          (default-value 'tab-line-new-button-functions)))
        (tab-line-mode 1)
        (setq-local tab-line-format '(:eval (tuned-panel--tab-line)))
        (add-hook 'kill-buffer-hook #'tuned-panel--before-kill nil t)
        ;; The panel is narrow: a Dired listing shows the file names only.
        ;; `(' shows the details again.
        (when (derived-mode-p 'dired-mode)
          (dired-hide-details-mode 1))
        ;; Evil reads a minor mode's state keys (gt, gT) only when its
        ;; keymaps are normalized.
        (when (fboundp 'evil-normalize-keymaps)
          (evil-normalize-keymaps)))
    (remove-hook 'kill-buffer-hook #'tuned-panel--before-kill t)
    (tab-line-mode -1)
    (kill-local-variable 'tab-line-format)
    (kill-local-variable 'tab-line-tabs-function)
    (kill-local-variable 'tab-line-tab-name-function)
    (kill-local-variable 'tab-line-close-button-show)
    (kill-local-variable 'tab-line-close-tab-function)
    (kill-local-variable 'tab-line-new-button-show)
    (kill-local-variable 'tab-line-new-tab-choice)
    (kill-local-variable 'tab-line-new-button-functions)))

;;; The expand button, after the + on the tab line

(declare-function golden-ratio "golden-ratio" (&optional arg))

(defun tuned-panel--natural-width ()
  "The width the panel has at its own size, in columns."
  (if (integerp tuned-panel-width)
      tuned-panel-width
    (round (* tuned-panel-width (frame-width)))))

(defun tuned-panel--expanded-p (panel)
  "Non-nil when PANEL is wider than its own size, however it got that way.
So the button is right after `tuned-panel-expand', golden-ratio or a drag."
  (and panel
       (> (window-width panel) (+ (tuned-panel--natural-width) 3))))

(defvar-keymap tuned-panel--expand-map
  :doc "Keys of the expand button on the tab line.
Tab-line buttons act on `down-mouse-1', as the tabs and the + do."
  "<tab-line> <down-mouse-1>" #'tuned-panel-expand)

(defun tuned-panel--expand-button ()
  "The expand button after the + on the panel's tab line.
It is a plain square, 口, to expand while the panel is at its own width;
a square with a bar through it, 日, to shrink back once `tuned-panel-expand'
has enlarged it."
  (propertize (if (tuned-panel--expanded-p (tuned-panel-window)) " ⊟ " " □ ")
              'face '(:inherit font-lock-keyword-face :weight bold)
              'keymap tuned-panel--expand-map
              'mouse-face 'tab-line-highlight
              'help-echo (if (tuned-panel--expanded-p (tuned-panel-window))
                             "Shrink the panel back to its width"
                           "Expand the panel to the golden ratio")))

(defun tuned-panel--tab-line ()
  "The panel's tab line: the tabs and the +, then the expand button."
  (append (tab-line-format) (list (tuned-panel--expand-button))))

(defun tuned-panel--before-kill ()
  "Show another tab before the panel's buffer is killed.
Emacs deletes a side window whose buffer is killed, which would close the
whole panel for one tab.  With no other tab, the panel closes."
  (when-let* ((window (tuned-panel-window))
              ((eq (window-buffer window) (current-buffer)))
              (next (seq-find (lambda (buffer) (not (eq buffer (current-buffer))))
                              (tuned-panel--buffers))))
    (tuned-panel-show next)))

(defun tuned-panel--setup (buffer)
  "Give BUFFER the panel's tab line, once."
  (with-current-buffer buffer
    (unless tuned-panel-buffer-mode
      (tuned-panel-buffer-mode 1))))

(defun tuned-panel--display-alist ()
  "Return the side-window alist that opens the panel on `tuned-panel-side'.
A panel on the left or right keeps its width; at the top or bottom, its
height."
  (let ((across (memq tuned-panel-side '(top bottom))))
    `((side . ,tuned-panel-side)
      (slot . 0)
      ,(if across
           (cons 'window-height tuned-panel-height)
         (cons 'window-width tuned-panel-width))
      (preserve-size . ,(if across '(nil . t) '(t . nil)))
      (window-parameters . ((tuned-panel . t))))))

(defun tuned-panel-show (buffer &optional select)
  "Show the tool BUFFER in the panel, creating the panel if needed.
Return the panel window.  With SELECT, select it.  A panel that fills the
frame goes back to its side first, unless the panel is switching its own tabs."
  (when (and (not tuned-panel--switching) (tuned-panel--maximized-p))
    (tuned-panel--unmaximize))
  (let ((window (or (tuned-panel-window)
                    (display-buffer-in-side-window
                     buffer (tuned-panel--display-alist)))))
    (set-window-parameter window 'tuned-panel t)
    (unless (eq (window-buffer window) buffer)
      (set-window-buffer window buffer))
    (tuned-panel--setup buffer)
    (when (tuned-panel--launcher-p buffer)
      ;; Drawn each time it is shown, so the keys and open tools are current.
      (with-current-buffer buffer
        (tuned-panel--launcher-render)))
    (setq tuned-panel--last buffer)
    (when select
      (select-window window))
    window))

(defun tuned-panel--window-for (buffer)
  "The `tuned-windows-panel-function' of the mode: the panel for a tool BUFFER.
Any other buffer shown while the panel fills the frame, such as a file opened
from the Git status, first puts the panel back at its side, so the buffer
gets the source window rather than a split of the panel; the panel stays
selected when it was.  It then returns nil and the window policy chooses."
  (cond
   ((tuned-panel-buffer-p buffer)
    (tuned-panel-show buffer))
   ((and (tuned-panel--maximized-p) (not (tuned-panel--tab-p buffer)))
    (let ((selected (eq (selected-window) tuned-panel--maximized)))
      (tuned-panel-show (tuned-panel--unmaximize) selected))
    nil)))

;;; The + button: every tool, with the keys that open it

(declare-function tuned-dired "tuned-dired" (directory))
(defvar tuned-leader-map)

;;;###autoload
(defun tuned-panel-dired ()
  "Open Dired on the current buffer's directory; with the mode on, in the panel."
  (interactive)
  (tuned-dired default-directory))

;; The shell and *scratch* tools: their commands live in their own files, which
;; load when first called.
(autoload 'tuned-eshell "tuned-eshell"
  "Open the shell as a tab of the panel, or as `eshell' does without the panel." t)
(autoload 'tuned-scratch-buffer "tuned-scratch-buffer"
  "Show *scratch* as a tab of the panel, or in the selected window without it." t)

(defun tuned-panel--key-label (key)
  "Return KEY, a `key-description', as a keyboard labels it.
<f9> reads F9, <tab> Tab, <next> PgDn and <prior> PgUp; on macOS, where
Command is the super modifier, s-. reads ⌘."
  (let ((label key))
    (dolist (pair '(("<f\\([0-9]+\\)>" . "F\\1") ("<tab>" . "Tab")
                    ("<next>" . "PgDn") ("<prior>" . "PgUp")))
      (setq label (replace-regexp-in-string (car pair) (cdr pair) label)))
    (if (eq system-type 'darwin)
        (replace-regexp-in-string "\\(\\`\\|[- ]\\)s-" "\\1⌘" label)
      label)))

(declare-function evil-get-auxiliary-keymap "evil-core" (map state &optional create ignore-parent))

(defun tuned-panel--keys (command &optional map)
  "Return the keys bound to COMMAND, as strings: global keys, then SPC keys.
With MAP, the keys come from MAP and its keymap for Evil's normal state
instead, as for the tab keys of the panel buffers.  At most three are
given, enough to show how to open a tool."
  (let ((keys
         (if map
             (mapcar #'key-description
                     (where-is-internal
                      command
                      (delq nil (list map
                                      (and (fboundp 'evil-get-auxiliary-keymap)
                                           (evil-get-auxiliary-keymap map 'normal))))))
           (append
            (mapcar #'key-description
                    (where-is-internal command (list (current-global-map))))
            (and (boundp 'tuned-leader-map)
                 (mapcar (lambda (key) (concat "SPC " (key-description key)))
                         (where-is-internal command (list tuned-leader-map))))))))
    (mapcar #'tuned-panel--key-label
            (seq-take
             (seq-remove (lambda (key)
                           ;; Menus, remaps, system events (frames, focus,
                           ;; touch) and Evil's state keymaps stored in the
                           ;; map are not keys anyone presses.
                           (string-match-p
                            "menu-bar\\|remap\\|mouse\\|wheel\\|touch\\|frame\\|focus\\|-event>\\|-state>"
                            key))
                         (delete-dups keys))
             3))))

(defun tuned-panel--tool-buffer (role)
  "Return an open tool buffer of ROLE, or nil."
  (seq-find (lambda (buffer) (eq (tuned-panel--role buffer) role))
            (tuned-panel--buffers)))

(defun tuned-panel--open-tool (tool)
  "Show TOOL's tab when it is open; otherwise run its command to open it.
The command runs from the source window, so a command that starts from the
current file, such as an eshell in the file's directory, starts from it."
  (pcase-let ((`(,role ,_label ,command) tool))
    (if-let* ((buffer (and (not (memq role tuned-panel-multiple-roles))
                           (tuned-panel--tool-buffer role))))
        (tuned-panel-show buffer t)
      (when-let* ((source (tuned-panel--source-window)))
        (select-window source))
      (call-interactively command))))

;;; The launcher page

(defvar-keymap tuned-panel-launcher-mode-map
  :doc "Keys of the launcher page."
  :parent special-mode-map
  "RET" #'tuned-panel-launcher-open
  "<return>" #'tuned-panel-launcher-open
  "q" #'tuned-panel-launcher-close)

(declare-function hl-line-mode "hl-line" (&optional arg))

(define-derived-mode tuned-panel-launcher-mode special-mode "Panel"
  "The page the + opens in the panel: every tool, with the keys that open it.
RET or a click opens the tool on the line, which takes the page's place;
q closes the page."
  (setq-local truncate-lines t)
  (hl-line-mode 1))
(tuned-help-bind tuned-panel-launcher-mode-map)

(tuned-help-define-menu tuned-panel-launcher-mode
  ("Tools"
   ("RET" "Open the tool on this line" tuned-panel-launcher-open)))

(defun tuned-panel--launcher-lines ()
  "Return the launcher's lines, as (LABEL KEYS OPEN ACTION).
ACTION is a tool of `tuned-panel-tools', `next' for the line that cycles
through the tabs, or `hide' for the last line."
  (append
   (mapcar (lambda (tool)
             (list (nth 1 tool) (tuned-panel--keys (nth 2 tool))
                   (and (tuned-panel--tool-buffer (nth 0 tool)) t) tool))
           tuned-panel-tools)
   (list (list "Cycle through tabs"
               (tuned-panel--keys #'tuned-panel-next-tab tuned-panel-buffer-mode-map)
               nil 'next)
         (list "Hide the panel" (tuned-panel--keys #'tuned-panel-toggle) nil 'hide))))

(defface tuned-panel-launcher-title
  '((t :inherit font-lock-keyword-face :weight bold :height 1.2))
  "Face for the title of the launcher page."
  :group 'tuned-panel)

(defface tuned-panel-launcher-section
  '((t :inherit font-lock-comment-face :weight bold))
  "Face for the section headings of the launcher page."
  :group 'tuned-panel)

(defface tuned-panel-launcher-label
  '((t :inherit default :weight semi-bold))
  "Face for the name of a tool on the launcher page."
  :group 'tuned-panel)

(defvar tuned-tagbar-nerd-font) ; tuned-tagbar: the Nerd Font family it uses

(defconst tuned-panel--launcher-icons
  '((dired "\xf07b" "▤" font-lock-type-face)
    (git-status "\xf1d3" "±" font-lock-string-face)
    (tagbar "\xf02c" "≡" font-lock-function-name-face)
    (eshell "\xf120" "❯" font-lock-keyword-face)
    (scratch "\xf040" "✎" font-lock-doc-face)
    (next "\xf0ec" "⇄" font-lock-constant-face)
    (hide "\xf070" "◧" font-lock-comment-face))
  "Icons of the launcher lines, as (KIND NERD-FONT UNICODE FACE).
The Nerd Font glyph is used when the font is installed, as the tagbar does;
the Unicode symbol otherwise.  FACE gives each line its own colour.")

(defun tuned-panel--nerd-font ()
  "Return the Nerd Font family to draw icons with, or nil when it is missing."
  (let ((family (if (boundp 'tuned-tagbar-nerd-font)
                    tuned-tagbar-nerd-font
                  "Symbols Nerd Font Mono")))
    (and (display-graphic-p)
         (find-font (font-spec :family family))
         family)))

(defun tuned-panel--launcher-icon (kind nerd)
  "Return the coloured icon for KIND, a role or `next' or `hide'.
NERD is the Nerd Font family, or nil for the Unicode symbol."
  (let ((icon (or (assq kind tuned-panel--launcher-icons)
                  '(nil "\xf111" "•" font-lock-comment-face))))
    (if nerd
        (propertize (nth 1 icon) 'face (list (list :family nerd) (nth 3 icon)))
      (propertize (nth 2 icon) 'face (nth 3 icon)))))

(defun tuned-panel--keycaps (keys)
  "Return KEYS drawn as keycaps, in the face `C-h k' draws keys with."
  (mapconcat (lambda (key) (propertize key 'face 'help-key-binding)) keys " "))

(defun tuned-panel--launcher-insert-line (line width margin nerd)
  "Insert LINE, (LABEL KEYS OPEN ACTION), as one row of the page.
The icon and the name are on the left, the keycaps on the right edge of
WIDTH, MARGIN from both sides; NERD is the Nerd Font family, or nil."
  (pcase-let ((`(,label ,keys ,open ,action) line))
    (let* ((kind (if (consp action) (car action) action))
           (icon (tuned-panel--launcher-icon kind nerd))
           (state (if open (propertize " ●" 'face 'success 'help-echo "Open") ""))
           (right (tuned-panel--keycaps keys))
           (gap (max 2 (- width (* 2 margin) (string-width icon) 2
                          (string-width label) (string-width state)
                          (string-width right)))))
      (insert (make-string margin ?\s) icon "  ")
      (insert-text-button label
                          'face 'tuned-panel-launcher-label
                          'mouse-face 'highlight
                          'follow-link t
                          'help-echo "Open this tool"
                          'tuned-panel-action action
                          'action #'tuned-panel--launcher-button)
      (insert state (make-string gap ?\s) right "\n\n"))))

(defun tuned-panel--launcher-render ()
  "Draw the launcher page for the width of its window.
A title, then the tools and the tab keys in two sections: each line has a
coloured icon and a name on the left, its keys as keycaps on the right, as
the new-tab page of the Claude app; a tool already open has a green dot."
  (let* ((inhibit-read-only t)
         (window (get-buffer-window (current-buffer)))
         (width (if window (window-body-width window) 40))
         (margin 3)
         (nerd (tuned-panel--nerd-font))
         (lines (tuned-panel--launcher-lines))
         (tools (seq-filter (lambda (line) (consp (nth 3 line))) lines))
         (others (seq-remove (lambda (line) (consp (nth 3 line))) lines)))
    (erase-buffer)
    (insert "\n" (make-string margin ?\s)
            (propertize "Tuned Panel" 'face 'tuned-panel-launcher-title) "\n"
            (make-string margin ?\s)
            (propertize "Open a tool, or move between the tabs" 'face 'shadow)
            "\n\n")
    (insert (make-string margin ?\s)
            (propertize "TOOLS" 'face 'tuned-panel-launcher-section) "\n\n")
    (dolist (line tools)
      (tuned-panel--launcher-insert-line line width margin nerd))
    (insert (make-string margin ?\s)
            (propertize "TABS" 'face 'tuned-panel-launcher-section) "\n\n")
    (dolist (line others)
      (tuned-panel--launcher-insert-line line width margin nerd))
    ;; The cursor starts on the first tool's name, in the window too: a
    ;; window keeps its own point.
    (goto-char (or (next-button (point-min)) (point-min)))
    (when window
      (set-window-point window (point)))))

(defun tuned-panel--launcher-run (action)
  "Do the launcher ACTION: open a tool in the page's place, or hide the panel.
The `next' action shows the next tab and keeps the page among the tabs."
  (if (eq action 'next)
      (tuned-panel-next-tab)
    (tuned-panel--launcher-run-and-close action)))

(defun tuned-panel--launcher-run-and-close (action)
  "Close the launcher page, then open the tool ACTION, or hide the panel."
  (let ((launcher (get-buffer tuned-panel--launcher-name)))
    ;; The page goes first: the panel then shows another tab, or closes,
    ;; and the tool opens in it as it would from anywhere.
    (when (buffer-live-p launcher)
      (kill-buffer launcher))
    (if (eq action 'hide)
        (when-let* ((window (tuned-panel-window)))
          (delete-window window))
      (tuned-panel--open-tool action))))

(defun tuned-panel--launcher-button (button)
  "Run the launcher action of BUTTON."
  (tuned-panel--launcher-run (button-get button 'tuned-panel-action)))

(defun tuned-panel-launcher-open ()
  "Open the tool on this line of the launcher page."
  (interactive)
  (let ((button (or (button-at (point))
                    ;; The name follows an icon: find the line's button.
                    (save-excursion
                      (let ((next (next-button (line-beginning-position))))
                        (and next (<= next (line-end-position)) next))))))
    (unless button
      (user-error "No tool on this line"))
    (button-activate button)))

(defun tuned-panel-launcher-close ()
  "Close the launcher page; the panel shows another tab, or closes."
  (interactive)
  (kill-buffer (current-buffer)))

;;;###autoload
(defun tuned-panel-new-tab ()
  "Open the launcher page in the panel: the + on the panel's tab line.
The page lists every tool in `tuned-panel-tools', the keys that open it
and whether it is open already.  Choosing an open tool shows its tab;
choosing another opens it."
  (interactive)
  (let ((buffer (get-buffer-create tuned-panel--launcher-name)))
    (with-current-buffer buffer
      (unless (derived-mode-p 'tuned-panel-launcher-mode)
        (tuned-panel-launcher-mode)))
    (tuned-panel-show buffer t)))

;;; Commands

(defun tuned-panel--step (n)
  "Show the tab N tabs after the one the panel shows, wrapping around."
  (let* ((window (or (tuned-panel-window)
                     (user-error "The panel is not open: SPC . opens it")))
         (tabs (tuned-panel--buffers))
         (index (or (seq-position tabs (window-buffer window)) 0)))
    (when tabs
      (let ((tuned-panel--switching t))
        (tuned-panel-show (nth (mod (+ index n) (length tabs)) tabs)
                          (eq (selected-window) window))))))

;;;###autoload
(defun tuned-panel-next-tab (&optional n)
  "Show the next tab of the panel, or the Nth next."
  (interactive "p")
  (tuned-panel--step (or n 1)))

;;;###autoload
(defun tuned-panel-previous-tab (&optional n)
  "Show the previous tab of the panel, or the Nth previous."
  (interactive "p")
  (tuned-panel--step (- (or n 1))))

;;;###autoload
(defun tuned-panel-move (side)
  "Move the panel to SIDE of the frame: `left', `right', `top' or `bottom'.
It keeps the tab it shows, and the selection.  The side lasts for the
session; set `tuned-panel-side' to keep it."
  (interactive (list (intern (completing-read "Move the panel to: "
                                              '("left" "right" "top" "bottom")
                                              nil t))))
  (setq tuned-panel-side side)
  (when (tuned-panel--maximized-p)
    (tuned-panel--restore))
  (when-let* ((window (tuned-panel-window)))
    (let ((buffer (window-buffer window))
          (selected (eq (selected-window) window)))
      (delete-window window)
      (tuned-panel-show buffer selected))))

(defun tuned-panel-move-left ()
  "Move the panel to the left of the frame, as C-w H moves a window."
  (interactive)
  (tuned-panel-move 'left))

(defun tuned-panel-move-right ()
  "Move the panel to the right of the frame, as C-w L moves a window."
  (interactive)
  (tuned-panel-move 'right))

(defun tuned-panel-move-top ()
  "Move the panel to the top of the frame, as C-w K moves a window."
  (interactive)
  (tuned-panel-move 'top))

(defun tuned-panel-move-bottom ()
  "Move the panel to the bottom of the frame, as C-w J moves a window."
  (interactive)
  (tuned-panel-move 'bottom))

;;;###autoload
(defun tuned-panel-close-tab ()
  "Close the tab the panel shows, as its x does: kill the tab's buffer.
The panel then shows another tab, or closes after its last one."
  (interactive)
  (let ((window (or (tuned-panel-window)
                    (user-error "The panel is not open"))))
    (tuned-panel--close-tab (window-buffer window))))

;;;###autoload
(defun tuned-panel-expand ()
  "Enlarge the panel to the golden ratio of the frame, as `golden-ratio' does.
Called again on the expanded panel, it shrinks back to its own width.  The
source windows keep their selection: the panel is selected only while
golden-ratio resizes it."
  (interactive)
  (let ((panel (or (tuned-panel-window) (user-error "The panel is not open"))))
    (cond
     ((tuned-panel--maximized-p) (tuned-panel--restore))
     ((tuned-panel--expanded-p panel)
      (window-preserve-size panel t nil)
      (window-resize panel (- (tuned-panel--natural-width) (window-width panel)) t)
      (window-preserve-size panel t t))
     ((require 'golden-ratio nil t)
      (let ((origin (selected-window)))
        (select-window panel)
        (unwind-protect (golden-ratio 1)
          (when (window-live-p origin)
            (select-window origin)))))
     (t (user-error "golden-ratio is not installed")))
    (force-mode-line-update t)))

;;; The panel filling the frame

(defun tuned-panel--maximized-p ()
  "Non-nil while the panel fills the frame, as `tuned-panel-maximize' made it."
  (and (window-live-p tuned-panel--maximized)
       (not (window-parameter tuned-panel--maximized 'window-side))))

(defun tuned-panel-maximize ()
  "Make the panel fill the frame, its tabs kept.
Emacs cannot make a side window the frame's only window, so the panel's
buffer moves into the one source window, and the side window goes.
`tuned-panel-toggle' puts the side panel back."
  (interactive)
  (let ((panel (or (tuned-panel-window) (user-error "The panel is not open"))))
    (unless (tuned-panel--maximized-p)
      (let* ((buffer (window-buffer panel))
             (source (or (tuned-panel--source-window) (tuned-windows-new-window)))
             (previous (window-buffer source)))
        (delete-window panel)
        (dolist (window (window-list nil 'nomini))
          (unless (or (eq window source) (window-parameter window 'window-side))
            (ignore-errors (delete-window window))))
        (set-window-buffer source buffer)
        (set-window-parameter source 'tuned-panel t)
        (setq tuned-panel--maximized source
              tuned-panel--maximized-previous previous)
        (select-window source)))))

(defun tuned-panel--unmaximize ()
  "Give the frame back to the source window, and return the tab it showed.
The window goes back to the source buffer it showed before the panel filled
the frame.  The caller shows the panel at its side again."
  (let* ((window tuned-panel--maximized)
         (buffer (window-buffer window))
         (previous tuned-panel--maximized-previous))
    (setq tuned-panel--maximized nil
          tuned-panel--maximized-previous nil)
    (set-window-parameter window 'tuned-panel nil)
    (set-window-buffer window
                       (if (and previous (buffer-live-p previous)
                                (not (tuned-panel--tab-p previous)))
                           previous
                         (get-scratch-buffer-create)))
    buffer))

(defun tuned-panel--restore ()
  "Put the side panel back, showing the tab the panel had."
  (tuned-panel-show (tuned-panel--unmaximize) t))

(defun tuned-panel--delete-other-windows-around (orig &rest args)
  "With the panel selected, `delete-other-windows' makes the panel fill the frame."
  (if (and (bound-and-true-p tuned-panel-mode)
           (window-live-p (selected-window))
           (window-parameter (selected-window) 'window-side)
           (window-parameter (selected-window) 'tuned-panel))
      (tuned-panel-maximize)
    (apply orig args)))

(advice-add 'delete-other-windows :around #'tuned-panel--delete-other-windows-around)

;;;###autoload
(defun tuned-panel-toggle ()
  "Hide the panel, or show it again with the tab it showed last.
A panel that fills the frame goes back to its side."
  (interactive)
  (cond
   ((tuned-panel--maximized-p) (tuned-panel--restore))
   ((tuned-panel-window) (delete-window (tuned-panel-window)))
   (t
    (let ((buffer (if (tuned-panel--tab-p tuned-panel--last)
                      tuned-panel--last
                    (car (tuned-panel--buffers)))))
      (if buffer
          (tuned-panel-show buffer t)
        ;; No tool open yet: the launcher page shows how to open one.
        (tuned-panel-new-tab))))))

;;; Keeping tools in the panel and files out of it

(defvar tuned-panel--fix-timer nil
  "Pending check of the windows after a buffer change, or nil.")

(defun tuned-panel--source-window ()
  "Return the most recently used window that is not a side window."
  (car (sort (seq-remove (lambda (window) (window-parameter window 'window-side))
                         (window-list nil 'nomini))
             (lambda (a b) (> (window-use-time a) (window-use-time b))))))

(defun tuned-panel--fix-panel (window)
  "Make the panel WINDOW show a tool buffer again, if it shows another buffer.
A file put in the panel goes to a source window.  When the tool buffer was
killed and Emacs filled the window with another buffer, the panel shows
another tab, or closes when there is none."
  (let ((buffer (window-buffer window))
        (last tuned-panel--last))
    (cond
     ((and (eq window tuned-panel--maximized)
           (tuned-panel--maximized-p)
           (not (tuned-panel--tab-p buffer)))
      ;; A file came into the panel that fills the frame, as eshell's `vi'
      ;; does: the window is a source window again and keeps the file, and the
      ;; panel goes back to its side with the tab it had.
      (setq tuned-panel--maximized nil
            tuned-panel--maximized-previous nil)
      (set-window-parameter window 'tuned-panel nil)
      (when (tuned-panel--tab-p last)
        (tuned-panel-show last)))
     ((tuned-panel--tab-p buffer)
      (tuned-panel--setup buffer)
      (setq tuned-panel--last buffer))
     ((and (tuned-panel--tab-p last) (not (eq last buffer)))
      ;; Something showed a file here: give the panel its tab back and show
      ;; the file where files go.
      (let ((selected (eq (selected-window) window)))
        (set-window-buffer window last)
        (let ((target (or (tuned-panel--source-window)
                          (tuned-windows-new-window))))
          (set-window-buffer target buffer)
          (when selected
            (select-window target)))))
     ((tuned-panel--buffers)
      (tuned-panel-show (car (tuned-panel--buffers))))
     (t (ignore-errors (delete-window window))))))

(defun tuned-panel--fix-source-windows (panel)
  "Move tool buffers shown in source windows into the PANEL window.
The source window goes back to the buffer it showed before."
  (dolist (window (window-list nil 'nomini))
    (let ((buffer (window-buffer window)))
      (when (and (not (eq window panel))
                 (not (window-parameter window 'window-side))
                 (tuned-panel-buffer-p buffer))
        (let ((selected (eq (selected-window) window)))
          (switch-to-prev-buffer window)
          (when (eq (window-buffer window) buffer)
            ;; No other buffer to go back to: keep the window, empty.
            (set-window-buffer window (get-scratch-buffer-create)))
          (tuned-panel-show buffer selected))))))

(defun tuned-panel--fix ()
  "Keep tool buffers in the panel and every other buffer out of it."
  (setq tuned-panel--fix-timer nil)
  (when tuned-panel-mode
    (let ((panel (tuned-panel-window)))
      (when panel
        (tuned-panel--fix-panel panel))
      (tuned-panel--fix-source-windows (tuned-panel-window)))))

(defun tuned-panel--buffer-changed (_frame)
  "Check the windows after redisplay, once a window showed another buffer.
`window-buffer-change-functions' runs during redisplay, where windows must
not change; a zero-delay timer does the work after it."
  (unless (timerp tuned-panel--fix-timer)
    (setq tuned-panel--fix-timer (run-at-time 0 nil #'tuned-panel--fix))))

;;; golden-ratio

(defun tuned-panel--golden-ratio (orig &rest args)
  "Let golden-ratio, ORIG called with ARGS, resize the panel too.
The panel keeps its size while the source windows are split or balanced
\(its size is preserved), which also stopped golden-ratio from widening a
selected panel or narrowing it for a selected source window.  The size is
free while golden-ratio runs, and preserved again at the size it chose."
  (let ((panel (tuned-panel-window)))
    (if (not panel)
        (apply orig args)
      (let ((across (not (memq tuned-panel-side '(top bottom)))))
        (window-preserve-size panel across nil)
        (unwind-protect (apply orig args)
          (when (window-live-p panel)
            (window-preserve-size panel across t)
            ;; The expand button shows the panel's width: redraw it.
            (force-mode-line-update t)))))))

(with-eval-after-load 'golden-ratio
  (advice-add 'golden-ratio :around #'tuned-panel--golden-ratio))

;;; The + when the click comes from another window

(defvar tuned-panel--saved-new-tab-choice nil
  "The default `tab-line-new-tab-choice' before the mode replaced it.")

(defun tuned-panel--clicked-window ()
  "Return the window of the mouse event that ran this command, or nil."
  (and (consp last-nonmenu-event)
       (windowp (posn-window (event-start last-nonmenu-event)))
       (posn-window (event-start last-nonmenu-event))))

(defun tuned-panel--new-tab-choice ()
  "The default `tab-line-new-tab-choice' while the mode is on.
A click on a tab line does not select its window, and `tab-line-new-tab'
reads `tab-line-new-tab-choice' in the selected window's buffer, so the
panel buffers' own value is not seen when a source window is selected.
This looks at the window clicked instead: the panel's + lists the tools,
and any other tab line keeps the choice it had."
  (let ((window (or (tuned-panel--clicked-window) (selected-window))))
    (if (window-parameter window 'tuned-panel)
        (tuned-panel-new-tab)
      (let ((tab-line-new-tab-choice tuned-panel--saved-new-tab-choice))
        (tab-line-new-tab last-nonmenu-event)))))

;;; The mode

;;;###autoload
(define-minor-mode tuned-panel-mode
  "Show Dired, the Git status and the tagbar in a side panel, with the shell
and *scratch* of `tuned-eshell' and `tuned-scratch-buffer' as tabs.
The panel has a tab per tool buffer; see `tuned-panel'.  With the mode off,
windows follow `tuned-windows' alone."
  :global t
  :group 'tuned-panel
  (if tuned-panel-mode
      (progn
        (setq tuned-windows-panel-function #'tuned-panel--window-for)
        ;; Evil's C-w H, J, K and L in a source window hide the side windows
        ;; and rebuild them from their saved state, as `window-toggle-side-windows'
        ;; does; only the parameters named here are kept in that state.
        (add-to-list 'window-persistent-parameters '(tuned-panel . writable))
        (unless (eq (default-value 'tab-line-new-tab-choice)
                    #'tuned-panel--new-tab-choice)
          (setq tuned-panel--saved-new-tab-choice
                (default-value 'tab-line-new-tab-choice))
          (setq-default tab-line-new-tab-choice #'tuned-panel--new-tab-choice))
        (add-hook 'window-buffer-change-functions #'tuned-panel--buffer-changed))
    (setq tuned-windows-panel-function nil)
    (setq window-persistent-parameters
          (delete '(tuned-panel . writable) window-persistent-parameters))
    (when (eq (default-value 'tab-line-new-tab-choice) #'tuned-panel--new-tab-choice)
      (setq-default tab-line-new-tab-choice
                    (or tuned-panel--saved-new-tab-choice t)))
    (remove-hook 'window-buffer-change-functions #'tuned-panel--buffer-changed)
    (when-let* ((window (tuned-panel-window)))
      (set-window-parameter window 'tuned-panel nil))))

;;; Evil: gt and gT switch tabs; SPC . shows and hides the panel

(declare-function evil-define-key* "evil-core" (state keymap key def &rest bindings))
(declare-function evil-normalize-keymaps "evil-core" (&optional state))
(declare-function tuned-sk-bind "tuned-key-bindings" (map &rest specs))
(defvar tuned-leader-map)

(with-eval-after-load 'evil
  (evil-define-key* 'normal tuned-panel-launcher-mode-map
                    (kbd "q") #'tuned-panel-launcher-close)
  (evil-define-key* 'normal tuned-panel-buffer-mode-map
                    (kbd "g t") #'tuned-panel-next-tab
                    (kbd "g T") #'tuned-panel-previous-tab
                    ;; Evil's own C-t (back through the tag stack in normal
                    ;; state, indent in insert state) would win over the
                    ;; panel's otherwise.
                    (kbd "C-t") #'tuned-panel-new-tab)
  (evil-define-key* 'insert tuned-panel-buffer-mode-map
                    (kbd "C-t") #'tuned-panel-new-tab))

(with-eval-after-load 'tuned-key-bindings
  (tuned-sk-bind tuned-leader-map "." "panel" #'tuned-panel-toggle))

(provide 'tuned-panel)
;;; tuned-panel.el ends here
