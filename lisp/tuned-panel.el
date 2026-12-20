;;; tuned-panel.el --- side panels with tabs for the tool buffers -*- lexical-binding: t; -*-

;; Author: Xueliang Zhong
;; Version: 0.2.0
;; Package-Requires: ((emacs "30.1") (tuned-windows "0.1.0"))
;; Keywords: windows, convenience

;;; Commentary:

;; Dired, the Git status, the tagbar and the quickfix list are tools, not the
;; files being edited; so are the shell and *tuned-scratch* when
;; `tuned-eshell' and `tuned-scratch-buffer' open them.  The stock `eshell'
;; and `scratch-buffer' are left alone.  With `tuned-panel-mode' on the tools
;; live in panels at the edges of the frame, as the side bars of VS Code do,
;; and the source windows keep the rest:
;;
;;   left    Dired
;;   bottom  the quickfix list and the shell
;;   right   everything else: the Git status, the tagbar, *tuned-scratch*,
;;           the jobs, the Doctor, the compile selections and monitors
;;
;; `tuned-panel-layout' says which tools go to which panel, and in what tab
;; order; a tool it does not name goes to `tuned-panel-default-side'.  The
;; left and right panels take the full height of the frame and the bottom
;; one sits between them (`window-sides-vertical').  In a panel, Evil's C-w
;; H, J, K and L move the tab shown to the panel on that side, for the
;; session.  Their keys are the same in a panel as anywhere: Dired's l opens
;; and h goes up a folder.
;;
;; A panel is a side window `tuned-panel-width' wide (`tuned-panel-left-width'
;; on the left, `tuned-panel-height' high at the top or bottom).  Splitting
;; the source windows never moves it, and `display-buffer' never puts a file
;; in it.  Each panel's top line is a
;; tab line (Emacs's own `tab-line-mode') with one tab per live tool buffer
;; of that panel, so a click switches between them, and the x on the
;; selected tab closes it (kills its buffer); see `tuned-panel-close-button'.
;; C-<tab> and C-S-<tab> (or C-<next> and C-<prior>), or gt and gT in Evil's
;; normal state, switch the tabs of the panel, and C-t opens a new tab, as
;; in Chrome on Windows (its C-w would take Evil's window keys, C-w h from
;; the panel to the source window among them).  The + at the end of a tab
;; line opens a page in that panel, as the new tab of the Claude app does:
;; every tool the panels can show, grouped by panel, with the keys that open
;; it.  RET or a click opens the tool in its own panel, and the page goes.
;; The tools are `tuned-panel-tools'.  SPC . (`tuned-panel-toggle') hides
;; every panel and brings them back, each with the tab it showed last; SPC
;; o h, j, k and l show or hide the panel on one side.  A Dired listing in a
;; narrow panel shows the file names only; `(' shows the details again.
;; Which buffers the window policy moves into a panel is `tuned-panel-roles',
;; a list of `tuned-windows' roles.
;;
;; The panels follow the window policy of `tuned-windows': every command
;; that shows a tool buffer through `display-buffer' or the policy's
;; functions puts it in its panel.  A tool buffer that ends up in a source
;; window anyway (a buffer switch, say) is moved to its panel, and a file
;; that ends up in a panel is moved to a source window, so the two never mix.
;; When the buffer a tab shows is killed, its panel shows another of its
;; tabs, or closes when it was the last one.
;;
;; The mode is off by default; with it off, windows behave as `tuned-windows'
;; describes.

;;; Code:

(require 'seq)
(require 'tab-line)
(require 'tuned-windows)
(require 'tuned-help) ; the ? key on the launcher page

(defgroup tuned-panel nil
  "Side panels with tabs for the tool buffers."
  :group 'tuned-windows
  :prefix "tuned-panel-")

(defcustom tuned-panel-roles '(dired git-status tagbar quickfix)
  "Window roles whose buffers the window policy puts in a panel.
The roles are the symbols `tuned-windows-buffer-role' returns.  A buffer
that its own command pins with `tuned-panel-pin' is a tab too, whatever
its role; the shell and *tuned-scratch* are pinned that way.  Which panel a
tool goes to is `tuned-panel-layout'."
  :type '(repeat symbol)
  :group 'tuned-panel)

(defcustom tuned-panel-layout
  '((left dired)
    (bottom quickfix eshell async-compile)
    (right git-status tagbar scratch jobs doctor byte-compile native-compile))
  "Which tools each panel holds, as (SIDE ROLE...), in tab order.
SIDE is `left', `right', `top' or `bottom'; each ROLE is a role of
`tuned-panel-roles' or the role a tool command pins its buffer with.  A
tool whose role is in no entry goes to `tuned-panel-default-side'.  In a
panel, C-w H, J, K and L move a tool to another panel for the session."
  :type '(alist :key-type (choice (const left) (const right)
                                  (const top) (const bottom))
                :value-type (repeat symbol))
  :group 'tuned-panel)

(defcustom tuned-panel-default-side 'right
  "The panel of a tool that `tuned-panel-layout' does not name."
  :type '(choice (const right) (const left) (const top) (const bottom))
  :group 'tuned-panel)

(defconst tuned-panel--min-fraction 0.382
  "The least a panel is, as a fraction of the frame along its free axis.
It is 100% less 61.8%, so a panel never gets too small to read.  A panel
below it is grown back to its own size, see `tuned-panel--grow-small'.")

(defcustom tuned-panel-height 0.4
  "Height of a panel at the top or bottom of the frame.
A fraction of the frame height, or a number of lines.  A fraction should
be at least `tuned-panel--min-fraction', or the panel is grown back."
  :type '(choice (float :tag "Fraction of the frame")
                 (integer :tag "Lines"))
  :group 'tuned-panel)

(defconst tuned-panel--min-fraction-left 0.3
  "The least the left panel is, as a fraction of the frame width.
It is smaller than the others, so the left panel can give more room to
the source windows.")

(defcustom tuned-panel-width 0.4
  "Width of a panel on the right of the frame.
A fraction of the frame width, or a number of columns.  A fraction should
be at least `tuned-panel--min-fraction', or the panel is grown back."
  :type '(choice (float :tag "Fraction of the frame")
                 (integer :tag "Columns"))
  :group 'tuned-panel)

(defcustom tuned-panel-left-width 0.3
  "Width of the left panel, a fraction of the frame width or a number of columns.
A fraction should be at least `tuned-panel--min-fraction-left', or the
panel is grown back."
  :type '(choice (float :tag "Fraction of the frame")
                 (integer :tag "Columns"))
  :group 'tuned-panel)

(defcustom tuned-panel-tools
  '((dired "Dired" tuned-panel-dired)
    (tagbar "Tags" tuned-tagbar-toggle)
    (quickfix "Quickfix" tuned-quickfix-open)
    (eshell "Shell" tuned-eshell)
    (git-status "Git status" tuned-git-status)
    (scratch "Scratch" tuned-scratch-buffer)
    (jobs "Jobs" tuned-jobs)
    (doctor "Doctor" tuned-doctor)
    (byte-compile "Byte Compile" tuned-byte-compile-selection)
    (native-compile "Native Compile" tuned-native-compile-selection))
  "The tools the + on a panel's tab line offers, as (ROLE LABEL COMMAND).
ROLE is the `tuned-windows' role of the tool's buffers: when one is open,
choosing the tool shows its tab; otherwise COMMAND runs, from the source
window, and opens it.  The page groups the tools by the panel their ROLE
goes to, and shows the keys bound to each COMMAND, so a configuration that
opens a tool with a command of its own names that command here."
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

(defconst tuned-panel--sides '(left top bottom right)
  "The sides a panel can be on.")

(defvar tuned-panel--last nil
  "The tab each panel showed last, as (SIDE . BUFFER), shown when it reopens.")

(defvar tuned-panel--last-side nil
  "The side of the panel that showed a tab last.")

(defvar tuned-panel--moved nil
  "Roles that C-w H, J, K or L moved to another panel, as (ROLE . SIDE).
They win over `tuned-panel-layout' for the rest of the session.")

(defvar tuned-panel--hidden nil
  "The sides of the panels `tuned-panel-toggle' hid, to show them again.")

(defvar tuned-panel-mode) ; defined at the end, read by the fixes before it

;;; Which buffers are tools, and in which panel

(defconst tuned-panel--launcher-name "*tuned-panel*"
  "Name of the page the + opens in a panel.")

(defvar-local tuned-panel--page-side nil
  "On the launcher page: the side of the panel it was opened in.")
(put 'tuned-panel--page-side 'permanent-local t)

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
  "Make BUFFER a tab of the panel ROLE goes to, labelled LABEL.  Return BUFFER.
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
  "Non-nil when BUFFER is a live buffer the window policy puts in a panel:
a tool of `tuned-panel-roles', or the launcher page the + opens."
  (and (buffer-live-p buffer)
       (or (memq (tuned-panel--role buffer) tuned-panel-roles)
           (tuned-panel--launcher-p buffer))))

(defun tuned-panel--tab-p (buffer)
  "Non-nil when BUFFER is a tab of a panel: a tool, or a pinned buffer."
  (and (buffer-live-p buffer)
       (or (tuned-panel-buffer-p buffer)
           (and (tuned-panel--pin buffer) t))))

(defun tuned-panel--role-side (role)
  "Return the side of the panel ROLE's tools go to.
A move with C-w H, J, K or L wins, then `tuned-panel-layout', then
`tuned-panel-default-side'."
  (or (alist-get role tuned-panel--moved)
      (car (seq-find (lambda (entry) (memq role (cdr entry))) tuned-panel-layout))
      tuned-panel-default-side))

(defun tuned-panel--side-of (buffer)
  "Return the side of the panel BUFFER is a tab of.
The launcher page is in the panel it was opened in."
  (if (tuned-panel--launcher-p buffer)
      (or (buffer-local-value 'tuned-panel--page-side buffer)
          tuned-panel-default-side)
    (tuned-panel--role-side (tuned-panel--role buffer))))

(defun tuned-panel--rank (buffer)
  "Return BUFFER's place in its panel's tab order, as (SIDE-RANK . RANK).
RANK is its role's place in the panel's entry of `tuned-panel-layout';
roles it does not list, and the page, come last."
  (let* ((side (tuned-panel--side-of buffer))
         (sides (append (mapcar #'car tuned-panel-layout) tuned-panel--sides))
         (roles (alist-get side tuned-panel-layout)))
    (cons (seq-position sides side)
          (or (and (not (tuned-panel--launcher-p buffer))
                   (seq-position roles (tuned-panel--role buffer)))
              (length roles)))))

(defun tuned-panel--buffers (&optional side)
  "Return the live tab buffers of the panel on SIDE, in tab order.
Without SIDE, the tabs of every panel, panel by panel.  Buffers of one
role are in the order of their names, so the tabs do not move when a
buffer is selected.  Hidden buffers, whose names start with a space, are
left out."
  (let ((buffers (seq-filter
                  (lambda (buffer)
                    (and (tuned-panel--tab-p buffer)
                         (not (string-prefix-p " " (buffer-name buffer)))
                         (or (null side) (eq side (tuned-panel--side-of buffer)))))
                  (buffer-list))))
    (sort buffers
          (lambda (a b)
            (let ((ra (tuned-panel--rank a))
                  (rb (tuned-panel--rank b)))
              (cond
               ((/= (car ra) (car rb)) (< (car ra) (car rb)))
               ((/= (cdr ra) (cdr rb)) (< (cdr ra) (cdr rb)))
               (t (string< (buffer-name a) (buffer-name b)))))))))

(defun tuned-panel--tabs ()
  "The tabs of the tab line: those of the current buffer's panel."
  (tuned-panel--buffers (tuned-panel--side-of (current-buffer))))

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
                  ('quickfix "Quickfix")
                  ('eshell (tuned-panel--shell-label buffer place buffers))
                  (_ (if (tuned-panel--launcher-p buffer)
                         "New tab"
                       (buffer-name buffer))))))))))

;;; The panel windows

(defvar tuned-panel--maximized nil
  "The window a panel fills, after `tuned-panel-maximize', or nil.
It is the frame's only window then, and it shows that panel's tabs; its
`tuned-panel' parameter is the panel's side.")

(defvar tuned-panel--maximized-previous nil
  "The buffer the source window showed before a panel filled the frame.")

(defvar tuned-panel--maximized-others nil
  "The sides of the other panels that were open when a panel filled the frame.")

(defvar tuned-panel--maximized-side nil
  "The side of the panel that filled the frame.")

(defvar tuned-panel--reopen nil
  "Sides of panels to show again once a panel no longer fills the frame.")

(defvar tuned-panel--switching nil
  "Non-nil while a panel switches between its own tabs.
A maximized panel stays maximized then; another tool opened from outside
brings the side panels back.")

(defvar tuned-panel--opening-tool nil
  "Non-nil while the launcher page runs the command of the tool it opens.
A command that toggles its panel opens the tool then, instead of hiding
the panel the launcher just chose.")

(defun tuned-panel--across-p (side)
  "Non-nil when a panel on SIDE runs across the frame: at the top or bottom."
  (memq side '(top bottom)))

(defun tuned-panel--side-window (side frame)
  "Return the panel window on SIDE of FRAME, or nil.
It is the window whose `tuned-panel' parameter is SIDE.  Should a command
rebuild the side windows without that mark, a side window on SIDE that
shows a tab is the panel: it is marked again and returned."
  (let ((windows (window-list frame 'nomini)))
    (or (seq-find (lambda (window)
                    (let ((mark (window-parameter window 'tuned-panel)))
                      (or (eq mark side)
                          ;; A panel marked before there were several.
                          (and (eq mark t)
                               (eq (window-parameter window 'window-side) side)))))
                  windows)
        (and (bound-and-true-p tuned-panel-mode)
             (when-let* ((window (seq-find
                                  (lambda (window)
                                    (and (eq (window-parameter window 'window-side) side)
                                         (not (window-parameter window 'tuned-panel))
                                         (tuned-panel--tab-p (window-buffer window))))
                                  windows)))
               (set-window-parameter window 'tuned-panel side)
               window)))))

(defun tuned-panel--windows (&optional frame)
  "Return the panel windows of FRAME, or of the selected frame."
  (delq nil (mapcar (lambda (side) (tuned-panel--side-window side frame))
                    tuned-panel--sides)))

(defun tuned-panel-window (&optional side frame)
  "Return the panel window on SIDE of FRAME, or of the selected frame, or nil.
Without SIDE, the selected window when it is a panel, else the panel that
showed a tab last, else any panel.  When a panel fills the frame, that
window is the panel of its side."
  (if side
      (tuned-panel--side-window side frame)
    (let ((panels (tuned-panel--windows frame)))
      (or (car (memq (frame-selected-window frame) panels))
          (seq-find (lambda (window)
                      (eq (tuned-panel--window-side window) tuned-panel--last-side))
                    panels)
          (car panels)))))

(defun tuned-panel--window-side (window)
  "Return the side of the panel WINDOW, or nil when it is not a panel."
  (let ((mark (window-parameter window 'tuned-panel)))
    (if (eq mark t) (window-parameter window 'window-side) mark)))

(defun tuned-panel--clicked-window ()
  "Return the window of the mouse event that ran this command, or nil."
  (and (consp last-nonmenu-event)
       (windowp (posn-window (event-start last-nonmenu-event)))
       (posn-window (event-start last-nonmenu-event))))

(defun tuned-panel--current-window ()
  "Return the panel a command acts on: the one clicked, else the selected one.
Nil when neither is a panel."
  (let ((clicked (tuned-panel--clicked-window)))
    (cond
     ((and clicked (window-live-p clicked) (tuned-panel--window-side clicked))
      clicked)
     ((tuned-panel--window-side (selected-window)) (selected-window)))))

(defvar-keymap tuned-panel-buffer-mode-map
  :doc "Keys of a tool buffer while it has a panel's tab line.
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
  ;; frame; a side window cannot move, so in a panel they move the tab shown
  ;; to the panel on that side.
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
  "A panel's tab line and tab keys, in one tool buffer."
  :keymap tuned-panel-buffer-mode-map
  (if tuned-panel-buffer-mode
      (progn
        (setq-local tab-line-tabs-function #'tuned-panel--tabs
                    tab-line-tab-name-function #'tuned-panel--tab-name
                    tab-line-close-button-show tuned-panel-close-button
                    tab-line-close-tab-function #'tuned-panel--close-tab
                    tab-line-new-button-show t
                    tab-line-new-tab-choice #'tuned-panel-new-tab
                    ;; tab-line draws the + only for the tab functions named
                    ;; here.
                    tab-line-new-button-functions
                    (cons #'tuned-panel--tabs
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

(defun tuned-panel--own-size (side)
  "The size a panel on SIDE is given: its height, or its width on the left or right."
  (cond ((tuned-panel--across-p side) tuned-panel-height)
        ((eq side 'left) tuned-panel-left-width)
        (t tuned-panel-width)))

(defun tuned-panel--natural-size (side)
  "The size a panel on SIDE has at its own size: columns, or lines across."
  (let ((size (tuned-panel--own-size side)))
    (if (integerp size)
        size
      (round (* size (if (tuned-panel--across-p side) (frame-height) (frame-width)))))))

(defun tuned-panel--size (panel)
  "The size of PANEL along its free axis: its width, or its height across."
  (if (tuned-panel--across-p (tuned-panel--window-side panel))
      (window-height panel)
    (window-width panel)))

(defun tuned-panel--min-size (side)
  "The least size a panel on SIDE may have, in columns or lines."
  (round (* (if (eq side 'left) tuned-panel--min-fraction-left tuned-panel--min-fraction)
            (if (tuned-panel--across-p side) (frame-height) (frame-width)))))

(defun tuned-panel--grow-small (panel)
  "Grow PANEL back to its own size when it is smaller than its minimum.
A panel that is larger, expanded or dragged, is left alone."
  (let ((side (tuned-panel--window-side panel)))
    (when (< (tuned-panel--size panel) (tuned-panel--min-size side))
      (ignore-errors
        (window-resize panel
                       (- (tuned-panel--natural-size side) (tuned-panel--size panel))
                       (not (tuned-panel--across-p side)))))))

(defun tuned-panel--expanded-p (panel)
  "Non-nil when PANEL is larger than its own size, however it got that way.
So the button is right after `tuned-panel-expand', golden-ratio or a drag."
  (and panel
       (window-parameter panel 'window-side)
       (> (tuned-panel--size panel)
          (+ (tuned-panel--natural-size (tuned-panel--window-side panel)) 3))))

(defvar-keymap tuned-panel--expand-map
  :doc "Keys of the expand button on the tab line.
Tab-line buttons act on `down-mouse-1', as the tabs and the + do."
  "<tab-line> <down-mouse-1>" #'tuned-panel-expand)

(defun tuned-panel--expand-button ()
  "The expand button after the + on a panel's tab line.
It is a plain square, □, to expand while the panel is at its own size; a
square with a bar through it, ⊟, to shrink back once it is enlarged."
  (let ((expanded (tuned-panel--expanded-p
                   (tuned-panel-window (tuned-panel--side-of (current-buffer))))))
    (propertize (if expanded " ⊟ " " □ ")
                'face '(:inherit font-lock-keyword-face :weight bold)
                'keymap tuned-panel--expand-map
                'mouse-face 'tab-line-highlight
                'help-echo (if expanded
                               "Shrink the panel back to its size"
                             "Expand the panel to the golden ratio"))))

(defun tuned-panel--tab-line ()
  "A panel's tab line: the tabs and the +, then the expand button."
  (append (tab-line-format) (list (tuned-panel--expand-button))))

;;; Showing a tab

(defun tuned-panel--last-of (side)
  "Return the tab the panel on SIDE showed last, while it is still its tab."
  (let ((buffer (alist-get side tuned-panel--last)))
    (and (tuned-panel--tab-p buffer)
         (eq side (tuned-panel--side-of buffer))
         buffer)))

(defun tuned-panel--side-buffer (side)
  "Return the tab the panel on SIDE opens with: its last one, or its first."
  (or (tuned-panel--last-of side) (car (tuned-panel--buffers side))))

(defun tuned-panel--setup (buffer)
  "Give BUFFER a panel's tab line, once."
  (with-current-buffer buffer
    (unless tuned-panel-buffer-mode
      (tuned-panel-buffer-mode 1))))

(defun tuned-panel--display-in (window buffer)
  "Show the tab BUFFER in the panel WINDOW, and remember it as its last."
  (unless (eq (window-buffer window) buffer)
    (set-window-buffer window buffer))
  (tuned-panel--setup buffer)
  (when (tuned-panel--launcher-p buffer)
    ;; Drawn each time it is shown, so the keys and open tools are current.
    (with-current-buffer buffer
      (tuned-panel--launcher-render)))
  (let ((side (tuned-panel--window-side window)))
    (setf (alist-get side tuned-panel--last) buffer)
    (setq tuned-panel--last-side side)))

(defun tuned-panel--vacate (buffer &optional keep)
  "Make every panel window but KEEP stop showing BUFFER.
Such a panel shows another of its tabs, or closes when it has none."
  (dolist (window (tuned-panel--windows))
    (when (and (not (eq window keep))
               (window-live-p window)
               (eq (window-buffer window) buffer))
      (let* ((side (tuned-panel--window-side window))
             (last (tuned-panel--last-of side))
             (next (if (and last (not (eq last buffer)))
                       last
                     (car (remq buffer (tuned-panel--buffers side))))))
        (cond
         (next (tuned-panel--display-in window next))
         ;; A panel that fills the frame is the frame's only window.
         ((window-parameter window 'window-side)
          (ignore-errors (delete-window window))))))))

(defun tuned-panel-restore-buffer (buffer)
  "Put the side panels back when a panel filling the frame shows BUFFER."
  (when (and (tuned-panel--maximized-p)
             (eq (window-buffer tuned-panel--maximized) buffer))
    (tuned-panel--restore)))

(defun tuned-panel-hide-buffer (buffer)
  "Stop showing the tab BUFFER; its panel shows another tab, or closes.
The buffer stays a tab, as the quickfix list does after :cclose."
  (tuned-panel--vacate buffer))

(defun tuned-panel--before-kill ()
  "Show another tab before a panel's buffer is killed.
Emacs deletes a side window whose buffer is killed, which would close the
whole panel for one tab.  With no other tab, the panel closes."
  (tuned-panel--vacate (current-buffer)))

(defun tuned-panel--display-alist (side)
  "Return the side-window alist that opens the panel on SIDE.
A panel on the left or right keeps its width; at the top or bottom, its
height."
  (let ((across (tuned-panel--across-p side)))
    `((side . ,side)
      (slot . 0)
      ,(if across
           (cons 'window-height tuned-panel-height)
         (cons 'window-width (tuned-panel--own-size side)))
      (preserve-size . ,(if across '(nil . t) '(t . nil)))
      (window-parameters . ((tuned-panel . ,side))))))

(defun tuned-panel--reopen-others ()
  "Show again the panels `tuned-panel--reopen' names, each with its tab."
  (let ((sides tuned-panel--reopen))
    (setq tuned-panel--reopen nil)
    (dolist (side sides)
      (unless (tuned-panel-window side)
        (when-let* ((buffer (tuned-panel--side-buffer side)))
          (tuned-panel-show buffer))))))

(defun tuned-panel--make-room (side)
  "Close the panel opposite SIDE when the frame has no room for both.
A side window that does not fit is not refused: Emacs puts the buffer in
the side window of another panel instead.  Signal an error when the frame
is too narrow for this panel even alone."
  (when (memq side '(left right))
    (let* ((main (window-main-window))
           (columns (round (* (tuned-panel--own-size side) (frame-width))))
           (fits (lambda ()
                   (<= columns (- (window-sizable main (- columns) 'horizontal))))))
      (unless (funcall fits)
        (when-let* ((other (tuned-panel-window
                            (if (eq side 'left) 'right 'left))))
          (delete-window other)
          (setq main (window-main-window)))
        (unless (funcall fits)
          (user-error "No room for the %s panel: close a window split" side))))))

(defun tuned-panel-show (buffer &optional select)
  "Show the tool BUFFER in its panel, creating the panel if needed.
Return the panel window.  With SELECT, select it.  A panel that fills the
frame goes back to its side first, with the other panels, unless the panel
is switching its own tabs.  A panel that showed BUFFER before it moved
to another panel shows another of its tabs."
  (let ((side (tuned-panel--side-of buffer)))
    (when (and (tuned-panel--maximized-p)
               (not (and tuned-panel--switching
                         (eq side (tuned-panel--window-side tuned-panel--maximized)))))
      (let ((tab (tuned-panel--unmaximize)))
        (when (and tab (not (eq side (tuned-panel--side-of tab))))
          (push (tuned-panel--side-of tab) tuned-panel--reopen))))
    (tuned-panel--vacate buffer (tuned-panel-window side))
    (let ((window (or (tuned-panel-window side)
                      (progn
                        (tuned-panel--make-room side)
                        (display-buffer-in-side-window
                         buffer (tuned-panel--display-alist side))))))
      (set-window-parameter window 'tuned-panel side)
      (tuned-panel--display-in window buffer)
      (tuned-panel--reopen-others)
      (when select
        (select-window window))
      window)))

(defun tuned-panel--window-for (buffer)
  "The `tuned-windows-panel-function' of the mode: the panel for a tool BUFFER.
Any other buffer shown while a panel fills the frame, such as a file opened
from the Git status, first puts the panels back at their sides, so the
buffer gets the source window rather than a split of the panel; the panel
stays selected when it was.  It then returns nil and the window policy
chooses."
  (cond
   ((tuned-panel-buffer-p buffer)
    (tuned-panel-show buffer))
   ((and (tuned-panel--maximized-p) (not (tuned-panel--tab-p buffer)))
    (let ((selected (eq (selected-window) tuned-panel--maximized))
          (tab (tuned-panel--unmaximize)))
      (if tab
          (tuned-panel-show tab selected)
        (tuned-panel--reopen-others)))
    nil)))

;;; One key per tool

(defun tuned-panel--windows-showing (mode)
  "Return the windows of this frame that show a buffer of MODE."
  (seq-filter (lambda (window)
                (with-current-buffer (window-buffer window)
                  (derived-mode-p mode)))
              (window-list nil 'nomini)))

(defun tuned-panel--hide-window (window mode)
  "Stop WINDOW showing a buffer of MODE.
A side window, and a window a tool key made, is deleted; an editing window
goes back to another buffer."
  (cond
   ((and (tuned-panel--maximized-p) (eq window tuned-panel--maximized))
    (tuned-panel--restore))
   ((and (or (window-parameter window 'window-side)
             (window-parameter window 'tuned-panel-tool))
         (window-deletable-p window))
    (delete-window window))
   (t
    ;; A panel that is the only main window cannot go: it becomes an
    ;; editing window again.
    (set-window-parameter window 'tuned-panel nil)
    (set-window-dedicated-p window nil)
    (quit-window nil window)
    (when (and (window-live-p window)
               (memq window (tuned-panel--windows-showing mode)))
      (set-window-buffer
       window
       (or (seq-find (lambda (buffer)
                       (not (or (string-prefix-p " " (buffer-name buffer))
                                (with-current-buffer buffer
                                  (derived-mode-p mode)))))
                     (buffer-list))
           (get-scratch-buffer-create)))))))

;;;###autoload
(defun tuned-panel-toggle-tool (mode open)
  "Hide every window that shows a buffer of MODE, else call OPEN and go there.
This is one key per tool: it works whether `tuned-panel-mode' is on or
off, and whatever windows there are.  From the + page it only opens."
  (let ((showing (tuned-panel--windows-showing mode)))
    (if (and showing (not tuned-panel--opening-tool))
        ;; Deleting one window can change the others, so look again.
        (let ((left (length (window-list nil 'nomini))))
          (while (and showing (>= left 0))
            (tuned-panel--hide-window (car showing) mode)
            (setq showing (tuned-panel--windows-showing mode)
                  left (1- left))))
      (let ((before (window-list nil 'nomini)))
        (call-interactively open)
        (when-let* ((window (car (tuned-panel--windows-showing mode))))
          (unless (memq window before)
            (set-window-parameter window 'tuned-panel-tool t))
          (select-window window))))))

;;; The + button: every tool, with the keys that open it

(declare-function tuned-dired "tuned-dired" (directory))
(defvar tuned-leader-map)

;;;###autoload
(defun tuned-panel-dired ()
  "Open Dired on the current buffer's directory; with the mode on, in the panel."
  (interactive)
  (tuned-dired default-directory))

;; The shell, *scratch* and quickfix tools: their commands live in their own
;; files, which load when first called.
(autoload 'tuned-eshell "tuned-eshell"
  "Open the shell as a tab of the panel, or as `eshell' does without the panel." t)
(autoload 'tuned-scratch-buffer "tuned-scratch-buffer"
  "Show *scratch* as a tab of the panel, or in the selected window without it." t)
(autoload 'tuned-quickfix-open "tuned-quickfix"
  "Show the quickfix window and select it, as Vim's :copen." t)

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
current file, such as an eshell in the file's directory, starts from it.
A tool whose command toggles its panel opens it: `tuned-panel--opening-tool'
is set while the command runs."
  (pcase-let ((`(,role ,_label ,command) tool))
    (if-let* ((buffer (and (not (memq role tuned-panel-multiple-roles))
                           (tuned-panel--tool-buffer role))))
        (tuned-panel-show buffer t)
      (when-let* ((source (tuned-panel--source-window)))
        (select-window source))
      (let ((tuned-panel--opening-tool t))
        (call-interactively command)))))

;;; The launcher page

(defvar-keymap tuned-panel-launcher-mode-map
  :doc "Keys of the launcher page."
  :parent special-mode-map
  "RET" #'tuned-panel-launcher-open
  "<return>" #'tuned-panel-launcher-open
  "q" #'tuned-panel-launcher-close)

(declare-function hl-line-mode "hl-line" (&optional arg))

(define-derived-mode tuned-panel-launcher-mode special-mode "Panel"
  "The page the + opens in a panel: every tool, with the keys that open it.
RET or a click opens the tool on the line, in its own panel, and the page
goes; q closes the page."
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
         (list "Hide the panels" (tuned-panel--keys #'tuned-panel-toggle) nil 'hide))))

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
(defvar tuned-tagbar-icon-style) ; tuned-tagbar: which icons to draw

(defconst tuned-panel--launcher-icons
  '((dired "\xf07b" "▤" font-lock-type-face)
    (git-status "\xf1d3" "±" font-lock-string-face)
    (tagbar "\xf02c" "≡" font-lock-function-name-face)
    (quickfix "\xf03a" "☰" font-lock-warning-face)
    (eshell "\xf120" "❯" font-lock-keyword-face)
    (scratch "\xf040" "✎" font-lock-doc-face)
    (next "\xf0ec" "⇄" font-lock-constant-face)
    (hide "\xf070" "◧" font-lock-comment-face))
  "Icons of the launcher lines, as (KIND NERD-FONT UNICODE FACE).
The Nerd Font glyph is used when the tagbar uses Nerd Font icons,
the Unicode symbol otherwise.  FACE gives each line its own colour.")

(defun tuned-panel--nerd-font ()
  "Return the Nerd Font family to draw icons with, or nil for plain symbols.
Nerd Font icons are drawn when `tuned-tagbar-icon-style' asks for them, so
the panels and the tagbar look alike; by default both show the symbols a
terminal shows."
  (let ((family (if (boundp 'tuned-tagbar-nerd-font)
                    tuned-tagbar-nerd-font
                  "Symbols Nerd Font Mono")))
    (and (memq (bound-and-true-p tuned-tagbar-icon-style) '(nerd auto))
         (display-graphic-p)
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

(defun tuned-panel--launcher-section (title margin)
  "Insert the section heading TITLE, MARGIN from the left."
  (insert (make-string margin ?\s)
          (propertize title 'face 'tuned-panel-launcher-section) "\n\n"))

(defun tuned-panel--launcher-render ()
  "Draw the launcher page for the width of its window.
A title, then the tools, a section for each panel, and the tab keys: each
line has a coloured icon and a name on the left, its keys as keycaps on
the right, as the new-tab page of the Claude app; a tool already open has
a green dot."
  (let* ((inhibit-read-only t)
         (window (get-buffer-window (current-buffer)))
         (width (if window (window-body-width window) 40))
         (margin 3)
         (nerd (tuned-panel--nerd-font))
         (lines (tuned-panel--launcher-lines))
         (tools (seq-filter (lambda (line) (consp (nth 3 line))) lines))
         (others (seq-remove (lambda (line) (consp (nth 3 line))) lines))
         (sides (delete-dups (append (mapcar #'car tuned-panel-layout)
                                     (copy-sequence tuned-panel--sides)))))
    (erase-buffer)
    (insert "\n" (make-string margin ?\s)
            (propertize "Tuned Panel" 'face 'tuned-panel-launcher-title) "\n"
            (make-string margin ?\s)
            (propertize "Open a tool, or move between the tabs" 'face 'shadow)
            "\n\n")
    (dolist (side sides)
      (when-let* ((mine (seq-filter
                         (lambda (line)
                           (eq side (tuned-panel--role-side (car (nth 3 line)))))
                         tools)))
        (tuned-panel--launcher-section (format "%s PANEL" (upcase (symbol-name side)))
                                       margin)
        (dolist (line mine)
          (tuned-panel--launcher-insert-line line width margin nerd))))
    (tuned-panel--launcher-section "TABS" margin)
    (dolist (line others)
      (tuned-panel--launcher-insert-line line width margin nerd))
    ;; The cursor starts on the first tool's name, in the window too: a
    ;; window keeps its own point.
    (goto-char (or (next-button (point-min)) (point-min)))
    (when window
      (set-window-point window (point)))))

(defun tuned-panel--launcher-run (action)
  "Do the launcher ACTION: open a tool in its panel, or hide the panels.
The `next' action shows the next tab and keeps the page among the tabs."
  (if (eq action 'next)
      (tuned-panel-next-tab)
    (tuned-panel--launcher-run-and-close action)))

(defun tuned-panel--launcher-run-and-close (action)
  "Close the launcher page, then open the tool ACTION, or hide the panels."
  (let ((launcher (get-buffer tuned-panel--launcher-name)))
    ;; The page goes first: its panel then shows another tab, or closes,
    ;; and the tool opens in its panel as it would from anywhere.
    (when (buffer-live-p launcher)
      (kill-buffer launcher))
    (if (eq action 'hide)
        (when (tuned-panel--windows)
          (tuned-panel-toggle))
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
  "Close the launcher page; its panel shows another tab, or closes."
  (interactive)
  (kill-buffer (current-buffer)))

;;;###autoload
(defun tuned-panel-new-tab (&optional side)
  "Open the launcher page in a panel: the + on a panel's tab line.
The page opens in the panel clicked or selected, or on SIDE, or on
`tuned-panel-default-side'.  It lists every tool in `tuned-panel-tools',
by panel, the keys that open it and whether it is open already.  Choosing
an open tool shows its tab; choosing another opens it."
  (interactive)
  (let ((side (or side
                  (when-let* ((window (tuned-panel--current-window)))
                    (tuned-panel--window-side window))
                  tuned-panel-default-side))
        (buffer (get-buffer-create tuned-panel--launcher-name)))
    (with-current-buffer buffer
      (unless (derived-mode-p 'tuned-panel-launcher-mode)
        (tuned-panel-launcher-mode))
      (setq tuned-panel--page-side side))
    (tuned-panel-show buffer t)))

;;; Commands

(defun tuned-panel--step (n)
  "Show the tab N tabs after the one the panel shows, wrapping around."
  (let* ((window (or (tuned-panel--current-window)
                     (tuned-panel-window)
                     (user-error "No panel is open: SPC . opens them")))
         (tabs (tuned-panel--buffers (tuned-panel--window-side window)))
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
  "Move the tab the panel shows to the panel on SIDE of the frame.
SIDE is `left', `right', `top' or `bottom'.  Every buffer of the tab's
kind moves with it, for the rest of the session; `tuned-panel-layout'
keeps a move.  The tab keeps the selection."
  (interactive (list (intern (completing-read "Move the tab to the panel: "
                                              '("left" "right" "top" "bottom")
                                              nil t))))
  (let* ((window (or (tuned-panel--current-window)
                     (tuned-panel-window)
                     (user-error "No panel is open")))
         (buffer (window-buffer window))
         (selected (eq (selected-window) window)))
    (when (tuned-panel--maximized-p)
      (tuned-panel--restore))
    (if (tuned-panel--launcher-p buffer)
        (with-current-buffer buffer
          (setq tuned-panel--page-side side))
      (setf (alist-get (tuned-panel--role buffer) tuned-panel--moved) side))
    (tuned-panel-show buffer selected)))

(defun tuned-panel-move-left ()
  "Move the tab to the left panel, as C-w H moves a window."
  (interactive)
  (tuned-panel-move 'left))

(defun tuned-panel-move-right ()
  "Move the tab to the right panel, as C-w L moves a window."
  (interactive)
  (tuned-panel-move 'right))

(defun tuned-panel-move-top ()
  "Move the tab to a panel at the top, as C-w K moves a window."
  (interactive)
  (tuned-panel-move 'top))

(defun tuned-panel-move-bottom ()
  "Move the tab to the bottom panel, as C-w J moves a window."
  (interactive)
  (tuned-panel-move 'bottom))

;;;###autoload
(defun tuned-panel-close-tab ()
  "Close the tab the panel shows, as its x does: kill the tab's buffer.
The panel then shows another tab, or closes after its last one."
  (interactive)
  (let ((window (or (tuned-panel--current-window)
                    (tuned-panel-window)
                    (user-error "No panel is open"))))
    (tuned-panel--close-tab (window-buffer window))))

;;;###autoload
(defun tuned-panel-expand ()
  "Enlarge the panel to the golden ratio of the frame, as `golden-ratio' does.
Called again on the expanded panel, it shrinks back to its own size.  The
source windows keep their selection: the panel is selected only while
golden-ratio resizes it."
  (interactive)
  (let ((panel (or (tuned-panel--current-window)
                   (tuned-panel-window)
                   (user-error "No panel is open"))))
    (cond
     ((tuned-panel--maximized-p) (tuned-panel--restore))
     ((tuned-panel--expanded-p panel)
      (let* ((side (tuned-panel--window-side panel))
             (horizontal (not (tuned-panel--across-p side))))
        (window-preserve-size panel horizontal nil)
        (window-resize panel (- (tuned-panel--natural-size side)
                                (tuned-panel--size panel))
                       horizontal)
        (window-preserve-size panel horizontal t)))
     ((require 'golden-ratio nil t)
      (let ((origin (selected-window)))
        (select-window panel)
        (unwind-protect (golden-ratio 1)
          (when (window-live-p origin)
            (select-window origin)))))
     (t (user-error "golden-ratio is not installed")))
    (force-mode-line-update t)))

;;; A panel filling the frame

(defun tuned-panel--maximized-p ()
  "Non-nil while a panel fills the frame, as `tuned-panel-maximize' made it."
  (and (window-live-p tuned-panel--maximized)
       (not (window-parameter tuned-panel--maximized 'window-side))))

(defun tuned-panel-maximize ()
  "Make the panel fill the frame, its tabs kept.
Emacs cannot make a side window the frame's only window, so the panel's
buffer moves into the one source window, and the side windows go; the
other panels come back with it.  `tuned-panel-toggle' puts the side panels
back."
  (interactive)
  (let ((panel (or (tuned-panel--current-window)
                   (tuned-panel-window)
                   (user-error "No panel is open"))))
    (unless (tuned-panel--maximized-p)
      (let* ((side (tuned-panel--window-side panel))
             (buffer (window-buffer panel))
             (others (remq panel (tuned-panel--windows)))
             (other-sides (mapcar #'tuned-panel--window-side others))
             (source (or (tuned-panel--source-window) (tuned-windows-new-window)))
             (previous (window-buffer source)))
        (dolist (window (cons panel others))
          (delete-window window))
        (dolist (window (window-list nil 'nomini))
          (unless (or (eq window source) (window-parameter window 'window-side))
            (ignore-errors (delete-window window))))
        (set-window-buffer source buffer)
        (set-window-parameter source 'tuned-panel side)
        (setq tuned-panel--maximized source
              tuned-panel--maximized-previous previous
              tuned-panel--maximized-others other-sides
              tuned-panel--maximized-side side)
        (select-window source)))))

(defun tuned-panel--unmaximize ()
  "Give the frame back to the source window, and return the panel's tab.
The window goes back to the source buffer it showed before the panel filled
the frame, or keeps the one switched to in it since.  The other panels are
due to be shown again, by
`tuned-panel--reopen-others'; the caller shows the panel's tab."
  (let* ((window tuned-panel--maximized)
         (side (tuned-panel--window-side window))
         (buffer (window-buffer window))
         (previous tuned-panel--maximized-previous))
    (setq tuned-panel--reopen (append tuned-panel--maximized-others
                                      tuned-panel--reopen)
          tuned-panel--maximized nil
          tuned-panel--maximized-previous nil
          tuned-panel--maximized-others nil
          tuned-panel--maximized-side nil)
    (set-window-parameter window 'tuned-panel nil)
    (set-window-buffer window
                       (cond ((not (tuned-panel--tab-p buffer)) buffer)
                             (t (tuned-panel--source-buffer previous))))
    (if (and (tuned-panel--tab-p buffer) (eq side (tuned-panel--side-of buffer)))
        buffer
      (tuned-panel--side-buffer side))))

(defun tuned-panel--source-buffer (previous)
  "PREVIOUS when the source window can show it again, else *scratch*."
  (if (and previous (buffer-live-p previous)
           (not (tuned-panel--tab-p previous)))
      previous
    (get-scratch-buffer-create)))

(defun tuned-panel--recover ()
  "Leave the filled frame properly after its window was deleted.
A split of it may be left showing the tool: it gets the source buffer back,
and the panels are shown at their sides again.  Return non-nil when there
was such a frame to leave."
  (when (and tuned-panel--maximized
             (not (window-live-p tuned-panel--maximized)))
    (let ((previous tuned-panel--maximized-previous))
      (setq tuned-panel--reopen (append tuned-panel--maximized-others
                                        (list tuned-panel--maximized-side)
                                        tuned-panel--reopen)
            tuned-panel--maximized nil
            tuned-panel--maximized-previous nil
            tuned-panel--maximized-others nil
            tuned-panel--maximized-side nil)
      (dolist (window (window-list nil 'nomini))
        (when (and (not (window-parameter window 'window-side))
                   (tuned-panel--tab-p (window-buffer window)))
          (set-window-parameter window 'tuned-panel nil)
          (set-window-buffer window (tuned-panel--source-buffer previous))))
      (tuned-panel--reopen-others)
      t)))

(defun tuned-panel--restore ()
  "Put the side panels back, the one that filled the frame with its tab."
  (let ((tab (tuned-panel--unmaximize)))
    (if tab
        (tuned-panel-show tab t)
      (tuned-panel--reopen-others))))

(defun tuned-panel--delete-other-windows-around (orig &rest args)
  "With a panel selected, `delete-other-windows' makes the panel fill the frame."
  (if (and (bound-and-true-p tuned-panel-mode)
           (window-live-p (selected-window))
           (window-parameter (selected-window) 'window-side)
           (window-parameter (selected-window) 'tuned-panel))
      (tuned-panel-maximize)
    (apply orig args)))

(advice-add 'delete-other-windows :around #'tuned-panel--delete-other-windows-around)

;;; Showing and hiding the panels

;;;###autoload
(defun tuned-panel-toggle ()
  "Hide every panel, or show them again, each with the tab it showed last.
A panel that fills the frame goes back to its side.  With no panel to show
again, the panel of the last tab opens, or the launcher page."
  (interactive)
  (let ((open (tuned-panel--windows)))
    (cond
     ((tuned-panel--recover))
     ((tuned-panel--maximized-p) (tuned-panel--restore))
     (open
      (setq tuned-panel--hidden (mapcar #'tuned-panel--window-side open))
      (mapc #'delete-window open))
     (t
      (let ((sides (seq-filter #'tuned-panel--side-buffer tuned-panel--hidden))
            (focus tuned-panel--last-side))
        (setq tuned-panel--hidden nil)
        (if sides
            (progn
              (setq tuned-panel--reopen sides)
              (tuned-panel--reopen-others)
              (when-let* ((window (or (and (memq focus sides) (tuned-panel-window focus))
                                      (tuned-panel-window (car sides)))))
                (select-window window)
                (setq tuned-panel--last-side (tuned-panel--window-side window))))
          (let ((buffer (or (and focus (tuned-panel--side-buffer focus))
                            (car (tuned-panel--buffers)))))
            (if buffer
                (tuned-panel-show buffer t)
              ;; No tool open yet: the launcher page shows how to open one.
              (tuned-panel-new-tab)))))))))

;;;###autoload
(defun tuned-panel-toggle-side (side)
  "Hide the panel on SIDE, or show it with the tab it showed last.
A panel with no tab opens on the launcher page."
  (interactive (list (intern (completing-read "Panel: "
                                              '("left" "right" "top" "bottom")
                                              nil t))))
  (let ((window (tuned-panel-window side)))
    (cond
     ((and window (eq window tuned-panel--maximized) (tuned-panel--maximized-p))
      (tuned-panel--restore))
     (window (delete-window window))
     ((tuned-panel--side-buffer side)
      (tuned-panel-show (tuned-panel--side-buffer side) t))
     (t (tuned-panel-new-tab side)))))

(defun tuned-panel-focus-source ()
  "Select the main source window, the editing window the panels sit beside.
While a panel fills the frame, the side panels come back first, as SPC .
does, and the source window is the one the frame goes back to."
  (interactive)
  (when (tuned-panel--maximized-p)
    (tuned-panel--restore))
  (let ((window (or (tuned-windows--most-recent-window #'tuned-windows-source-window-p)
                    (tuned-panel--source-window))))
    (if window
        (select-window window)
      (user-error "No source window"))))

(defun tuned-panel-toggle-left ()
  "Hide or show the left panel."
  (interactive)
  (tuned-panel-toggle-side 'left))

(defun tuned-panel-toggle-bottom ()
  "Hide or show the bottom panel."
  (interactive)
  (tuned-panel-toggle-side 'bottom))

(defun tuned-panel-toggle-right ()
  "Hide or show the right panel."
  (interactive)
  (tuned-panel-toggle-side 'right))

(defun tuned-panel-toggle-top ()
  "Hide or show a panel at the top."
  (interactive)
  (tuned-panel-toggle-side 'top))

;;; Keeping tools in their panels and files out of them

(defvar tuned-panel--fix-timer nil
  "Pending check of the windows after a buffer change, or nil.")

(defun tuned-panel--source-window ()
  "Return the most recently used window that is not a side window."
  (car (sort (seq-remove (lambda (window) (window-parameter window 'window-side))
                         (window-list nil 'nomini))
             (lambda (a b) (> (window-use-time a) (window-use-time b))))))

(defun tuned-panel--fix-panel (window)
  "Make the panel WINDOW show one of its tabs again, if it shows another buffer.
A file put in the panel goes to a source window, and a tab of another panel
to that panel.  When the tab was killed and Emacs filled the window with
another buffer, the panel shows another tab, or closes when there is none."
  (let* ((side (tuned-panel--window-side window))
         (buffer (window-buffer window))
         (last (tuned-panel--last-of side)))
    (cond
     ((and (eq window tuned-panel--maximized)
           (tuned-panel--maximized-p)
           (not (tuned-panel--tab-p buffer)))
      ;; A file came into the panel that fills the frame, as eshell's `vi'
      ;; does: the window is a source window again and keeps the file, and the
      ;; panels go back to their sides with the tabs they had.
      (setq tuned-panel--reopen (append tuned-panel--maximized-others
                                        tuned-panel--reopen)
            tuned-panel--maximized nil
            tuned-panel--maximized-previous nil
            tuned-panel--maximized-others nil)
      (set-window-parameter window 'tuned-panel nil)
      (if last
          (tuned-panel-show last)
        (tuned-panel--reopen-others)))
     ((and (tuned-panel--tab-p buffer) (eq side (tuned-panel--side-of buffer)))
      (tuned-panel--setup buffer)
      (setf (alist-get side tuned-panel--last) buffer))
     ((tuned-panel--tab-p buffer)
      ;; A tab of another panel: it goes there, and this panel shows one of
      ;; its own tabs, or closes.
      (tuned-panel-show buffer (eq (selected-window) window)))
     ((and last (not (eq last buffer)))
      ;; Something showed a file here: give the panel its tab back and show
      ;; the file where files go.
      (let ((selected (eq (selected-window) window)))
        (set-window-buffer window last)
        (let ((target (or (tuned-panel--source-window)
                          (tuned-windows-new-window))))
          (set-window-buffer target buffer)
          (when selected
            (select-window target)))))
     ((tuned-panel--buffers side)
      (tuned-panel-show (car (tuned-panel--buffers side))))
     (t (ignore-errors (delete-window window))))))

(defun tuned-panel--placeholder-p (buffer)
  "Non-nil when BUFFER is the *scratch* Emacs starts with, never written in."
  (and (equal (buffer-name buffer) "*scratch*")
       (with-current-buffer buffer
         (save-restriction
           (widen)
           (let ((text (buffer-string)))
             (or (string-empty-p text)
                 (equal text initial-scratch-message)))))))

(defun tuned-panel--own-previous (window buffer)
  "The entry of the buffer WINDOW showed before BUFFER, or nil.
Only its own history counts: with none, `switch-to-prev-buffer' would put
in some buffer the window never showed.  The untouched *scratch* every
window of a new session showed first does not count either."
  (seq-find (lambda (entry)
              (let ((previous (car entry)))
                (and (buffer-live-p previous)
                     (not (eq previous buffer))
                     (not (tuned-panel-buffer-p previous))
                     (not (tuned-panel--placeholder-p previous)))))
            (window-prev-buffers window)))

(defun tuned-panel--editing-window-besides (window)
  "Return a window of the editing area other than WINDOW, or nil."
  (seq-find (lambda (other)
              (and (not (eq other window))
                   (not (window-parameter other 'window-side))
                   (not (window-parameter other 'tuned-panel))))
            (window-list nil 'nomini)))

(defun tuned-panel--leave (window buffer)
  "Take the tool BUFFER out of the source window WINDOW.
The window goes back to what it showed before.  A window with nothing to go
back to is closed, so no placeholder is left beside the other windows; the
only editing window stays, with another buffer."
  (if-let* ((entry (tuned-panel--own-previous window buffer)))
      (progn
        (set-window-buffer window (nth 0 entry))
        (set-window-start window (nth 1 entry) t)
        (set-window-point window (nth 2 entry)))
    (if (tuned-panel--editing-window-besides window)
        (delete-window window)
      (switch-to-prev-buffer window)
      (when (or (eq (window-buffer window) buffer)
                (tuned-panel-buffer-p (window-buffer window)))
        ;; No other buffer, or another tool: keep the window, empty.
        (set-window-buffer window (get-scratch-buffer-create))))))

(defun tuned-panel--fix-source-windows ()
  "Move tool buffers shown in source windows into their panels.
The source window goes back to what it showed before, or closes when it has
nothing to go back to and is not the only one.  The tool becomes a tab; the
panel shows it only when point was on it or the panel was closed, so a tool
left behind in an editing window never replaces what a panel is showing."
  (dolist (window (window-list nil 'nomini))
    (when (window-live-p window)
      (let ((buffer (window-buffer window)))
        (when (and (not (window-parameter window 'tuned-panel))
                   (not (window-parameter window 'window-side))
                   (tuned-panel-buffer-p buffer))
          (let ((selected (eq (selected-window) window)))
            (tuned-panel--leave window buffer)
            (when (or selected
                      (not (tuned-panel-window (tuned-panel--side-of buffer))))
              ;; A panel with no room must not leave the next windows as
              ;; they are.
              (with-demoted-errors "Tuned panel: %S"
                (tuned-panel-show buffer selected)))))))))

(defun tuned-panel--disown ()
  "Unmark the windows that are marked as a panel and are none.
Only a side window is a panel, and the one window that fills the frame.
Restoring a window configuration, as `winner-undo' does, can bring back a
filled frame the mode has left: its window is a source window again, and the
tool in it goes back to its panel."
  (dolist (window (window-list nil 'nomini))
    (when (and (window-parameter window 'tuned-panel)
               (not (window-parameter window 'window-side))
               (not (eq window tuned-panel--maximized)))
      (set-window-parameter window 'tuned-panel nil))))

(defun tuned-panel--fix ()
  "Keep tool buffers in their panels and every other buffer out of them."
  (setq tuned-panel--fix-timer nil)
  (when tuned-panel-mode
    (tuned-panel--disown)
    (dolist (panel (tuned-panel--windows))
      (when (window-live-p panel)
        (tuned-panel--grow-small panel)
        (tuned-panel--fix-panel panel)))
    (tuned-panel--fix-source-windows)))

(defun tuned-panel--buffer-changed (_frame)
  "Check the windows after redisplay, once a window showed another buffer.
`window-buffer-change-functions' runs during redisplay, where windows must
not change; a zero-delay timer does the work after it."
  (unless (timerp tuned-panel--fix-timer)
    (setq tuned-panel--fix-timer (run-at-time 0 nil #'tuned-panel--fix))))

;;; golden-ratio

(defun tuned-panel--golden-ratio (orig &rest args)
  "Let golden-ratio, ORIG called with ARGS, resize the panels too.
The panels keep their size while the source windows are split or balanced
\(their size is preserved), which also stopped golden-ratio from widening
a selected panel or narrowing it for a selected source window.  The sizes
are free while golden-ratio runs, and preserved again at the sizes it chose."
  (let ((panels (seq-filter (lambda (window) (window-parameter window 'window-side))
                            (tuned-panel--windows))))
    (if (not panels)
        (apply orig args)
      (let ((axes (mapcar (lambda (panel)
                            (cons panel (not (tuned-panel--across-p
                                              (tuned-panel--window-side panel)))))
                          panels)))
        (dolist (axis axes)
          (window-preserve-size (car axis) (cdr axis) nil))
        (unwind-protect (apply orig args)
          (dolist (axis axes)
            (when (window-live-p (car axis))
              (window-preserve-size (car axis) (cdr axis) t)))
          ;; The expand button shows the panel's size: redraw it.
          (force-mode-line-update t))))))

(with-eval-after-load 'golden-ratio
  (advice-add 'golden-ratio :around #'tuned-panel--golden-ratio))

;;; The + when the click comes from another window

(defvar tuned-panel--saved-new-tab-choice nil
  "The default `tab-line-new-tab-choice' before the mode replaced it.")

(defun tuned-panel--new-tab-choice ()
  "The default `tab-line-new-tab-choice' while the mode is on.
A click on a tab line does not select its window, and `tab-line-new-tab'
reads `tab-line-new-tab-choice' in the selected window's buffer, so the
panel buffers' own value is not seen when a source window is selected.
This looks at the window clicked instead: a panel's + lists the tools,
and any other tab line keeps the choice it had."
  (let ((window (or (tuned-panel--clicked-window) (selected-window))))
    (if (window-parameter window 'tuned-panel)
        (tuned-panel-new-tab)
      (let ((tab-line-new-tab-choice tuned-panel--saved-new-tab-choice))
        (tab-line-new-tab last-nonmenu-event)))))

;;; The mode

(defvar tuned-panel--saved-sides-vertical nil
  "`window-sides-vertical' before the mode set it, as (VALUE).")

;;;###autoload
(define-minor-mode tuned-panel-mode
  "Show the tool buffers in panels at the edges of the frame, with tabs.
Dired is on the left, the quickfix list, the shell of `tuned-eshell' and
the async compile at the bottom, and the other tools, the tagbar among
them, on the right; see `tuned-panel-layout' and the commentary of
`tuned-panel'.  The left and right panels take the full height of the
frame.  With the mode off, windows follow `tuned-windows' alone."
  :global t
  :group 'tuned-panel
  (if tuned-panel-mode
      (progn
        (setq tuned-windows-panel-function #'tuned-panel--window-for)
        ;; Evil's C-w H, J, K and L in a source window hide the side windows
        ;; and rebuild them from their saved state, as `window-toggle-side-windows'
        ;; does; only the parameters named here are kept in that state.
        (add-to-list 'window-persistent-parameters '(tuned-panel . writable))
        (unless tuned-panel--saved-sides-vertical
          (setq tuned-panel--saved-sides-vertical (list window-sides-vertical)))
        (setq window-sides-vertical t)
        (unless (eq (default-value 'tab-line-new-tab-choice)
                    #'tuned-panel--new-tab-choice)
          (setq tuned-panel--saved-new-tab-choice
                (default-value 'tab-line-new-tab-choice))
          (setq-default tab-line-new-tab-choice #'tuned-panel--new-tab-choice))
        (add-hook 'window-buffer-change-functions #'tuned-panel--buffer-changed)
        (add-hook 'window-size-change-functions #'tuned-panel--buffer-changed))
    (setq tuned-windows-panel-function nil)
    (setq window-persistent-parameters
          (delete '(tuned-panel . writable) window-persistent-parameters))
    (when tuned-panel--saved-sides-vertical
      (setq window-sides-vertical (car tuned-panel--saved-sides-vertical)
            tuned-panel--saved-sides-vertical nil))
    (when (eq (default-value 'tab-line-new-tab-choice) #'tuned-panel--new-tab-choice)
      (setq-default tab-line-new-tab-choice
                    (or tuned-panel--saved-new-tab-choice t)))
    (remove-hook 'window-buffer-change-functions #'tuned-panel--buffer-changed)
    (remove-hook 'window-size-change-functions #'tuned-panel--buffer-changed)
    (dolist (window (tuned-panel--windows))
      (set-window-parameter window 'tuned-panel nil))))

;;; Evil: gt and gT switch tabs; SPC . shows and hides the panels

(declare-function evil-define-key* "evil-core" (state keymap key def &rest bindings))
(declare-function evil-normalize-keymaps "evil-core" (&optional state))
(declare-function tuned-sk-bind "tuned-key-bindings" (map &rest specs))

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
  (tuned-sk-bind tuned-leader-map
    "." "panels" #'tuned-panel-toggle
    "o o" "source window" #'tuned-panel-focus-source
    "o h" "left panel" #'tuned-panel-toggle-left
    "o j" "bottom panel" #'tuned-panel-toggle-bottom
    "o l" "right panel" #'tuned-panel-toggle-right))

(provide 'tuned-panel)
;;; tuned-panel.el ends here
