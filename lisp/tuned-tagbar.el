;;; tuned-tagbar.el --- Tagbar-like imenu sidebar  -*- lexical-binding: t; -*-

;; Author: Xueliang Zhong
;; Version: 0.1.0
;; Package-Requires: ((emacs "30.1"))
;; Keywords: convenience, tools

;;; Commentary:
;; A Tagbar for Emacs: a narrow side window on the right that lists the
;; imenu tags of the buffer shown in the window it watches.  The tags,
;; their sections come from `imenu--make-index-alist', so every mode with an
;; imenu backend works: Emacs Lisp functions and variables, Org headings, and
;; so on.  Jumping goes straight to the tag's position.
;;
;; F7 toggles the sidebar (`tuned-tagbar-toggle').  The list follows edits
;; after a short idle delay, saves and buffer switches.  The item that
;; encloses point is highlighted, and the sidebar scrolls to keep it
;; visible.
;;
;; Keys in the tagbar:
;;   RET, mouse-1  jump to the tag
;;   l             jump to the tag in the source window, as l opens in
;;                 Dired; on a folded section heading, unfold it
;;   h             up a level, as h goes up a folder in Dired: from a tag to
;;                 its section heading; on an open heading, fold it
;;   n, p          next and previous tag
;;   TAB           preview the tag in the source window and stay in the
;;                 tagbar; on a section heading, fold or unfold it
;;   g             refresh
;;   q             close

;;; Code:

(require 'tuned-help) ; the ? key
(require 'cl-lib)
(require 'imenu)  ; the index the tags come from
(require 'seq)
(require 'subr-x)
(require 'hl-line) ; its face marks the current tag

(defgroup tuned-tagbar nil
  "Tagbar-like imenu sidebar."
  :group 'tools
  :prefix "tuned-tagbar-")

(defcustom tuned-tagbar-side 'right
  "Side of the frame on which the tagbar is shown."
  :type '(choice (const right) (const left))
  :group 'tuned-tagbar)

(defcustom tuned-tagbar-width 34
  "Width of the tagbar side window, in columns."
  :type 'integer
  :group 'tuned-tagbar)

(defcustom tuned-tagbar-refresh-delay 0.3
  "Seconds of idle time before changed tags are rebuilt."
  :type 'number
  :group 'tuned-tagbar)

(defcustom tuned-tagbar-follow-point t
  "Non-nil highlights and reveals the tag that encloses point."
  :type 'boolean
  :group 'tuned-tagbar)

;; Every face inherits from one a theme already colours, so the tagbar
;; follows light and dark themes, in a window and in a terminal.
(defface tuned-tagbar-heading
  '((t :inherit font-lock-keyword-face :weight bold))
  "Face for section headings in the tagbar."
  :group 'tuned-tagbar)

(defface tuned-tagbar-current
  '((t :inherit hl-line :weight bold :extend t))
  "Face for the tag that encloses point."
  :group 'tuned-tagbar)

(defface tuned-tagbar-marker
  '((t :inherit font-lock-keyword-face :weight bold))
  "Face for the bar at the left of the current tag."
  :group 'tuned-tagbar)

(defface tuned-tagbar-guide
  '((t :inherit shadow))
  "Face for the lines that show what belongs to what."
  :group 'tuned-tagbar)

(defface tuned-tagbar-count
  '((t :inherit shadow))
  "Face for the number of tags, in a heading and in the header line."
  :group 'tuned-tagbar)

(defcustom tuned-tagbar-icon-style 'unicode
  "Which icons to draw before tag names.
`unicode', the default, draws the same plain symbols in a window and in a
terminal, and needs no icon font.  `nerd' draws the Nerd Font icons, and
`auto' draws those when `tuned-tagbar-nerd-font' is installed and the frame
can display it.  `none' shows no icons."
  :type '(choice (const :tag "Auto (Nerd Font when available)" auto)
                 (const :tag "Nerd Font icons" nerd)
                 (const :tag "Unicode symbols" unicode)
                 (const :tag "No icons" none))
  :group 'tuned-tagbar)

(defcustom tuned-tagbar-nerd-font "Symbols Nerd Font Mono"
  "Font family used for the Nerd Font icon glyphs.
`Symbols Nerd Font Mono' is the icon-only font that ships with
Nerd Fonts; a patched programming font such as
`JetBrainsMono Nerd Font' works too."
  :type 'string
  :group 'tuned-tagbar)

(defcustom tuned-tagbar-icons
  '((function  "\xea8c" "ƒ")
    (method    "\xea8c" "ƒ")
    (macro     "\xf12b" "μ")
    (variable  "\xea88" "ν")
    (field     "\xeb5f" "▫")
    (property  "\xeb65" "▫")
    (constant  "\xeb5d" "π")
    (type      "\xeb5b" "τ")
    (class     "\xeb5b" "■")
    (interface "\xeb61" "○")
    (enum      "\xea95" "≡")
    (struct    "\xea91" "□")
    (namespace "\xea8b" "◊")
    (module    "\xf1b2" "◊")
    (package   "\xf1b2" "◊")
    (theorem   "\xf0c3" "√")
    (file      "\xf15b" "≡")
    (heading   "\xf02d" "§")
    (tag       "\xf02b" "•"))
  "Icons per tag kind, as (KIND NERD-FONT UNICODE).
The kind is chosen from the section title, or for Org from its headings.  The
Nerd Font glyph is used when the icon font is available, and the Unicode
symbol is the fallback; a terminal that cannot show the symbol gets none."
  :type '(repeat (list symbol string string))
  :group 'tuned-tagbar)

(defconst tuned-tagbar--buffer-name "*Tagbar*"
  "Name of the single tagbar buffer.")

(defvar tuned-tagbar--window nil
  "The tagbar window while it is open.")

(defvar tuned-tagbar--source-window nil
  "The window whose buffer the tagbar describes.")

(defvar tuned-tagbar--source-buffer nil
  "The buffer the tagbar is attached to.")

(defvar tuned-tagbar--refresh-timer nil
  "Pending idle refresh of the tagbar.")

(defvar tuned-tagbar--in-panel nil
  "Non-nil while the tagbar is a tab of the panel (`tuned-panel-mode').
The panel shows one tab at a time, so the tagbar may be hidden behind
another tab; it stays alive and follows its source again when shown.")

(defvar tuned-windows-panel-function) ; tuned-windows: the panel, when on

(defvar-local tuned-tagbar--entries nil
  "Rendered tags, as plists with :item, :start and :end.")

(defvar-local tuned-tagbar--groups nil
  "Rendered sections, as plists with :title, :start, :end and fold state.")

(defvar-local tuned-tagbar--folded nil
  "Hash table of section titles that are folded.")

(defvar-local tuned-tagbar--current-overlay nil
  "Overlay that marks the tag enclosing point.")

(defvar-local tuned-tagbar--rendered-tick nil
  "Source `buffer-chars-modified-tick' of the last render.")

(defvar-local tuned-tagbar--last-point nil
  "Source point at the last current-tag update.")

(defvar-local tuned-tagbar--signature nil
  "What the drawn tags look like; see `tuned-tagbar--signature-of'.")

(defvar-local tuned-tagbar--items nil
  "The tags of the last draw, in the order the index gave them.")

(defvar-local tuned-tagbar--index nil
  "In a source buffer, (TICK . TAGS) of the last read of its imenu index.
TICK is nil when a new read is asked for.  The positions of TAGS are
markers, so they follow edits until the next read.")

(defvar org-complex-heading-regexp)
(defvar org-comment-string)

;;; Buttons and keys

;; `button-map' binds TAB to `forward-button', and a button's keys come before
;; the mode's and Evil's: on a tag's name TAB would only move on.
(defvar-keymap tuned-tagbar-button-map
  :doc "Keys on the headings and tag names of the tagbar."
  :parent button-map
  "TAB" #'tuned-tagbar--toggle-at-point
  "<backtab>" #'tuned-tagbar--toggle-at-point)

(define-button-type 'tuned-tagbar-item-button
  'action #'tuned-tagbar--button-jump
  'keymap tuned-tagbar-button-map
  'follow-link t
  'help-echo "Jump to this tag")

(define-button-type 'tuned-tagbar-group-button
  'action #'tuned-tagbar--button-toggle
  'keymap tuned-tagbar-button-map
  'follow-link t
  'face 'tuned-tagbar-heading
  'help-echo "Fold or unfold this section")

(defvar-keymap tuned-tagbar-mode-map
  :doc "Keymap for `tuned-tagbar-mode'."
  :parent special-mode-map
  "RET" #'tuned-tagbar--jump-at-point
  "TAB" #'tuned-tagbar--toggle-at-point
  "l" #'tuned-tagbar-open-at-point
  "h" #'tuned-tagbar-up
  "n" #'tuned-tagbar-next
  "p" #'tuned-tagbar-previous
  "g" #'tuned-tagbar-refresh
  "q" #'tuned-tagbar-close)

(define-derived-mode tuned-tagbar-mode special-mode "Tagbar"
  "Major mode for the Tagbar sidebar.

The buffer is read-only and lists the imenu tags of the source
buffer.  See `tuned-tagbar-toggle' for the commands."
  :group 'tuned-tagbar
  (setq-local truncate-lines t)
  ;; A cut name ends in an ellipsis, not a `$'.
  (setq-local buffer-display-table (make-display-table))
  (set-display-table-slot buffer-display-table 'truncation
                          (aref (tuned-tagbar--glyph "…" "$") 0))
  ;; No hollow box over the text while the cursor is elsewhere.
  (setq-local cursor-in-non-selected-windows nil)
  (setq-local line-spacing 0.1)
  (setq-local buffer-invisibility-spec '(t))
  (setq-local tuned-tagbar--folded (make-hash-table :test #'equal))
  (setq-local tuned-tagbar--current-overlay
              (tuned-tagbar--make-current-overlay))
  (add-hook 'kill-buffer-hook #'tuned-tagbar--release-all nil t)
  (add-hook 'kill-buffer-hook #'tuned-tagbar--buffer-killed nil t))
(tuned-help-bind tuned-tagbar-mode-map)

(tuned-help-define-menu tuned-tagbar-mode
  ("Move"
   ("<" "Go to the beginning" beginning-of-buffer)
   (">" "Go to the end" end-of-buffer))
  ("Tags"
   ("RET" "Jump to the tag" tuned-tagbar--jump-at-point)
   ("l" "Jump to the tag; unfold a section" tuned-tagbar-open-at-point)
   ("h" "Up to the section; fold a section" tuned-tagbar-up)
   ("TAB" "Preview the tag; fold a section" tuned-tagbar--toggle-at-point)
   ("n" "Next tag" tuned-tagbar-next)
   ("p" "Previous tag" tuned-tagbar-previous)
   ("g" "Refresh the tags" tuned-tagbar-refresh)))

;;; Small helpers

(defun tuned-tagbar--buffer ()
  "Return the live tagbar buffer, or nil."
  (let ((buffer (get-buffer tuned-tagbar--buffer-name)))
    (and (buffer-live-p buffer) buffer)))

(defun tuned-tagbar--live-p ()
  "Return non-nil when the tagbar is open and watching a live buffer."
  (and (window-live-p tuned-tagbar--window)
       (window-live-p tuned-tagbar--source-window)
       (eq (window-buffer tuned-tagbar--window) (tuned-tagbar--buffer))
       (buffer-live-p (window-buffer tuned-tagbar--source-window))))

(defun tuned-tagbar--item-position (item)
  "Return the buffer position of ITEM, or nil."
  (let ((target (cdr item)))
    (cond
     ((markerp target) (marker-position target))
     ((consp target) (let ((pos (car target)))
                       (if (markerp pos) (marker-position pos) pos)))
     ((integerp target) target))))

(defun tuned-tagbar--entry-at-point ()
  "Return the rendered tag on the current line, or nil.
Tags always start a line, so the line start is enough."
  (seq-find (lambda (entry)
              (eql (plist-get entry :start) (line-beginning-position)))
            tuned-tagbar--entries))

(defun tuned-tagbar--group-at-point ()
  "Return the rendered section whose heading is on the current line."
  (seq-find (lambda (group)
              (eql (plist-get group :heading) (line-beginning-position)))
            tuned-tagbar--groups))

(defun tuned-tagbar--item-face (string)
  "Return a usable face from imenu candidate STRING."
  (or (get-text-property 0 'face string) 'default))

(defun tuned-tagbar--display-name (item _group-function)
  "Return ITEM's printable name.  The text properties that carry the face are kept."
  (car item))

(defun tuned-tagbar--group-title (item _group-function)
  "Return ITEM's section title, or \"Tags\" when there is none.
The title is the `tagbar-section' property of the name, set when the
index is flattened."
  (or (get-text-property 0 'tagbar-section (car item)) "Tags"))

(defun tuned-tagbar--grouped (items group-function)
  "Group ITEMS by section, preserving the order of first appearance."
  (let (order)
    (dolist (item items)
      (let ((title (tuned-tagbar--group-title item group-function)))
        (unless (assoc title order)
          (push (cons title nil) order))
        (setcdr (assoc title order)
                (cons item (cdr (assoc title order))))))
    (mapcar (lambda (entry)
              (cons (car entry) (nreverse (cdr entry))))
            (nreverse order))))

;;; Icons

(defun tuned-tagbar--kind-from-title (title)
  "Return the icon kind for a section TITLE."
  (let ((name (downcase (or title ""))))
    (cond
     ((string-match-p "method\\|procedure\\|routine" name) 'method)
     ((string-match-p "field\\|attribute" name) 'field)
     ((string-match-p "property" name) 'property)
     ((string-match-p "theorem\\|lemma\\|proof" name) 'theorem)
     ((string-match-p "function\\|definition" name) 'function)
     ((string-match-p "variable" name) 'variable)
     ((string-match-p "macro" name) 'macro)
     ((string-match-p "constant" name) 'constant)
     ((string-match-p "interface" name) 'interface)
     ((string-match-p "enum" name) 'enum)
     ((string-match-p "struct" name) 'struct)
     ((string-match-p "class" name) 'class)
     ((string-match-p "type" name) 'type)
     ((string-match-p "namespace\\|module" name) 'namespace)
     ((string-match-p "package" name) 'package)
     ((string-match-p "heading\\|headline\\|section" name) 'heading)
     (t 'tag))))

(defun tuned-tagbar--item-kind (item section-title)
  "Return the icon kind of ITEM in SECTION-TITLE.
Org's imenu backend tags its headings itself; other modes give the kind by
their section name."
  (or (and (get-text-property 0 'org-imenu (car item)) 'heading)
      (tuned-tagbar--kind-from-title section-title)))

(defun tuned-tagbar--section-kind (section-title items)
  "Return the icon kind for SECTION-TITLE with ITEMS."
  (if items
      (tuned-tagbar--item-kind (car items) section-title)
    (tuned-tagbar--kind-from-title section-title)))

(defun tuned-tagbar--nerd-icons-p ()
  "Return non-nil when the current render should use Nerd Font icons."
  (pcase tuned-tagbar-icon-style
    ('nerd t)
    ('unicode nil)
    ('none nil)
    (_ (and (display-graphic-p)
            (find-font (font-spec :family tuned-tagbar-nerd-font))))))

(defun tuned-tagbar--icon (kind nerd)
  "Return the icon for KIND.
NERD non-nil selects the Nerd Font glyph, otherwise the Unicode
fallback.  An empty string means that icons are turned off."
  (if (eq tuned-tagbar-icon-style 'none)
      ""
    (let* ((glyphs (cdr (assq kind tuned-tagbar-icons)))
           (plain (nth 1 glyphs)))
      (cond ((and nerd (nth 0 glyphs)))
            ((and plain (tuned-tagbar--glyph plain nil)))
            (t "")))))

(defun tuned-tagbar--glyph (string fallback)
  "Return STRING when the display can show it, else FALLBACK.
A terminal whose coding system lacks the characters, such as an old Windows
console, gets the fallback."
  (if (seq-every-p #'char-displayable-p string) string fallback))

(defun tuned-tagbar--kind-face (kind)
  "Return the colour face used by the icon and name of KIND."
  (pcase kind
    ((or 'function 'method) 'font-lock-function-name-face)
    ((or 'variable 'field 'property) 'font-lock-variable-name-face)
    ((or 'type 'class 'struct 'interface 'enum) 'font-lock-type-face)
    ((or 'constant 'package 'namespace 'module) 'font-lock-constant-face)
    ((or 'macro 'heading) 'font-lock-keyword-face)
    ('theorem 'font-lock-string-face)
    (_ 'font-lock-comment-face)))

(defun tuned-tagbar--icon-face (kind nerd)
  "Return a face for the icon of KIND, using the Nerd font when NERD."
  (if nerd
      (list (list :family tuned-tagbar-nerd-font)
            (tuned-tagbar--kind-face kind))
    (tuned-tagbar--kind-face kind)))

;;; Rendering

(defun tuned-tagbar--org-items ()
  "Return the headings of the current Org buffer as imenu items.
Org's imenu index goes through `imenu-default-create-index-function' here,
which walks the buffer with `beginning-of-defun' (`org-backward-element'):
that cost 330 to 580 ms per refresh on a 4,600-line file, and it returned
the raw heading lines with their stars.  `org-get-heading' per heading is
still most of a refresh on a large file (about 12 microseconds each), so
the title is read with `org-complex-heading-regexp', the expression it
uses itself: the title without stars, TODO keyword, priority, COMMENT or
tags.  Each item is (NAME . POSITION) with `org-imenu' on NAME, which is
what `tuned-tagbar--item-kind' looks at.  The markers are made only when
the items are drawn."
  (save-excursion
    (save-restriction
      (widen)
      (goto-char (point-min))
      (let ((case-fold-search nil)
            (comment (concat "\\`" org-comment-string "[ \t]+"))
            items)
        (while (re-search-forward "^\\*+ " nil t)
          (goto-char (match-beginning 0))
          (looking-at org-complex-heading-regexp)
          (let* ((start (point))
                 (title (match-string 4))
                 (name (copy-sequence
                        (let ((text (if title
                                        (string-trim
                                         (save-match-data
                                           (replace-regexp-in-string
                                            comment "" title)))
                                      "")))
                          (if (string-empty-p text) "(untitled)" text)))))
            (add-text-properties
             0 (length name)
             (list 'org-imenu t 'tagbar-section "Headings"
                   'tagbar-level (- (match-end 1) (match-beginning 1)))
             name)
            (push (cons name start) items))
          (forward-line 1))
        (nreverse items)))))

(defun tuned-tagbar--imenu-available-p ()
  "Return non-nil when the current buffer has a usable imenu backend.
`imenu-default-create-index-function' signals when a mode supplies
neither an index function of its own nor the two scanning functions;
imenu would then message on every tagbar refresh."
  (or (not (eq imenu-create-index-function
               #'imenu-default-create-index-function))
      imenu-generic-expression
      (and imenu-prev-index-position-function
           imenu-extract-index-name-function)))

(defun tuned-tagbar--flatten-imenu (index &optional section)
  "Flatten imenu INDEX into (NAME . POSITION) items, in order.
A sub-list of the index is a section: its items carry the section's title in
the `tagbar-section' property of their name.  Items outside any section have
no title, so they are shown under \"Tags\"."
  (let (items)
    (dolist (entry index)
      (if (imenu--subalist-p entry)
          ;; ITEMS is newest first, as the `push' below builds it and the
          ;; final `nreverse' expects: the section's items go in one by one.
          ;; Appending them in order would be reversed by that `nreverse'.
          (dolist (item (tuned-tagbar--flatten-imenu (cdr entry) (car entry)))
            (push item items))
        (when (and (consp entry) (stringp (car entry)))
          (let ((name (copy-sequence (car entry))))
            (when section
              (put-text-property 0 (length name) 'tagbar-section section name))
            (push (cons name (cdr entry)) items)))))
    (nreverse items)))

(defun tuned-tagbar--read-imenu ()
  "Read the tags of the current buffer from a new imenu index.
A buffer with no usable imenu backend returns nil without asking imenu, so
an unsupported mode does not produce a message on every refresh."
  (when (tuned-tagbar--imenu-available-p)
    (let ((items (tuned-tagbar--flatten-imenu
                  ;; imenu keeps the first index it made, so hide that one.
                  (let ((imenu--index-alist nil)
                        (imenu-use-markers nil))
                    ;; imenu's own menu entry to rescan is not a tag.
                    (remove imenu--rescan-item
                            (imenu--make-index-alist t))))))
      ;; In code, what imenu leaves outside any section are the functions.
      (when (derived-mode-p 'prog-mode)
        (dolist (item items)
          (unless (get-text-property 0 'tagbar-section (car item))
            (put-text-property 0 (length (car item))
                               'tagbar-section "Functions" (car item)))))
      items)))

(defun tuned-tagbar--index-due-p ()
  "Non-nil when the current buffer's imenu index must be read again.
A buffer over `imenu-auto-rescan-maxout' characters takes long to read, so
while it has unsaved changes it is read only on request."
  (let ((tick (car tuned-tagbar--index)))
    (or (null tick)
        (and (/= tick (buffer-chars-modified-tick))
             (or (<= (buffer-size) imenu-auto-rescan-maxout)
                 (not (buffer-modified-p)))))))

(defun tuned-tagbar--index-stale-p ()
  "Non-nil when the current buffer changed since its index was read."
  (let ((tick (car tuned-tagbar--index)))
    (and tick (/= tick (buffer-chars-modified-tick)))))

(defun tuned-tagbar--imenu-items ()
  "Return the tags of the current buffer from its imenu index.
The index is read again only when `tuned-tagbar--index-due-p' says so.
The items are new conses with the positions the tags have now."
  (when (tuned-tagbar--index-due-p)
    (let ((items (tuned-tagbar--read-imenu)))
      (tuned-tagbar--release (cdr tuned-tagbar--index))
      (dolist (item items)
        (when (integer-or-marker-p (cdr item))
          ;; What is typed where a tag starts goes above the tag.
          (setcdr item (copy-marker (cdr item) t))))
      (setq tuned-tagbar--index (cons (buffer-chars-modified-tick) items))))
  (mapcar (lambda (item)
            (cons (car item)
                  (if (markerp (cdr item))
                      (marker-position (cdr item))
                    (cdr item))))
          (cdr tuned-tagbar--index)))

(defun tuned-tagbar--items ()
  "Return the tags of the current buffer, by the cheapest route.
Org needs only its headings, which are cheaper to find without imenu; other
modes use their imenu index."
  (if (derived-mode-p 'org-mode)
      (tuned-tagbar--org-items)
    (tuned-tagbar--imenu-items)))

(defun tuned-tagbar-refresh (&optional redraw)
  "Bring the tagbar up to date with its source buffer.
With REDRAW, as from the `g' key, read the source again and draw it even
when no tag changed, so that changed icon settings show."
  (interactive (list t))
  (when (tuned-tagbar--live-p)
    (when redraw
      (with-current-buffer (window-buffer tuned-tagbar--source-window)
        (when tuned-tagbar--index
          (setcar tuned-tagbar--index nil)))
      (with-current-buffer (window-buffer tuned-tagbar--window)
        (setq tuned-tagbar--signature nil)))
    (tuned-tagbar--render)))

(defun tuned-tagbar--signature-of (source items nerd)
  "Return what drawing ITEMS of SOURCE depends on, positions excepted.
NERD is the icon choice.  Two draws with an equal signature produce the
same text."
  (list source (buffer-name source) nerd tuned-tagbar-icon-style
        (mapcar (lambda (item)
                  (let ((name (car item)))
                    (list (substring-no-properties name)
                          (get-text-property 0 'org-imenu name)
                          (get-text-property 0 'tagbar-level name)
                          (tuned-tagbar--item-face name)
                          (tuned-tagbar--group-title item nil))))
                items)))

(defun tuned-tagbar--release (items)
  "Detach the markers of ITEMS, which the tagbar made.
A dead marker still slows every edit of its buffer until the next garbage
collection.  Emacs finds the marker to detach by walking the buffer's list,
newest first, so the items are taken last one first: the other order is
quadratic."
  (dolist (item (reverse items))
    (when (markerp (cdr item))
      (set-marker (cdr item) nil))))

(defun tuned-tagbar--release-all ()
  "Detach every marker of the drawn tags, and forget the draw."
  (tuned-tagbar--release tuned-tagbar--items)
  (setq tuned-tagbar--items nil
        tuned-tagbar--signature nil))

(defun tuned-tagbar--move-items (new)
  "Point the drawn tags at the positions of NEW, which has the same names.
The buffer text, its buttons and the folds stay as they are."
  (cl-loop for item in tuned-tagbar--items
           for fresh in new
           do (if (markerp (cdr item))
                  ;; Moving a marker is cheap; making and dropping one is not.
                  (set-marker (cdr item) (cdr fresh))
                (setcdr item (cdr fresh)))))

(defun tuned-tagbar--render ()
  "Show the tags of the attached source buffer in the tagbar.
Most edits change no tag, only where the tags are; then nothing is redrawn."
  (let* ((source (window-buffer tuned-tagbar--source-window))
         (tagbar (window-buffer tuned-tagbar--window))
         (items (with-current-buffer source (tuned-tagbar--items)))
         (stale (with-current-buffer source (tuned-tagbar--index-stale-p))))
    (with-current-buffer tagbar
      (let* ((nerd (tuned-tagbar--nerd-icons-p))
             (signature (tuned-tagbar--signature-of source items nerd)))
        (if (and (equal signature tuned-tagbar--signature)
                 (> (buffer-size) 0))
            (tuned-tagbar--move-items items)
          (tuned-tagbar--release tuned-tagbar--items)
          (dolist (item items)
            (when (integer-or-marker-p (cdr item))
              (setcdr item (set-marker (make-marker) (cdr item) source))))
          (tuned-tagbar--draw source items nerd)
          (setq tuned-tagbar--items items
                tuned-tagbar--signature signature))
        (setq header-line-format
              (tuned-tagbar--header source (length items) nerd stale))
        (setq tuned-tagbar--rendered-tick (buffer-chars-modified-tick source)
              tuned-tagbar--last-point nil)
        (when tuned-tagbar-follow-point
          (tuned-tagbar--update-current))))))

(defun tuned-tagbar--header (source count nerd &optional stale)
  "Return the header line for SOURCE with COUNT tags, with NERD icons or not.
STALE says the tags are older than the text, and how to read them again."
  (let ((icon (tuned-tagbar--icon 'file nerd))
        ;; A % in a header line is a format directive.
        (name (string-replace "%" "%%" (buffer-name source))))
    (concat " "
            ;; First, where a narrow window does not cut it off.
            (if stale (propertize "old: save or g  " 'face 'warning) "")
            (if (string-empty-p icon)
                ""
              (concat (propertize icon 'face (tuned-tagbar--icon-face 'file nerd))
                      " "))
            (propertize name 'face 'bold)
            (propertize (format "  %d" count) 'face 'tuned-tagbar-count))))

(defun tuned-tagbar--depths (items)
  "Return how deep each of ITEMS is below the shallowest, as a list.
Org headings have a level; other tags are all at one."
  (let* ((levels (mapcar (lambda (item)
                           (or (get-text-property 0 'tagbar-level (car item)) 1))
                         items))
         (top (if levels (apply #'min levels) 1)))
    (mapcar (lambda (level) (- level top)) levels)))

(defun tuned-tagbar--guide (depth last outline)
  "Return what stands before a tag: the lines that place it.
In an OUTLINE that is one line for each of the DEPTH levels above; in a plain
section a branch, closed for the LAST tag."
  (propertize
   (cond
    (outline
     (concat "  " (mapconcat #'identity
                             (make-list depth
                                        (tuned-tagbar--glyph "│ " "| "))
                             "")))
    (last (concat " " (tuned-tagbar--glyph "└ " "` ")))
    (t (concat " " (tuned-tagbar--glyph "├ " "| "))))
   'face 'tuned-tagbar-guide))

(defun tuned-tagbar--insert-heading (title items index folded nerd)
  "Insert the heading of section TITLE, number INDEX, holding ITEMS.
FOLDED picks the arrow; NERD the icons."
  (let* ((start (point))
         (kind (tuned-tagbar--section-kind title items))
         (icon (tuned-tagbar--icon kind nerd))
         (icon-p (not (string-empty-p icon)))
         (arrow (concat (if folded
                            (tuned-tagbar--glyph "▸" ">")
                          (tuned-tagbar--glyph "▾" "v"))
                        " ")))
    (insert-text-button (concat arrow (if icon-p (concat icon " ") "") title)
                        :type 'tuned-tagbar-group-button
                        'group index)
    (when icon-p
      (let ((icon-start (+ start (length arrow))))
        (put-text-property icon-start (+ icon-start (length icon))
                           'face (tuned-tagbar--icon-face kind nerd))))
    (insert (propertize (format "  %d" (length items))
                        'face 'tuned-tagbar-count)
            "\n")))

(defun tuned-tagbar--insert-item (item title guide nerd)
  "Insert the line of ITEM in section TITLE after GUIDE; return its entry."
  (let* ((start (point))
         (display (tuned-tagbar--display-name item nil))
         (label (substring-no-properties display))
         (level (get-text-property 0 'tagbar-level display))
         (kind (tuned-tagbar--item-kind item title))
         (icon (tuned-tagbar--icon kind nerd))
         (icon-p (not (string-empty-p icon))))
    (insert guide)
    (let ((button-start (point)))
      (insert-text-button
       (concat (if icon-p (concat icon " ") "") label)
       :type 'tuned-tagbar-item-button
       'item item
       'name label
       ;; A top heading stands out; the rest keep the face imenu gave.
       'face (cond ((eql level 1) 'bold)
                   (level 'default)
                   (t (tuned-tagbar--item-face display))))
      (when icon-p
        (put-text-property
         button-start (+ button-start (length icon))
         'face (if (and level (<= level 8))
                   (let ((face (intern (format "org-level-%d" level))))
                     (if nerd
                         (list (list :family tuned-tagbar-nerd-font) face)
                       face))
                 (tuned-tagbar--icon-face kind nerd)))))
    (insert "\n")
    (list :item item :name label :start start :end (point))))

(defun tuned-tagbar--draw (source items nerd)
  "Draw ITEMS of SOURCE in the current tagbar buffer, with NERD icons or not."
  (let ((groups (tuned-tagbar--grouped items nil))
        (inhibit-read-only t)
        (entries nil)
        (index 0))
    ;; Delete the old fold overlays before their text disappears.
    (dolist (group tuned-tagbar--groups)
      (when-let* ((overlay (plist-get group :overlay)))
        (delete-overlay overlay))
      (when-let* ((overlay (plist-get group :arrow-overlay)))
        (delete-overlay overlay)))
    (erase-buffer)
    (setq tuned-tagbar--entries nil
          tuned-tagbar--groups nil)
    (setq header-line-format
          (tuned-tagbar--header source (length items) nerd))
    (if (null groups)
        (insert (propertize "No tags in this buffer\n"
                            'face 'font-lock-comment-face))
      (dolist (section groups)
        (let* ((title (car section))
               (section-items (cdr section))
               (outline (get-text-property 0 'tagbar-level
                                           (car (car section-items))))
               (heading-start (point))
               (folded (gethash title tuned-tagbar--folded)))
          (tuned-tagbar--insert-heading title section-items index folded nerd)
          (let ((body-start (point))
                (tail section-items))
            (dolist (depth (tuned-tagbar--depths section-items))
              (push (tuned-tagbar--insert-item
                     (car tail) title
                     (tuned-tagbar--guide depth (null (cdr tail)) outline)
                     nerd)
                    entries)
              (setq tail (cdr tail)))
            (push (list :title title
                        :start body-start
                        :end (point)
                        :heading heading-start
                        :folded folded
                        :overlay nil
                        :arrow-overlay nil)
                  tuned-tagbar--groups))
          ;; A blank line sets the sections apart, folded or not.
          (insert "\n")
          (cl-incf index)))
      (setq tuned-tagbar--entries (nreverse entries)
            tuned-tagbar--groups (nreverse tuned-tagbar--groups))
      (dolist (group tuned-tagbar--groups)
        (when (plist-get group :folded)
          (tuned-tagbar--fold group t))))
    ;; A column of air at the left, without moving any position.
    (put-text-property (point-min) (point-max) 'line-prefix " ")
    (goto-char (point-min))
    (set-buffer-modified-p nil)))

;;; Folding

(defun tuned-tagbar--fold (group fold)
  "Fold GROUP when FOLD is non-nil; otherwise unfold it."
  (let* ((title (plist-get group :title))
         (overlay (plist-get group :overlay))
         (arrow (plist-get group :arrow-overlay)))
    (if fold
        (unless overlay
          (setq overlay (make-overlay (plist-get group :start)
                                      (plist-get group :end)))
          (overlay-put overlay 'invisible t)
          (plist-put group :overlay overlay))
      (when overlay
        (delete-overlay overlay)
        (plist-put group :overlay nil)))
    (unless arrow
      (setq arrow (make-overlay (plist-get group :heading)
                                (1+ (plist-get group :heading))))
      (plist-put group :arrow-overlay arrow))
    (overlay-put arrow 'display (if fold
                                    (tuned-tagbar--glyph "▸" ">")
                                  (tuned-tagbar--glyph "▾" "v")))
    (when tuned-tagbar--folded
      (puthash title fold tuned-tagbar--folded))
    (setf (plist-get group :folded) fold)))

(defun tuned-tagbar--button-toggle (button)
  "Fold or unfold the section whose heading is BUTTON."
  (let ((group-index (button-get button 'group)))
    (when-let* ((group (nth group-index tuned-tagbar--groups)))
      (tuned-tagbar--fold group (not (plist-get group :folded))))))

(defun tuned-tagbar--toggle-at-point ()
  "Fold a section at point, or preview the tag at point.
The preview shows the tag in the source window and keeps the tagbar
selected, as TAB does in Dired."
  (interactive)
  (if-let* ((group (tuned-tagbar--group-at-point)))
      (tuned-tagbar--fold group (not (plist-get group :folded)))
    (if-let* ((entry (tuned-tagbar--entry-at-point)))
        (tuned-tagbar--preview-item (plist-get entry :item))
      (user-error "No tag here"))))

;;; Jumping and navigation

(defun tuned-tagbar--jump-item (item)
  "Jump to ITEM in its source buffer."
  (unless (window-live-p tuned-tagbar--source-window)
    (user-error "The tagbar's source window is gone"))
  (select-window tuned-tagbar--source-window)
  (when-let* ((position (tuned-tagbar--item-position item)))
    (push-mark nil t)
    (goto-char position)
    (recenter)))

(defun tuned-tagbar-open-at-point ()
  "l: jump to the tag at point, or unfold the section heading at point.
The jump goes to the source window, as l opens the entry in Dired; a
heading that is already unfolded stays as it is."
  (interactive)
  (if-let* ((group (tuned-tagbar--group-at-point)))
      (when (plist-get group :folded)
        (tuned-tagbar--fold group nil))
    (tuned-tagbar--jump-at-point)))

(defun tuned-tagbar--group-of-entry (entry)
  "Return the rendered section that holds ENTRY."
  (let ((start (plist-get entry :start)))
    (seq-find (lambda (group)
                (and (<= (plist-get group :start) start)
                     (< start (plist-get group :end))))
              tuned-tagbar--groups)))

(defun tuned-tagbar-up ()
  "h: up a level, as h goes up a folder in Dired.
On a tag the cursor moves to its section heading; on an open section
heading the section folds.  `l' goes the other way."
  (interactive)
  (cond
   ((tuned-tagbar--group-at-point)
    (let ((group (tuned-tagbar--group-at-point)))
      (unless (plist-get group :folded)
        (tuned-tagbar--fold group t))))
   ((tuned-tagbar--entry-at-point)
    (when-let* ((group (tuned-tagbar--group-of-entry (tuned-tagbar--entry-at-point))))
      (goto-char (plist-get group :heading))))))

(defun tuned-tagbar--button-jump (button)
  "Jump to the tag of BUTTON."
  (tuned-tagbar--jump-item (button-get button 'item)))

(defun tuned-tagbar--jump-at-point ()
  "Jump to the tag at point."
  (interactive)
  (if-let* ((entry (tuned-tagbar--entry-at-point)))
      (tuned-tagbar--jump-item (plist-get entry :item))
    (user-error "No tag here")))

(defun tuned-tagbar--preview-item (item)
  "Show ITEM in the source window, but keep the tagbar selected."
  (let ((tagbar (selected-window)))
    (tuned-tagbar--jump-item item)
    (when (window-live-p tagbar)
      (select-window tagbar))))

(defun tuned-tagbar-next ()
  "Jump to the next tag."
  (interactive)
  (let ((entry (seq-find (lambda (entry)
                           (> (plist-get entry :start) (point)))
                         tuned-tagbar--entries)))
    (if entry
        (progn
          (goto-char (plist-get entry :start))
          (tuned-tagbar--preview-item (plist-get entry :item)))
      (user-error "No next tag"))))

(defun tuned-tagbar-previous ()
  "Jump to the previous tag."
  (interactive)
  (let ((entry (car (last (seq-filter
                           (lambda (entry)
                             (< (plist-get entry :start) (point)))
                           tuned-tagbar--entries)))))
    (if entry
        (progn
          (goto-char (plist-get entry :start))
          (tuned-tagbar--preview-item (plist-get entry :item)))
      (user-error "No previous tag"))))

;;; Following point

(defun tuned-tagbar--make-current-overlay ()
  "Return an overlay that marks a tag line: a tint and a bar at its left."
  (let ((overlay (make-overlay 1 1)))
    (overlay-put overlay 'face 'tuned-tagbar-current)
    (overlay-put overlay 'priority 1)
    (overlay-put overlay 'line-prefix
                 (propertize (tuned-tagbar--glyph "▎" ">")
                             'face 'tuned-tagbar-marker))
    overlay))

(defun tuned-tagbar--entry-enclosing-point (point)
  "Return the rendered entry that encloses POINT."
  (let (best best-position)
    (dolist (entry tuned-tagbar--entries)
      (let ((position (tuned-tagbar--item-position (plist-get entry :item))))
        (when (and position
                   (<= position point)
                   (or (null best) (> position best-position)))
          (setq best entry
                best-position position))))
    best))

(defun tuned-tagbar--update-current ()
  "Highlight the tag that encloses point in the source buffer."
  (when (and tuned-tagbar-follow-point
             (tuned-tagbar--live-p)
             (buffer-live-p (window-buffer tuned-tagbar--window)))
    (let ((tagbar (window-buffer tuned-tagbar--window))
          (point (window-point tuned-tagbar--source-window)))
      (with-current-buffer tagbar
        ;; A command that did not move point cannot change the current tag.
        (unless (eql point tuned-tagbar--last-point)
          (setq tuned-tagbar--last-point point)
          (let ((entry (tuned-tagbar--entry-enclosing-point point)))
            (unless (and tuned-tagbar--current-overlay
                         (overlayp tuned-tagbar--current-overlay))
              (setq tuned-tagbar--current-overlay
                    (tuned-tagbar--make-current-overlay)))
            (if entry
                (let ((start (plist-get entry :start)))
                  (move-overlay tuned-tagbar--current-overlay
                                start (plist-get entry :end))
                  ;; Keep the current tag visible without stealing the selection.
                  (let ((window tuned-tagbar--window))
                    (when (and (window-live-p window)
                               (not (invisible-p start))
                               (not (pos-visible-in-window-p start window)))
                      (with-selected-window window
                        (goto-char start)
                        (recenter)))))
              (delete-overlay tuned-tagbar--current-overlay))))))))

;;; Refresh hooks

(defun tuned-tagbar--schedule-refresh ()
  "Rebuild the tagbar after a short idle delay."
  (when (timerp tuned-tagbar--refresh-timer)
    (cancel-timer tuned-tagbar--refresh-timer))
  (setq tuned-tagbar--refresh-timer
        (run-with-idle-timer tuned-tagbar-refresh-delay nil
                             #'tuned-tagbar--refresh-if-dirty)))

(defun tuned-tagbar--refresh-if-dirty ()
  "Refresh the tagbar when the source buffer changed since the last render."
  (setq tuned-tagbar--refresh-timer nil)
  (when (tuned-tagbar--live-p)
    (let ((source (window-buffer tuned-tagbar--source-window))
          (tagbar (window-buffer tuned-tagbar--window)))
      (unless (and (buffer-live-p tagbar)
                   (with-current-buffer tagbar
                     (eql tuned-tagbar--rendered-tick
                          (buffer-chars-modified-tick source))))
        (tuned-tagbar-refresh)))))

(defun tuned-tagbar--after-change (&rest _)
  "Schedule a refresh after a change in the source buffer."
  (when (tuned-tagbar--live-p)
    (tuned-tagbar--schedule-refresh)))

(defun tuned-tagbar--after-save (&rest _)
  "Refresh the tagbar after the source buffer is saved."
  (when (tuned-tagbar--live-p)
    (tuned-tagbar-refresh)))

(defun tuned-tagbar--source-killed ()
  "Close the tagbar when its source buffer is killed."
  (when (eq (current-buffer) tuned-tagbar--source-buffer)
    (tuned-tagbar-close)))

(defun tuned-tagbar--hidden-in-panel-p ()
  "Non-nil when the tagbar is a panel tab that another tab hides now."
  (and tuned-tagbar--in-panel
       (tuned-tagbar--buffer)
       (window-live-p tuned-tagbar--source-window)))

(defun tuned-tagbar--post-command ()
  "Follow buffer switches and point changes in the source window."
  (when tuned-tagbar--in-panel
    ;; The panel window can be closed and opened again: find the tagbar in
    ;; whichever window shows it now, if any.
    (setq tuned-tagbar--window (get-buffer-window (tuned-tagbar--buffer)))
    ;; The window it described was deleted: describe another one, rather
    ;; than closing and showing whatever tab is behind.
    (when (and tuned-tagbar--window
               (not (window-live-p tuned-tagbar--source-window)))
      (setq tuned-tagbar--source-window (tuned-tagbar--source-window-for-open))))
  (if (not (tuned-tagbar--live-p))
      (unless (tuned-tagbar--hidden-in-panel-p)
        (tuned-tagbar-close))
    (let ((buffer (window-buffer tuned-tagbar--source-window)))
      (unless (eq buffer tuned-tagbar--source-buffer)
        (tuned-tagbar--set-source buffer)
        (tuned-tagbar-refresh))
      (tuned-tagbar--update-current))))

(defun tuned-tagbar--remove-source-hooks ()
  "Remove the refresh hooks from the buffer the tagbar watched."
  (when (buffer-live-p tuned-tagbar--source-buffer)
    (with-current-buffer tuned-tagbar--source-buffer
      (remove-hook 'after-change-functions #'tuned-tagbar--after-change t)
      (remove-hook 'after-save-hook #'tuned-tagbar--after-save t)
      (remove-hook 'after-revert-hook #'tuned-tagbar--after-save t)
      (remove-hook 'kill-buffer-hook #'tuned-tagbar--source-killed t))))

(defun tuned-tagbar--set-source (buffer)
  "Attach the tagbar to BUFFER, moving its refresh hooks."
  (tuned-tagbar--remove-source-hooks)
  (setq tuned-tagbar--source-buffer buffer)
  (with-current-buffer buffer
    (add-hook 'after-change-functions #'tuned-tagbar--after-change nil t)
    (add-hook 'after-save-hook #'tuned-tagbar--after-save nil t)
    (add-hook 'after-revert-hook #'tuned-tagbar--after-save nil t)
    (add-hook 'kill-buffer-hook #'tuned-tagbar--source-killed nil t)))

;;; Opening and closing

(defun tuned-tagbar--buffer-killed ()
  "Forget the tagbar window and its source hooks when its buffer is killed."
  (setq tuned-tagbar--window nil)
  (remove-hook 'post-command-hook #'tuned-tagbar--post-command)
  (tuned-tagbar--remove-source-hooks)
  (setq tuned-tagbar--source-buffer nil))

(defun tuned-tagbar--source-window-for-open ()
  "Return the window the tagbar should describe: the selected one.
From a side window, such as the panel, it is the most recently used window
that is not a side window."
  (let ((selected (selected-window)))
    (if (not (window-parameter selected 'window-side))
        selected
      (or (car (sort (seq-remove (lambda (window)
                                   (window-parameter window 'window-side))
                                 (window-list nil 'nomini))
                     (lambda (a b) (> (window-use-time a) (window-use-time b)))))
          selected))))

;;;###autoload
(defun tuned-tagbar-open (&optional buffer)
  "Show the tagbar for BUFFER, or for the selected window's buffer."
  (interactive)
  (let ((buffer (or buffer (window-buffer (tuned-tagbar--source-window-for-open)))))
    (unless (buffer-live-p buffer)
      (user-error "No live buffer to describe"))
    (when (minibufferp buffer)
      (user-error "The tagbar cannot describe the minibuffer"))
    (when (eq buffer (tuned-tagbar--buffer))
      (user-error "The tagbar cannot describe itself"))
    ;; A second call, from another window, describes that window's buffer.
    (when (window-live-p tuned-tagbar--window)
      (tuned-tagbar-close))
    (let ((tagbar (get-buffer-create tuned-tagbar--buffer-name)))
      (with-current-buffer tagbar
        (tuned-tagbar-mode)
        (setq tuned-tagbar--entries nil
              tuned-tagbar--groups nil
              tuned-tagbar--rendered-tick nil))
      (let ((panel (and (bound-and-true-p tuned-windows-panel-function)
                        (funcall tuned-windows-panel-function tagbar))))
        (setq tuned-tagbar--in-panel (and panel t)
              tuned-tagbar--source-window (tuned-tagbar--source-window-for-open)
              tuned-tagbar--window
              (or panel
                  (display-buffer-in-side-window
                   tagbar
                   `((side . ,tuned-tagbar-side)
                     (slot . 0)
                     (window-width . ,tuned-tagbar-width))))
              tuned-tagbar--source-buffer nil))
      (when (window-live-p tuned-tagbar--window)
        ;; The panel switches tabs in its window, so only a tagbar window of
        ;; its own is dedicated to it.
        (unless tuned-tagbar--in-panel
          (set-window-dedicated-p tuned-tagbar--window t)
          (window-preserve-size tuned-tagbar--window t))
        (tuned-tagbar--set-source buffer)
        (add-hook 'post-command-hook #'tuned-tagbar--post-command)
        (tuned-tagbar-refresh)
        (message "Tagbar: %s" (buffer-name buffer)))
      tuned-tagbar--window)))

;;;###autoload
(defun tuned-tagbar-close ()
  "Close the tagbar."
  (interactive)
  (remove-hook 'post-command-hook #'tuned-tagbar--post-command)
  (when (timerp tuned-tagbar--refresh-timer)
    (cancel-timer tuned-tagbar--refresh-timer))
  (setq tuned-tagbar--refresh-timer nil)
  (tuned-tagbar--remove-source-hooks)
  (setq tuned-tagbar--source-buffer nil)
  (let ((window tuned-tagbar--window)
        (buffer (tuned-tagbar--buffer)))
    (setq tuned-tagbar--window nil
          tuned-tagbar--source-window nil)
    ;; In the panel only the tab goes: killing the buffer below makes the
    ;; panel show another tab.  A window of its own is deleted.
    (when (and (window-live-p window) (not tuned-tagbar--in-panel))
      (ignore-errors (delete-window window)))
    (setq tuned-tagbar--in-panel nil)
    (when (buffer-live-p buffer)
      (kill-buffer buffer))))

;;;###autoload
(defun tuned-tagbar-toggle ()
  "Toggle the Tagbar-like imenu sidebar."
  (interactive)
  (cond
   ((and (window-live-p tuned-tagbar--window)
         (eq (window-buffer tuned-tagbar--window) (tuned-tagbar--buffer)))
    (tuned-tagbar-close))
   ;; A panel tab behind another tab: bring it to the front.
   ((tuned-tagbar--hidden-in-panel-p)
    (setq tuned-tagbar--window
          (funcall tuned-windows-panel-function (tuned-tagbar--buffer))))
   (t (tuned-tagbar-open))))

;;; Evil: the normal state would take n, p, g and q first.

(require 'evil nil t)
(with-eval-after-load 'evil
  (evil-set-initial-state 'tuned-tagbar-mode 'normal)
  (evil-define-key* 'normal tuned-tagbar-mode-map
    (kbd "RET") #'tuned-tagbar--jump-at-point
    (kbd "<return>") #'tuned-tagbar--jump-at-point
    (kbd "TAB") #'tuned-tagbar--toggle-at-point
    (kbd "<backtab>") #'tuned-tagbar--toggle-at-point
    "l" #'tuned-tagbar-open-at-point
    "h" #'tuned-tagbar-up
    "n" #'tuned-tagbar-next
    "p" #'tuned-tagbar-previous
    "g" #'tuned-tagbar-refresh
    "q" #'tuned-tagbar-close))

(provide 'tuned-tagbar)
;;; tuned-tagbar.el ends here
