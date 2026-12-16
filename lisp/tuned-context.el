;;; tuned-context.el --- The enclosing definitions, on the window's first line -*- lexical-binding: t; -*-

;; Author: Xueliang Zhong
;; Version: 0.1.0
;; Package-Requires: ((emacs "30.1"))
;; Keywords: convenience, languages

;;; Commentary:
;; As the sticky scroll of other editors: the header line of a source window
;; names the definitions that its first line is inside, outermost first, as
;; in "class Parser › def parse(self):".  A definition whose own line is on
;; screen is not repeated.  With nothing to name the header line is not
;; shown at all: in a small window every row counts.
;;
;; The nesting is read from the indentation, so it needs no parser and works
;; in every programming mode.  A block is open at the top line when no line
;; between them is indented as little as its head; blank lines, comments,
;; strings and lone brackets say nothing.
;;
;; Speed: a regexp search jumps straight to the next line indented less, so a
;; look costs one jump for each level of nesting, however far up it is, and
;; no further than `tuned-context-max-chars'.  The header reads nothing below
;; the first line, so it is kept through every edit there, and typing costs a
;; comparison.  It is computed again when the text above, the top line or the
;; window's width changes.
;;
;; lean/Tuned/Context.lean proves that the jumps find exactly the open blocks,
;; that the kept header is never stale, and that showing and hiding it settle.

;;; Code:

(require 'face-remap)
(require 'seq)
(require 'subr-x)
(require 'tuned-modeline) ; `tuned-modeline--blend'; the mode is not turned on

(defgroup tuned-context nil
  "The enclosing definitions on the header line."
  :group 'convenience
  :prefix "tuned-context-")

(defcustom tuned-context-max-chars 300000
  "How far above the top line a definition is looked for, in characters."
  :type 'natnum)

(defface tuned-context-bar '((t :inherit mode-line-inactive :weight bold :extend t))
  "The header line of a source window: a bar apart from the text.
Its colours are mixed from the theme's by `tuned-context--set-faces'.  The
definitions on it keep their own syntax colours.")

(defface tuned-context-separator '((t :inherit font-lock-constant-face :weight bold))
  "What stands between two definitions on the header line.")

(defconst tuned-context--lisp-definition
  "([^ \t\n()]*def[^ \t\n()]*\\_>"
  "What the head of a definition looks like in a Lisp.")

(defconst tuned-context--definition
  (concat "\\_<\\(?:def\\|class\\|fn\\|func\\|function\\|fun\\|struct\\|enum\\|union"
          "\\|impl\\|trait\\|interface\\|module\\|namespace\\|sub\\|proc"
          "\\|theorem\\|lemma\\|instance\\|structure\\|inductive\\)\\_>"
          ;; A C-like signature: a name before "(", no "=" before it.
          "\\|\\`[^=(\n]*[[:alnum:]_>~][ \t]*(")
  "What the head of a definition looks like elsewhere.")

(defconst tuned-context--control
  (concat "\\`\\(?:if\\|for\\|foreach\\|while\\|switch\\|else\\|elif\\|return\\|do"
          "\\|case\\|with\\|try\\|except\\|catch\\|match\\|when\\|unless\\)\\_>")
  "Heads of blocks that are not definitions.")

;;; The walk

(defvar tuned-context--reached 0
  "The end of the line the last `tuned-context--bound' read: the last
position its header depends on.")

(defun tuned-context--skip-p ()
  "Non-nil if the line at point, its beginning, says nothing about nesting.
Point is left there."
  (save-excursion
    (or (nth 8 (syntax-ppss))           ; inside a string or a comment
        (progn
          (skip-chars-forward " \t")
          (or (eolp)
              (and comment-start-skip (looking-at-p comment-start-skip))
              ;; Lone brackets, lines that close a block, preprocessor
              ;; lines and labels such as "public:".
              (looking-at-p
               (concat "[]})]\\|[[({;,]+[ \t]*$"
                       "\\|#[ \t]*\\(?:if\\|el\\|endif\\|define\\|include\\|pragma\\)"
                       "\\|[[:alnum:]_]+:[ \t]*$")))))))

(defun tuned-context--walk (top bound)
  "Return where the blocks open at TOP begin, nearest first.
TOP is the start of a line and BOUND its indentation.  See
`jumps_are_the_walk' in lean/Tuned/Context.lean."
  (save-excursion
    (goto-char top)
    (let ((limit (max (point-min) (- top tuned-context-max-chars)))
          found)
      (while (and (> bound 0)
                  ;; A line with a smaller column has no more characters of
                  ;; indentation than that, so none is passed over.
                  (re-search-backward
                   (format "^[ \t]\\{0,%d\\}[^ \t\n]" (1- bound)) limit t))
        (forward-line 0)
        (when (and (< (current-indentation) bound)
                   (not (tuned-context--skip-p)))
          (push (point) found)
          (setq bound (current-indentation))))
      (nreverse found))))

(defun tuned-context--bound (top)
  "Return the indentation that the line starting at TOP is nested at.
A line that says nothing takes that of the next line that does; a closing
bracket is inside the block it closes."
  (save-excursion
    (goto-char top)
    (if (progn (skip-chars-forward " \t") (looking-at-p "[]})]"))
        (progn (setq tuned-context--reached (line-end-position))
               (1+ (current-indentation)))
      (forward-line 0)
      (let ((left 100))
        (while (and (> left 0) (not (eobp)) (tuned-context--skip-p))
          (forward-line 1)
          (setq left (1- left))))
      (setq tuned-context--reached (line-end-position))
      (current-indentation))))

(defun tuned-context--definition-p (text)
  "Non-nil if TEXT, a line without its indentation, heads a definition."
  (let ((case-fold-search nil))
    (if (derived-mode-p 'lisp-data-mode)
        (string-match-p (concat "\\`" tuned-context--lisp-definition) text)
      (and (not (string-match-p tuned-context--control text))
           (string-match-p tuned-context--definition text)))))

(defun tuned-context--chain (top)
  "Return the heads of the definitions around the line at TOP, outermost first."
  (save-excursion
    (save-restriction
      (widen)
      (save-match-data
        (let (chain)
          (dolist (position (tuned-context--walk top (tuned-context--bound top)))
            (goto-char position)
            (when (tuned-context--definition-p
                   (string-trim (buffer-substring-no-properties
                                 position (line-end-position))))
              ;; The line may never have been on screen.
              (when font-lock-mode
                (font-lock-ensure position (line-end-position)))
              (push (string-trim (buffer-substring position (line-end-position)))
                    chain)))
          chain)))))

;;; Colours

;; Mixed from the theme in use, as the mode line's are.  A face spec that
;; asks for a light or a dark background picked the light one in a window
;; with a dark theme.
(defun tuned-context--set-faces (&rest _)
  "Mix the header line's background and underline from the theme's colours."
  (when (or (display-graphic-p) (>= (display-color-cells) 256))
    (let ((bg (face-background 'default nil t))
          (accent (face-foreground 'font-lock-function-name-face nil t)))
      ;; A frameless daemon has no colours yet: the next frame runs this again.
      (when-let* (((and bg accent))
                  (bar (tuned-modeline--blend bg accent 0.18))
                  (line (tuned-modeline--blend bg accent 0.65)))
        (set-face-attribute 'tuned-context-bar nil
                            :background bar
                            :underline (list :color line :position t))))))

;;; The header line

(defun tuned-context--format (chain width)
  "Return the header for CHAIN in a window WIDTH columns wide.
The innermost definition matters most: outer ones give way first.  Each `%'
is doubled, since the header line reads it as a mode-line construct."
  (if (null chain)
      ""
    (let* ((separator (propertize (if (char-displayable-p ?›) " › " " > ")
                                  'face 'tuned-context-separator))
           (names chain)
           (text (string-join names separator)))
      (while (and (cdr names) (> (string-width text) width))
        (setq names (cdr names)
              text (concat "…" separator (string-join names separator))))
      ;; The doubled sign keeps the colour of the one it doubles.
      (replace-regexp-in-string
       "%" (lambda (sign) (concat sign sign))
       (truncate-string-to-width text width nil nil "…") t t))))

;; A window keeps (KEY TICK REACH . HEADER): the header is good while the
;; buffer's text is at TICK, and REACH is the last position it read.

(defvar-local tuned-context--before 0
  "The text's tick before the change being made.")

(defun tuned-context--before-change (&rest _)
  "Remember which text is about to change."
  (setq tuned-context--before (buffer-chars-modified-tick)))

(defun tuned-context--after-change (beg &rest _)
  "Carry the kept headers over a change that begins at BEG, if they can be.
A header read nothing past its reach.  Only a header of the text as it was
just before is carried: after a change made with the hooks held off, none is."
  (dolist (window (get-buffer-window-list (current-buffer) 'no-minibuffer t))
    (when-let* ((kept (window-parameter window 'tuned-context))
                ((eql (nth 1 kept) tuned-context--before))
                ((> beg (nth 2 kept))))
      (setcar (cdr kept) (buffer-chars-modified-tick)))))

(defun tuned-context--for (window start)
  "Return the header of WINDOW when its first line begins at START."
  (let ((key (list (current-buffer) major-mode start
                   (window-body-width window)))
        (kept (window-parameter window 'tuned-context)))
    (if (and (equal (car kept) key)
             (eql (nth 1 kept) (buffer-chars-modified-tick)))
        (nthcdr 3 kept)
      (let* ((tuned-context--reached (point-max))
             (header (condition-case nil
                         (tuned-context--format
                          (tuned-context--chain
                           (save-excursion
                             (save-restriction
                               (widen)
                               (goto-char (min start (point-max)))
                               (line-beginning-position))))
                          (nth 3 key))
                       ;; Never an error in redisplay.
                       (error ""))))
        (set-window-parameter
         window 'tuned-context
         (cons key (cons (buffer-chars-modified-tick)
                         (cons tuned-context--reached header))))
        header))))

(defun tuned-context--header ()
  "Return the header line of the selected window."
  (tuned-context--for (selected-window) (window-start (selected-window))))

;;; Only when there is something to say

;; A window's `header-line-format' parameter, `none', takes the row back
;; without touching the buffer's.  It is decided outside the header line
;; itself, which cannot remove the row it is being drawn in.

(defun tuned-context--fit (window &optional start)
  "Show the header line of WINDOW only if it has something to name.
START is where its first line begins, when `window-start' is not yet it."
  (when (window-live-p window)
    (with-current-buffer (window-buffer window)
      (when (eq header-line-format tuned-context--construct)
        (let ((want (and (equal (tuned-context--for
                                 window (or start (window-start window)))
                                "")
                         'none)))
          (unless (eq (window-parameter window 'header-line-format) want)
            (set-window-parameter window 'header-line-format want)
            (set-window-parameter window 'tuned-context-hidden want)
            (force-mode-line-update)))))))

(defun tuned-context--release (window)
  "Give WINDOW its header line back, if this mode took it."
  (when (window-parameter window 'tuned-context-hidden)
    (set-window-parameter window 'header-line-format nil)
    (set-window-parameter window 'tuned-context-hidden nil)))

(defun tuned-context--windows (&optional frame)
  "Fit every window of FRAME, and free those showing another buffer."
  (dolist (window (window-list frame 'no-minibuffer))
    (if (and tuned-context-mode
             (eq (buffer-local-value 'header-line-format (window-buffer window))
                 tuned-context--construct))
        (tuned-context--fit window)
      (tuned-context--release window))))

(defun tuned-context--after-command ()
  "An edit may give the top line a definition without scrolling."
  (when (eq (window-buffer) (current-buffer))
    (tuned-context--fit (selected-window))))

;;; The mode

(defvar tuned-context-mode)

(defvar-local tuned-context--remap nil
  "The face remapping that draws this buffer's header line as a bar.")

(defconst tuned-context--construct '(:eval (tuned-context--header))
  "The header line this mode gives a buffer.")

(defun tuned-context--setup ()
  "Give a source file's buffer the header line, unless it has another."
  (when (and buffer-file-name
             (derived-mode-p 'prog-mode)
             (not header-line-format))
    (setq-local header-line-format tuned-context--construct
                tuned-context--remap
                (face-remap-add-relative 'header-line 'tuned-context-bar))
    (add-hook 'window-scroll-functions #'tuned-context--fit nil t)
    (add-hook 'post-command-hook #'tuned-context--after-command nil t)
    (add-hook 'before-change-functions #'tuned-context--before-change nil t)
    (add-hook 'after-change-functions #'tuned-context--after-change nil t)))

;;;###autoload
(define-minor-mode tuned-context-mode
  "Name the enclosing definitions on the header line of source windows."
  :global t
  (dolist (buffer (buffer-list))
    (with-current-buffer buffer
      (if tuned-context-mode
          (tuned-context--setup)
        (when (eq header-line-format tuned-context--construct)
          (kill-local-variable 'header-line-format)
          (face-remap-remove-relative tuned-context--remap)
          (remove-hook 'window-scroll-functions #'tuned-context--fit t)
          (remove-hook 'post-command-hook #'tuned-context--after-command t)
          (remove-hook 'before-change-functions #'tuned-context--before-change t)
          (remove-hook 'after-change-functions #'tuned-context--after-change t)))))
  (if tuned-context-mode
      (progn
        (tuned-context--set-faces)
        (add-hook 'after-change-major-mode-hook #'tuned-context--setup)
        (add-hook 'enable-theme-functions #'tuned-context--set-faces)
        (add-hook 'server-after-make-frame-hook #'tuned-context--set-faces)
        (add-hook 'window-buffer-change-functions #'tuned-context--windows)
        (mapc #'tuned-context--windows (frame-list)))
    (remove-hook 'after-change-major-mode-hook #'tuned-context--setup)
    (remove-hook 'enable-theme-functions #'tuned-context--set-faces)
    (remove-hook 'server-after-make-frame-hook #'tuned-context--set-faces)
    (remove-hook 'window-buffer-change-functions #'tuned-context--windows)
    (mapc #'tuned-context--windows (frame-list))))

(provide 'tuned-context)
;;; tuned-context.el ends here
