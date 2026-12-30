;;; tuned-modeline.el --- A light, fast mode line in the lualine style -*- lexical-binding: t; -*-

;; Author: Xueliang Zhong
;; Version: 0.1.0
;; Package-Requires: ((emacs "30.1"))
;; Keywords: faces, convenience

;;; Commentary:
;; Flat blocks, as in Neovim's lualine:
;;
;;   NORMAL | branch | name [+] busy Narrow loader ...  utf-8  os  type | Top | 1:49
;;
;; The mode block and the branch take the colour of the Evil state; all
;; colours come from the theme that is on.  An unselected window shows its
;; number, the name and the position, dimmed, with the marks and the loader.
;;
;; The line shows state, not features: no minor mode is named unless it is in
;; `tuned-modeline-minor-modes'.  A buffer at work sets `tuned-modeline-busy';
;; a narrowed one says so.
;;
;; Speed.  The mode line is drawn on nearly every command, in every window,
;; so drawing it does no I/O and calls no VC: the branch is read from
;; .git/HEAD when a file is visited, saved or shown, and kept in the buffer.
;; Position is left to the display engine (`%p', `%l', `%C').
;;
;; The marks and the loader of `tuned-spinner' are part of the format, after
;; the name, and their room is set aside first, so a narrow window does not
;; cut them off.
;;
;; `tuned-modeline-mode' turns it on; turning it off restores the old mode
;; line.

;;; Code:

(eval-when-compile (require 'tuned-tel))

(require 'seq)
(require 'subr-x)
(require 'tuned-spinner)

(defvar evil-state)
(defvar evil-visual-selection)
(defvar evil-this-macro)

(defgroup tuned-modeline nil
  "A light mode line in the lualine style."
  :group 'mode-line)

(defcustom tuned-modeline-icons 'auto
  "Whether to draw Nerd Font icons.
`auto' draws them on a graphical display with a Nerd Font installed.
Set t for a terminal whose font has them, nil for text only."
  :type '(choice (const auto) (const :tag "Yes" t) (const :tag "No" nil)))

(defcustom tuned-modeline-minor-modes nil
  "Minor modes whose lighter is shown; the lighters of the others are not."
  :type '(repeat symbol))

(defcustom tuned-modeline-window-digits "❶❷❸❹❺❻❼❽❾"
  "The characters that stand for the window numbers 1, 2 and so on.
A number past the end of the string, or a character the display cannot show,
gives the plain number.  Set to \"\" for plain numbers always.  These are
Unicode symbols, not Nerd Font icons: the usual system fonts have them."
  :type 'string)

;; ============================================================
;; Faces
;; ============================================================
;; The colours are set from the theme by `tuned-modeline--set-faces'.  Until
;; then, and on a terminal with too few colours, the blocks are inverse video.

(defvar tuned-modeline-pending-state nil
  "The Evil state to show while Evil is not loaded yet, or nil.
A start that draws the mode line before loading Evil sets it, so that the
mode block does not change on the way.")

(defconst tuned-modeline--accents
  '((normal . font-lock-function-name-face)
    (insert . success)
    (visual . font-lock-keyword-face)
    (replace . error)
    (other . warning))
  "For each kind of state, the theme face whose foreground is its colour.")

(defface tuned-modeline-normal '((t :inverse-video t)) "Mode block, normal state.")
(defface tuned-modeline-insert '((t :inverse-video t)) "Mode block, insert state.")
(defface tuned-modeline-visual '((t :inverse-video t)) "Mode block, visual state.")
(defface tuned-modeline-replace '((t :inverse-video t)) "Mode block, replace state.")
(defface tuned-modeline-other '((t :inverse-video t)) "Mode block, other states.")
(defface tuned-modeline-normal-section '((t)) "Branch section, normal state.")
(defface tuned-modeline-insert-section '((t)) "Branch section, insert state.")
(defface tuned-modeline-visual-section '((t)) "Branch section, visual state.")
(defface tuned-modeline-replace-section '((t)) "Branch section, replace state.")
(defface tuned-modeline-other-section '((t)) "Branch section, other states.")
(defface tuned-modeline-git-icon '((t :foreground "#e8590c")) "The Git icon.")

(defun tuned-modeline--blend (from to ratio)
  "The colour RATIO of the way from FROM to TO, as #RRGGBB, or nil."
  (let ((a (and from (color-values from)))
        (b (and to (color-values to))))
    (when (and a b)
      (apply #'format "#%02x%02x%02x"
             (seq-mapn (lambda (x y) (round (+ x (* ratio (- y x))) 257))
                       a b)))))

(defun tuned-modeline--set-faces (&rest _)
  "Derive the mode line's colours from the current theme."
  (when (or (display-graphic-p) (>= (display-color-cells) 256))
    (let ((bg (face-background 'default nil t))
          (fg (face-foreground 'default nil t)))
      ;; A frameless daemon has no colours yet: the next frame runs this again.
      (when-let* (((and bg fg))
                  (bar (tuned-modeline--blend bg fg 0.05))
                  (section (tuned-modeline--blend bg fg 0.14)))
        (set-face-attribute 'mode-line nil
                            :background bar :foreground fg
                            :box nil :overline nil :underline nil)
        (set-face-attribute 'mode-line-inactive nil
                            :background bar
                            :foreground (tuned-modeline--blend bg fg 0.45)
                            :box nil :overline nil :underline nil)
        (pcase-dolist (`(,kind . ,source) tuned-modeline--accents)
          (let ((accent (or (face-foreground source nil t) fg)))
            (set-face-attribute
             (intern (format "tuned-modeline-%s" kind)) nil
             :inverse-video nil :background accent :foreground bg)
            (set-face-attribute
             (intern (format "tuned-modeline-%s-section" kind)) nil
             :background section :foreground accent)))))))

;; ============================================================
;; Git branch, read ahead of redisplay
;; ============================================================

(defvar-local tuned-modeline--branch nil
  "Branch of this buffer's repository, or nil.")

(defun tuned-modeline--file-head (file)
  "The first line of FILE, or nil when it cannot be read."
  (ignore-errors
    (with-temp-buffer
      (insert-file-contents file nil 0 512)
      (buffer-substring (point-min) (line-end-position)))))

(defun tuned-modeline--git-dir (dir)
  "The Git directory of the repository holding DIR, or nil."
  ;; COMMIT_EDITMSG and its like live inside the Git directory itself.
  (if (and (string-search "/.git/" dir)
           (file-exists-p (expand-file-name "HEAD" dir)))
      dir
    (when-let* ((root (locate-dominating-file dir ".git")))
      (let ((dot (expand-file-name ".git" root)))
        (if (file-directory-p dot)
            dot
          ;; A worktree or submodule: a file that names the directory.
          (when-let* ((line (tuned-modeline--file-head dot))
                      ((string-prefix-p "gitdir: " line)))
            (expand-file-name (substring line 8) root)))))))

(defun tuned-modeline--parse-head (head)
  "The branch that the first line HEAD of a HEAD file names.
A detached head gives its short hash; anything shorter gives nil."
  (cond ((string-prefix-p "ref: refs/heads/" head) (substring head 16))
        ((>= (length head) 7) (substring head 0 7))))

(tel-declare tuned-modeline--parse-head ((head string)) (or null string))

(tel-theorem modeline-parse-ref ((branch string))
  :prop (equal (tuned-modeline--parse-head (concat "ref: refs/heads/" branch))
               branch)
  :by-lean "
    unfold tuned_modeline__parse_head
    have hlen : \"ref: refs/heads/\".length = 16 := by decide
    have hpre : ['r', 'e', 'f', ':', ' ', 'r', 'e', 'f', 's', '/', 'h', 'e', 'a', 'd', 's', '/'].isPrefixOf (\"ref: refs/heads/\" ++ branch).toList = true := by
      rw [String.toList_append, List.isPrefixOf_iff_prefix]
      exact List.prefix_append _ _
    rw [if_pos hpre]
    simp only [Option.some.injEq]
    rw [String.toList_append, String.length_append, hlen]
    rw [← String.length_toList (s := branch)]
    change String.ofList
      (List.drop (\"ref: refs/heads/\".toList.length)
        (List.take (\"ref: refs/heads/\".toList.length + branch.toList.length)
          (\"ref: refs/heads/\".toList ++ branch.toList))) = branch
    rw [List.take_length_add_append, List.take_length, List.drop_append_length, String.ofList_toList]
  ")

(tel-theorem modeline-parse-detached ((head string))
  :prop (implies (and (not (string-prefix-p "ref: refs/heads/" head))
                      (<= 7 (length head)))
                 :then (and (equal (tuned-modeline--parse-head head)
                                   (substring head 0 7))
                            (= (length (substring head 0 7)) 7)))
  :by-lean "
    intro h
    unfold tuned_modeline__parse_head
    simp [h.1, h.2, String.length_toList]
  ")

(defun tuned-modeline--read-branch (dir)
  "The branch checked out in DIR, a short hash when detached, or nil.
A remote DIR gives nil: the mode line is not worth a round trip."
  (unless (file-remote-p dir)
    (when-let* ((git (tuned-modeline--git-dir (expand-file-name dir)))
                (head (tuned-modeline--file-head (expand-file-name "HEAD" git))))
      (tuned-modeline--parse-head head))))

(defun tuned-modeline-refresh-branch (&rest _)
  "Read the current buffer's branch again."
  (unless (string-prefix-p " " (buffer-name))
    (setq tuned-modeline--branch (tuned-modeline--read-branch default-directory))))

(defun tuned-modeline--refresh-shown (&optional frame &rest _)
  "Read again the branch of every buffer shown on FRAME.
This follows a checkout made outside the buffer."
  (dolist (window (window-list (and (framep frame) frame) 'no-minibuffer))
    (with-current-buffer (window-buffer window)
      (tuned-modeline-refresh-branch))))

(defun tuned-modeline--after-focus ()
  "Refresh the branches when Emacs gets the focus back."
  (when (seq-some (lambda (frame) (eq (frame-focus-state frame) t)) (frame-list))
    (tuned-modeline--refresh-shown)
    (force-mode-line-update t)))

;; ============================================================
;; Segments
;; ============================================================

(defvar tuned-modeline--icons-cache 'unknown
  "Whether `auto' draws icons, once a graphical frame has been asked.")

(defconst tuned-modeline--icon-font "Hack Nerd Font Mono"
  "A Nerd Font preferred for the icons; any Symbols Nerd Font works too.")

(defun tuned-modeline--find-icons ()
  "Find a Nerd Font for the icons and map their characters to it."
  (when-let* ((font (seq-find (lambda (name) (find-font (font-spec :family name)))
                              (list "Symbols Nerd Font Mono"
                                    tuned-modeline--icon-font
                                    "JetBrainsMono Nerd Font Mono"))))
    (set-fontset-font t '(#xe700 . #xe8ef) (font-spec :family font))
    (set-fontset-font t '(#xf000 . #xf2ff) (font-spec :family font))
    t))

(defun tuned-modeline--icons-p ()
  "Non-nil when icons are to be drawn."
  (cond ((not (eq tuned-modeline-icons 'auto)) tuned-modeline-icons)
        ((not (display-graphic-p)) nil)
        (t (when (eq tuned-modeline--icons-cache 'unknown)
             (setq tuned-modeline--icons-cache (tuned-modeline--find-icons)))
           tuned-modeline--icons-cache)))

(defconst tuned-modeline--type-icons
  '(("emacs-lisp" . #xe779) ("lisp-interaction" . #xe779) ("python" . #xe73c)
    ("c" . #xe771) ("c++" . #xe771) ("rust" . #xe7a8) ("go" . #xe724)
    ("java" . #xe738) ("js" . #xe781) ("typescript" . #xe8ca) ("sh" . #xe795)
    ("bash" . #xe795) ("eshell" . #xf120) ("term" . #xf120) ("org" . #xe633)
    ("markdown" . #xe73e) ("git-commit" . #xe702) ("diff" . #xe702)
    ("dired" . #xf07b) ("tuned-dired" . #xf07b))
  "Nerd Font character for a file type, by major mode name.")

(defun tuned-modeline--type-name (name)
  "The major mode NAME without its suffix."
  (cond ((string-suffix-p "-ts-mode" name) (substring name 0 -8))
        ((string-suffix-p "-mode" name) (substring name 0 -5))
        (t name)))

(tel-declare tuned-modeline--type-name ((name string)) string)

(tel-theorem modeline-type-name-ts ((base string))
  :prop (equal (tuned-modeline--type-name (concat base "-ts-mode")) base)
  :by-lean "
    unfold tuned_modeline__type_name
    have hlen : \"-ts-mode\".length = 8 := by decide
    have hsuf : ['-', 't', 's', '-', 'm', 'o', 'd', 'e'].isSuffixOf (base ++ \"-ts-mode\").toList = true := by
      rw [String.toList_append, List.isSuffixOf_iff_suffix]
      exact List.suffix_append _ _
    rw [if_pos hsuf]
    simp only [List.drop_zero, String.ofList_inj]
    rw [String.toList_append, String.length_append, hlen]
    rw [← String.length_toList (s := base)]
    change String.ofList
      (List.take (base.toList.length + 8 - 8)
        (base.toList ++ \"-ts-mode\".toList)) = base
    rw [Nat.add_sub_cancel, List.take_left, String.ofList_toList]
  ")

(tel-theorem modeline-type-name-mode ((base string))
  :prop (implies (not (string-suffix-p "-ts-mode" (concat base "-mode")))
                 :then (equal (tuned-modeline--type-name (concat base "-mode")) base))
  :by-lean "
    intro h
    unfold tuned_modeline__type_name
    have hnot : (['-', 't', 's', '-', 'm', 'o', 'd', 'e'] : List Char).isSuffixOf (base ++ \"-mode\").toList ≠ true := by
      simpa using h
    rw [if_neg hnot]
    have hlen : \"-mode\".length = 5 := by decide
    have hpre : ['-', 'm', 'o', 'd', 'e'].isSuffixOf (base ++ \"-mode\").toList = true := by
      rw [String.toList_append, List.isSuffixOf_iff_suffix]
      exact List.suffix_append _ _
    rw [if_pos hpre]
    simp only [List.drop_zero, String.ofList_inj]
    rw [String.toList_append, String.length_append, hlen]
    rw [← String.length_toList (s := base)]
    change String.ofList
      (List.take (base.toList.length + 5 - 5)
        (base.toList ++ \"-mode\".toList)) = base
    rw [Nat.add_sub_cancel, List.take_left, String.ofList_toList]
  ")

(defun tuned-modeline--type ()
  "The buffer's file type."
  (if (bound-and-true-p git-commit-mode)
      "git-commit"
    (tuned-modeline--type-name (symbol-name major-mode))))

(tel-type modeline-evil (member off normal insert visual replace operator motion emacs))
(tel-type modeline-select (member char line block))
(tel-type modeline-kind (member normal insert visual replace other))

(defun tuned-modeline--state-of (local-mode evil-state selection pending)
  "Return (KIND . LABEL) for the Evil state inputs."
  (pcase (if local-mode evil-state pending)
    ('normal '(normal . "NORMAL"))
    ('insert '(insert . "INSERT"))
    ('visual (cons 'visual (pcase selection
                             ('line "V-LINE")
                             ('block "V-BLOCK")
                             (_ "VISUAL"))))
    ('replace '(replace . "REPLACE"))
    ('operator '(other . "O-PENDING"))
    ('motion '(other . "MOTION"))
    (_ '(other . "EMACS"))))

(tel-declare tuned-modeline--state-of
  ((local-mode bool)
   (evil-state modeline-evil)
   (selection modeline-select)
   (pending modeline-evil))
  (cons modeline-kind string))

(tel-theorem modeline-state-told-apart
  ((local-mode bool)
   (evil-state modeline-evil)
   (selection modeline-select)
   (pending modeline-evil))
  :prop (and (not (equal (cdr (tuned-modeline--state-of
                               local-mode evil-state selection pending))
                         ""))
             (iff (equal (car (tuned-modeline--state-of
                               local-mode evil-state selection pending))
                         'normal)
                  (if local-mode
                      (equal evil-state 'normal)
                    (equal pending 'normal))))
  :by-lean "
    cases local_mode <;> cases evil_state <;> cases selection <;> cases pending <;>
      decide
  ")

(defun tuned-modeline--state ()
  "A cons (KIND . LABEL) for the Evil state of the current buffer."
  (tuned-modeline--state-of (and (bound-and-true-p evil-local-mode) t)
                            (or (bound-and-true-p evil-state) 'emacs)
                            (or (bound-and-true-p evil-visual-selection) 'char)
                            (or tuned-modeline-pending-state 'emacs)))

(defun tuned-modeline--number ()
  "The window's `winum' number and a space, or an empty string.
Empty too when there is only one window: there is nothing to tell apart."
  (let ((number (and (bound-and-true-p winum-mode)
                     (not (one-window-p t))
                     (fboundp 'winum-get-number)
                     (winum-get-number))))
    (if (not number)
        ""
      (let ((digit (and (< 0 number (1+ (length tuned-modeline-window-digits)))
                        (aref tuned-modeline-window-digits (1- number)))))
        (format "%s " (if (and digit (char-displayable-p digit))
                          (string digit)
                        number))))))

(defun tuned-modeline--text (string &optional face)
  "STRING with FACE, its `%' kept from being read as a directive."
  (let ((string (string-replace "%" "%%" string)))
    (if face (propertize string 'face face) string)))

(defun tuned-modeline--columns (construct)
  "The columns the string CONSTRUCT takes in the mode line."
  (if (stringp construct)
      (string-width (string-replace "%%" "%" construct))
    0))

(defvar-local tuned-modeline-busy nil
  "Mark of work going on in this buffer, a string, or nil.
Every window that shows the buffer draws it, after the name.")

(defun tuned-modeline--marks ()
  "The busy mark and the note of a narrowed buffer, or an empty string.
The note is not `%n': that measures two columns and draws as seven."
  (concat (and tuned-modeline-busy
               (concat " " (string-replace "%" "%%" tuned-modeline-busy)))
          (and (buffer-narrowed-p) " Narrow")))

(defun tuned-modeline--name (width &optional room)
  "The buffer name, cut to fit a window of WIDTH, and its state marks.
ROOM, the columns this part may take, cuts the name further."
  (let* ((marks (cond (buffer-read-only
                       (if (buffer-file-name) " [RO]" ""))
                      ((and (buffer-file-name) (buffer-modified-p)) " [+]")
                      (t "")))
         (cut (max 12 (/ width 2)))
         (cut (if room
                  (max 0 (min cut (- room 1 (string-width marks))))
                cut))
         (name (if (> cut 0)
                   (truncate-string-to-width (buffer-name) cut nil nil t)
                 "")))
    (concat " " (tuned-modeline--text name) marks)))

(defun tuned-modeline--branch-section (face width)
  "The branch in FACE for a window of WIDTH, or an empty string."
  (if (or (null tuned-modeline--branch) (< width 50))
      ""
    (let ((branch (truncate-string-to-width
                   tuned-modeline--branch (if (< width 100) 16 32) nil nil t)))
      (tuned-modeline--text
       (concat " " (if (tuned-modeline--icons-p) " " "") branch " ")
       face))))

(defun tuned-modeline--lighters ()
  "The lighters of `tuned-modeline-minor-modes' that are on."
  (let (out)
    (dolist (mode tuned-modeline-minor-modes)
      (when (and (boundp mode) (symbol-value mode))
        (when-let* ((entry (assq mode minor-mode-alist)))
          (push (cadr entry) out))))
    (nreverse out)))

(defun tuned-modeline--recording ()
  "The note shown while a keyboard macro is recorded, or an empty string."
  (cond ((not defining-kbd-macro) "")
        ((bound-and-true-p evil-this-macro)
         (propertize (format " REC @%c" evil-this-macro) 'face 'error))
        (t (propertize " REC" 'face 'error))))

(defun tuned-modeline--file-info (width)
  "Encoding, line-end system and file type, for a window of WIDTH."
  (let* ((icons (tuned-modeline--icons-p))
         (type (tuned-modeline--type))
         (icon (and icons (alist-get type tuned-modeline--type-icons
                                     nil nil #'equal))))
    (concat
     (when (and (>= width 80) buffer-file-coding-system)
       (let ((charset (coding-system-get buffer-file-coding-system :mime-charset))
             (eol (coding-system-eol-type buffer-file-coding-system)))
         (concat
          (if (or (null charset) (eq charset 'us-ascii))
              "utf-8"
            (symbol-name charset))
          "  "
          (if icons
              (pcase eol (1 "") (2 "") (_ ""))
            (pcase eol (1 "dos") (2 "mac") (_ "unix")))
          "  ")))
     (when (>= width 60)
       (concat (and icon
                    (concat (propertize (string icon) 'face
                                        (and (eql icon #xe702)
                                             'tuned-modeline-git-icon))
                            " "))
               (tuned-modeline--text type)
               " ")))))

(defun tuned-modeline--align (right)
  "RIGHT, a list of mode line constructs, preceded by a filling space."
  (let ((width (string-width (format-mode-line right))))
    (cons (propertize " " 'display `(space :align-to (- right ,width)))
          right)))

(defun tuned-modeline--render ()
  "The mode line of the window being drawn.
The marks and the loader keep their place in a narrow window: the name is
cut to leave them room, and the branch goes when it no longer fits beside
them."
  (let* ((width (window-total-width))
         (marks (tuned-modeline--marks))
         (kept (+ (tuned-modeline--columns marks)
                  (tuned-modeline--columns tuned-spinner-mode-line))))
    (if (not (mode-line-window-selected-p))
        ;; The name brings its own space: none is left without a number.
        (let ((number (string-trim-right (concat " " (tuned-modeline--number)))))
          (list number
                (tuned-modeline--name
                 width (and (> kept 0)
                            (- width (string-width number) kept)))
                marks
                tuned-spinner-mode-line
                (tuned-modeline--align (list " %l:%C "))))
      (pcase-let* ((`(,kind . ,label) (tuned-modeline--state))
                   (block (intern-soft (format "tuned-modeline-%s" kind)))
                   (section (intern-soft (format "tuned-modeline-%s-section" kind)))
                   (state (propertize
                           (concat " " (tuned-modeline--number) label " ")
                           'face block))
                   (room (and (> kept 0)
                              (- width (string-width state) kept)))
                   (name (tuned-modeline--name width room))
                   (branch (tuned-modeline--branch-section section width)))
        (list
         state
         (if (and room (> (tuned-modeline--columns branch)
                          (- room (tuned-modeline--columns name))))
             ""
           branch)
         name
         marks
         ;; The loader goes early, where a narrow window keeps it.
         tuned-spinner-mode-line
         (tuned-modeline--lighters)
         'mode-line-process
         (tuned-modeline--recording)
         (and current-input-method-title
              (tuned-modeline--text (concat " " current-input-method-title)))
         (tuned-modeline--align
          ;; The list starts with a string: a mode line list whose car is
          ;; nil or a symbol is read as a conditional.
          (list ""
                (and (>= width 100) 'mode-line-misc-info)
                (tuned-modeline--file-info width)
                (propertize " %3p " 'face section)
                ;; No width on %C: the spaces that pad a construct have no
                ;; face, and would split the block.
                (propertize " %l:%C " 'face block))))))))

;; ============================================================
;; The mode
;; ============================================================

(defconst tuned-modeline-format '("%e" (:eval (tuned-modeline--render)))
  "The `mode-line-format' of `tuned-modeline-mode'.")

(defvar tuned-modeline--saved-format nil
  "The `mode-line-format' that was the default before the mode was turned on.")

(defun tuned-modeline--adopt (old new)
  "Let buffers whose own mode line is only OLD use the default, NEW.
Evil and the loader of `tuned-spinner' give a buffer a local copy of the
default; such a copy would keep the old mode line.  A buffer whose loader
is running still has it afterwards."
  (dolist (buffer (buffer-list))
    (with-current-buffer buffer
      (when (local-variable-p 'mode-line-format)
        (cond
         ((equal mode-line-format old)
          (kill-local-variable 'mode-line-format))
         ((and (consp mode-line-format)
               (equal (car mode-line-format) tuned-spinner--mode-line-construct)
               (equal (cadr mode-line-format) old))
          (kill-local-variable 'mode-line-format)
          (unless (eq new tuned-modeline-format)
            (tuned-spinner-mode-line-install)))))
      ;; The new default may draw no slot: a running loader needs one.
      (when (or tuned-spinner--slot tuned-spinner-mode-line)
        (tuned-spinner-mode-line-install)))))

(defconst tuned-modeline--hooks
  '((find-file-hook . tuned-modeline-refresh-branch)
    (after-save-hook . tuned-modeline-refresh-branch)
    (after-change-major-mode-hook . tuned-modeline-refresh-branch)
    (eshell-directory-change-hook . tuned-modeline-refresh-branch)
    (magit-post-refresh-hook . tuned-modeline--refresh-shown)
    (window-buffer-change-functions . tuned-modeline--refresh-shown)
    (enable-theme-functions . tuned-modeline--set-faces)
    (server-after-make-frame-hook . tuned-modeline--set-faces))
  "Hooks of `tuned-modeline-mode', and what it puts on them.")

;;;###autoload
(define-minor-mode tuned-modeline-mode
  "A light mode line in the lualine style, in every buffer."
  :global t
  (if tuned-modeline-mode
      (unless (eq (default-value 'mode-line-format) tuned-modeline-format)
        (setq tuned-modeline--saved-format (default-value 'mode-line-format))
        (setq-default mode-line-format tuned-modeline-format)
        (setq tuned-spinner-mode-line-native tuned-modeline-format)
        (tuned-modeline--adopt tuned-modeline--saved-format tuned-modeline-format)
        (pcase-dolist (`(,hook . ,function) tuned-modeline--hooks)
          (add-hook hook function))
        (add-function :after after-focus-change-function
                      #'tuned-modeline--after-focus)
        (tuned-modeline--set-faces)
        (dolist (buffer (buffer-list))
          (with-current-buffer buffer (tuned-modeline-refresh-branch))))
    (when (eq (default-value 'mode-line-format) tuned-modeline-format)
      (setq-default mode-line-format tuned-modeline--saved-format)
      (setq tuned-spinner-mode-line-native nil)
      (tuned-modeline--adopt tuned-modeline-format tuned-modeline--saved-format)
      (pcase-dolist (`(,hook . ,function) tuned-modeline--hooks)
        (remove-hook hook function))
      (remove-function after-focus-change-function
                       #'tuned-modeline--after-focus)
      (dolist (face '(mode-line mode-line-inactive))
        (face-spec-recalc face (selected-frame)))))
  (force-mode-line-update t))

(provide 'tuned-modeline)
;;; tuned-modeline.el ends here
