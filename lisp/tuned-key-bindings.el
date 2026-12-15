;;; tuned-key-bindings.el --- Spacemacs key habits on top of Crafted  -*- lexical-binding: t; byte-compile-warnings: (not unresolved); -*-

;; Author: Xueliang Zhong
;; Version: 0.1.0
;; Package-Requires: ((emacs "30.1"))
;; Keywords: convenience

;;; Commentary:
;; Crafted has no leader-key system; this file recreates the Spacemacs
;; defaults my fingers use: the SPC tree, `M-m' in insert/emacs state, the
;; `,' / `SPC m' major-mode leader, `fd' escape, surround and window numbers.
;; Loaded by tuned-emacs/init.el before the user's config, so its bindings win
;; on conflicts (e.g. SPC SPC, SPC x, SPC g f).
;;
;; This is an adapter rather than a standalone package: it reads the user
;; folder and names commands of the packages the profile installs.

;;; Code:

(require 'evil nil t) ; evil-define-key below is a macro: loaded now, or it is compiled as a call
(require 'seq)
;; tuned-root and tuned-user-file, for SPC f e d.
(require 'tuned-core)
;; Theme switching replaces the theme, and themes load whole on Emacs 31.
(require 'tuned-themes)
;; The binding tables name commands from packages that load later (Org,
;; winner, evil-nerd-commenter), so the header turns off
;; the byte compiler's "not known to be defined" warnings for this file.  The
;; smoke test `tuned-leader-commands-exist' checks every bound command exists
;; in a fully loaded profile instead.
(defvar evil-escape-key-sequence)
(defvar evil-escape-delay)
(defvar winum-auto-setup-mode-line)
(autoload 'flymake-show-buffer-diagnostics "flymake" nil t) ; SPC e l before flymake loads

(defun tuned-sk-bind (map &rest specs)
  "In MAP bind KEY LABEL DEF triples; a nil DEF only names a prefix."
  (while specs
    (let ((key (pop specs)) (label (pop specs)) (def (pop specs)))
      (if def
          (keymap-set map key (cons label def))
        (with-eval-after-load 'which-key
          (which-key-add-keymap-based-replacements map key label))))))

;;; Small commands Spacemacs provides and Emacs lacks
(defun tuned-sk-copy-file-path () "Copy this buffer's file path." (interactive)
  (let ((path (or buffer-file-name default-directory)))
    (kill-new path) (message "Copied %s" path)))
(defun tuned-sk-delete-this-file () "Delete this buffer's file and kill the buffer." (interactive)
  (when (and buffer-file-name (yes-or-no-p (format "Delete %s? " buffer-file-name)))
    (delete-file buffer-file-name t) (kill-buffer)))
(defun tuned-sk-copy-whole-buffer () "Copy the whole buffer." (interactive)
  (kill-new (buffer-string)) (message "Buffer copied"))
(defun tuned-sk-open-dotfile ()
  "Open the user's config, or the template when there is no user folder."
  (interactive)
  (find-file (or (tuned-user-file "config.el")
                 (expand-file-name "configs/config.el" tuned-root))))
(defun tuned-sk-relative-line-numbers () "Toggle relative line numbers." (interactive)
  (setq-local display-line-numbers
              (if (eq display-line-numbers 'relative) nil 'relative)))
(defvar tuned-sk-themes '(spacemacs-dark doom-tokyo-night doom-spacegrey)
  "Themes cycled by SPC T n, like `dotspacemacs-themes'.")
(defun tuned-sk-warm-themes ()
  "Load the themes of `tuned-sk-themes' without enabling them, when idle.
A theme loaded this way is known to the session, so cycling to it is quick.
A theme whose package is missing is skipped."
  (dolist (theme tuned-sk-themes)
    (unless (memq theme custom-known-themes)
      (condition-case nil
          (load-theme theme t t)
        (error nil)))))

(defun tuned-sk-cycle-theme ()
  "Switch to the next theme in `tuned-sk-themes'.
A theme already loaded in this session is enabled again, which takes about
1 ms; `load-theme' takes about 15 ms, because it reads the theme file again.
So a theme edited during the session is not reread here: use `load-theme'
for that."
  (interactive)
  (let* ((now (car custom-enabled-themes))
         (next (or (cadr (memq now tuned-sk-themes)) (car tuned-sk-themes))))
    (if (memq next custom-known-themes)
        (progn
          (mapc #'disable-theme custom-enabled-themes)
          (enable-theme next))
      (load-theme next t))
    (message "Theme: %s" next)))

(defun tuned-sk-split-right () "Split to the right and go there, like Vim's :vs."
  (interactive) (select-window (split-window-right)))
(defun tuned-sk-split-below () "Split below and go there, like Vim's :sp."
  (interactive) (select-window (split-window-below)))
(defun tuned-sk-search-project (&optional initial)
  "Search the project with ripgrep, or with git grep where it is not installed.
INITIAL is the text the search starts with."
  (interactive)
  (if (executable-find "rg")
      (counsel-rg initial)
    (counsel-git-grep initial)))
(defun tuned-sk-search-project-at-point () "Search the project for the symbol at point."
  (interactive) (tuned-sk-search-project (thing-at-point 'symbol t)))
(defun tuned-sk-insert-snippet () "Insert a yasnippet for the current mode."
  (interactive) (require 'yasnippet) (yas-minor-mode 1) (yas-insert-snippet))
(defun tuned-sk-new-snippet () "Create a new yasnippet for the current mode."
  (interactive) (require 'yasnippet) (yas-new-snippet))

;;; SPC tree
(defvar-keymap tuned-leader-map :doc "Keys under SPC (and M-m outside normal state).")
(evil-define-key '(normal visual motion) 'global (kbd "SPC") tuned-leader-map)
(evil-define-key '(insert emacs) 'global (kbd "M-m") tuned-leader-map)

(tuned-sk-bind tuned-leader-map
  "SPC" "switch buffer"  #'ivy-switch-buffer ; Spacemacs default is M-x
  "TAB" "last buffer"    #'mode-line-other-buffer
  "!"   "shell command"  #'shell-command
  "'"   "eshell"         #'eshell
  ";"   "comment"        #'evilnc-comment-operator
  "u"   "universal arg"  #'universal-argument
  "1" "window 1" #'winum-select-window-1   "2" "window 2" #'winum-select-window-2
  "3" "window 3" #'winum-select-window-3   "4" "window 4" #'winum-select-window-4
  "5" "window 5" #'winum-select-window-5   "6" "window 6" #'winum-select-window-6
  "7" "window 7" #'winum-select-window-7   "8" "window 8" #'winum-select-window-8
  "9" "window 9" #'winum-select-window-9

  "a" "apps" nil
  "a c" "calc" #'calc  "a d" "dired" #'tuned-dired  "a s e" "eshell" #'eshell
  "a j" "jobs" #'tuned-jobs
  "a o a" "org agenda" #'org-agenda  "a o c" "org capture" #'org-capture

  "b" "buffers" nil
  "b b" "switch buffer" #'ivy-switch-buffer
  "b h" "home"          #'tuned-home
  "b d" "kill buffer"   #'kill-current-buffer
  "b x" "kill buffer & window" #'kill-buffer-and-window
  "b n" "next buffer"   #'next-buffer
  "b p" "previous buffer" #'previous-buffer
  "b R" "revert"        #'revert-buffer-quick
  "b m" "messages"      #'view-echo-area-messages
  "b I" "ibuffer"       #'ibuffer
  "b Y" "copy buffer"   #'tuned-sk-copy-whole-buffer

  "c" "comments/compile" nil
  "c l" "comment lines"     #'evilnc-comment-or-uncomment-lines
  "c p" "comment paragraph" #'evilnc-comment-or-uncomment-paragraphs
  "c y" "copy & comment"    #'evilnc-copy-and-comment-lines
  "c C" "compile"           #'compile

  "e" "errors" nil
  "e n" "next error" #'next-error  "e p" "previous error" #'previous-error
  "e l" "list errors" #'flymake-show-buffer-diagnostics
  "e t" "spell: buffer" #'tuned-spell
  "e r" "spell: region" #'tuned-spell-region

  "f" "files" nil
  "f f" "find file"     #'find-file
  "f r" "recent files"  #'counsel-recentf
  "f s" "save"          #'save-buffer
  "f S" "save all"      #'save-some-buffers
  "f R" "rename file"   #'rename-visited-file
  "f D" "delete file"   #'tuned-sk-delete-this-file
  "f c" "copy file"     #'copy-file
  "f j" "dired jump"    #'tuned-dired-jump
  "f y" "yank" nil
  "f y y" "copy path"   #'tuned-sk-copy-file-path
  "f e" "emacs config" nil
  "f e d" "open config" #'tuned-sk-open-dotfile

  "g" "git" nil
  "g s" "status" #'magit-status  "g b" "blame" #'magit-blame
  "g l" "file log" #'magit-log-buffer-file  "g d" "file diff" #'tuned-git-status-file-diff
  "g m" "dispatch" #'magit-dispatch  "g h" "next hunk" #'tuned-git-gutter-next-hunk

  "h" "help" nil
  "h i" "info" #'info  "h m" "man" #'man
  "h d" "describe" nil
  "h d f" "function" #'describe-function  "h d v" "variable" #'describe-variable
  "h d k" "key" #'describe-key  "h d m" "mode" #'describe-mode
  "h d b" "bindings" #'describe-bindings  "h d p" "package" #'describe-package
  "h d a" "symbol" #'describe-symbol

  "i" "insert" nil
  "i s" "snippet" #'tuned-sk-insert-snippet
  "i S" "new snippet" #'tuned-sk-new-snippet

  "j" "jump" nil
  "j j" "to chars" #'avy-goto-char-timer  "j l" "to line" #'avy-goto-line
  "j w" "to word" #'avy-goto-word-1  "j i" "imenu" #'imenu
  "j d" "dired jump" #'tuned-dired-jump  "j D" "dired jump other" #'dired-jump-other-window

  "n" "narrow" nil
  "n r" "region" #'narrow-to-region  "n f" "defun" #'narrow-to-defun
  "n s" "org subtree" #'org-narrow-to-subtree  "n w" "widen" #'widen

  "p" "project" nil
  "p f" "find file" #'project-find-file  "p p" "switch project" #'project-switch-project
  "p b" "project buffer" #'project-switch-to-buffer  "p d" "project dired" #'project-dired
  "p k" "kill buffers" #'project-kill-buffers  "p c" "compile" #'project-compile
  "p '" "eshell" #'project-eshell
  "p s" "search" #'tuned-sk-search-project

  "q" "quit" nil
  "q q" "quit" #'save-buffers-kill-terminal  "q Q" "kill emacs" #'kill-emacs
  "q r" "restart" #'tuned-sk-restart-emacs  "q z" "close frame" #'delete-frame

  "r" "resume/registers" nil
  "r l" "resume list" #'ivy-resume
  "r y" "kill ring" #'counsel-yank-pop

  "s" "search" nil
  "s s" "this buffer" #'swiper
  "s p" "project" #'tuned-sk-search-project
  "s j" "imenu" #'imenu
  "s c" "clear highlight" #'evil-ex-nohighlight

  "t" "toggles" nil
  "t n" "line numbers" #'display-line-numbers-mode
  "t r" "relative numbers" #'tuned-sk-relative-line-numbers
  "t l" "truncate lines" #'toggle-truncate-lines
  "t w" "whitespace" #'whitespace-mode
  "t f" "fill column" #'display-fill-column-indicator-mode
  "t s" "syntax check" #'flymake-mode
  "t S" "spelling" #'flyspell-mode
  "t h" "highlight" nil
  "t h h" "current line" #'hl-line-mode

  "T" "UI" nil
  "T n" "next theme" #'tuned-sk-cycle-theme  "T s" "choose theme" #'load-theme
  "T F" "fullscreen" #'toggle-frame-fullscreen  "T M" "maximize" #'toggle-frame-maximized

  "w" "windows" nil
  "w h" "left" #'evil-window-left  "w j" "down" #'evil-window-down
  "w k" "up" #'evil-window-up  "w l" "right" #'evil-window-right
  "w H" "move far left" #'evil-window-move-far-left  "w J" "move to bottom" #'evil-window-move-very-bottom
  "w K" "move to top" #'evil-window-move-very-top  "w L" "move far right" #'evil-window-move-far-right
  "w /" "split right" #'tuned-sk-split-right  "w -" "split below" #'tuned-sk-split-below
  "w v" "split right" #'tuned-sk-split-right  "w s" "split below" #'tuned-sk-split-below
  "w d" "close" #'delete-window  "w m" "maximize" #'delete-other-windows
  "w =" "balance" #'balance-windows  "w w" "other window" #'other-window
  "w u" "undo layout" #'winner-undo  "w U" "redo layout" #'winner-redo)

;;; Major-mode leader: `,' in normal state and `SPC m' resolve per mode.
;;  A mode without a map keeps evil's `,' (repeat f/t backwards).
(defvar tuned-major-leader-maps nil "Alist of (MODE . KEYMAP) for `,' and SPC m.")
(defun tuned-sk--major-map (&rest _)
  (cdr (seq-find (lambda (entry) (derived-mode-p (car entry))) tuned-major-leader-maps)))
(defun tuned-sk--comma (&rest _)
  (or (tuned-sk--major-map) #'evil-repeat-find-char-reverse))
(evil-define-key '(normal visual motion) 'global (kbd ",")
  '(menu-item "major mode" nil :filter tuned-sk--comma))
(keymap-set tuned-leader-map "m" '(menu-item "major mode" nil :filter tuned-sk--major-map))

(defvar-keymap tuned-org-leader-map :doc "Spacemacs org layer keys.")
(tuned-sk-bind tuned-org-leader-map
  "," "C-c C-c" #'org-ctrl-c-ctrl-c  "'" "edit block" #'org-edit-special
  "*" "toggle heading" #'org-ctrl-c-star  "-" "toggle item" #'org-ctrl-c-minus
  "RET" "C-c RET" #'org-ctrl-c-ret  "a" "agenda" #'org-agenda  "c" "capture" #'org-capture
  "l" "open link" #'org-open-at-point  "p" "priority" #'org-priority
  "A" "archive subtree" #'org-archive-subtree
  "b" "babel" nil
  "b b" "execute buffer" #'org-babel-execute-buffer  "b e" "execute block" #'org-babel-execute-src-block
  "C" "clock" nil
  "C i" "clock in" #'org-clock-in  "C o" "clock out" #'org-clock-out
  "C g" "goto clock" #'org-clock-goto
  "d" "dates" nil
  "d d" "deadline" #'org-deadline  "d s" "schedule" #'org-schedule
  "d t" "timestamp" #'org-time-stamp  "d T" "inactive timestamp" #'org-time-stamp-inactive
  "e" "export" nil
  "e e" "export" #'org-export-dispatch
  "i" "insert" nil
  "i l" "link" #'org-insert-link  "i h" "heading" #'org-insert-heading
  "i s" "subheading" #'org-insert-subheading  "i t" "tags" #'org-set-tags-command
  "i p" "property" #'org-set-property
  "s" "subtrees" nil
  "s r" "refile" #'org-refile  "s n" "narrow" #'org-narrow-to-subtree  "s N" "widen" #'widen
  "s s" "sparse tree" #'org-sparse-tree  "s h" "promote" #'org-promote-subtree
  "s l" "demote" #'org-demote-subtree  "s j" "move down" #'org-move-subtree-down
  "s k" "move up" #'org-move-subtree-up  "s S" "sort" #'org-sort
  "t" "tables" nil
  "t a" "align" #'org-table-align  "t c" "convert region" #'org-table-convert-region
  "t r" "recalculate" #'org-table-recalculate  "t s" "sort" #'org-table-sort-lines
  "T" "toggles" nil
  "T c" "checkbox" #'org-toggle-checkbox  "T i" "inline images" #'org-toggle-inline-images
  "T l" "link display" #'org-toggle-link-display  "T t" "todo" #'org-todo)
(push (cons 'org-mode tuned-org-leader-map) tuned-major-leader-maps)

(defvar-keymap tuned-elisp-leader-map :doc "Spacemacs emacs-lisp layer keys.")
(tuned-sk-bind tuned-elisp-leader-map
  "e" "eval" nil
  "e e" "last sexp" #'eval-last-sexp  "e f" "defun" #'eval-defun
  "e b" "buffer" #'eval-buffer  "e r" "region" #'eval-region
  "g" "goto" nil
  "g g" "definition" #'xref-find-definitions  "g G" "references" #'xref-find-references
  "h" "help" nil
  "h h" "describe symbol" #'describe-symbol)
(push (cons 'emacs-lisp-mode tuned-elisp-leader-map) tuned-major-leader-maps)

;;; Home screen: SPC b h; drawn by tuned-home.el
(autoload 'tuned-home "tuned-home" nil t)

;;; Restart: come back to the same file and place, or to the home buffer
(defvar tuned-sk-restart-file (expand-file-name "tuned-restart-place.eld"
                                             user-emacs-directory)
  "File that remembers the place to restore after `tuned-sk-restart-emacs'.")

(defvar tuned-sk-restart--pending nil
  "Saved place waiting to be restored after startup, if any.")

(defvar tuned-sk-restart--buffer nil
  "Buffer that `tuned-sk-restart--pending' belongs to, if any.")

(defun tuned-sk--current-place ()
  "Return a plist describing this buffer's file or dired place, or nil.
A buffer without a file, such as *scratch* or *Messages*, counts as
temporary: a restart from it goes to the home buffer."
  (let ((start (and (eq (window-buffer) (current-buffer)) (window-start))))
    (cond
     ((and buffer-file-name (file-exists-p buffer-file-name))
      (list :file (expand-file-name buffer-file-name)
            :point (point)
            :window-start start))
     ((derived-mode-p 'dired-mode)
      (list :dired dired-directory
            :point (point)
            :window-start start)))))

(defun tuned-sk--take-restart-place ()
  "Return the place saved by `tuned-sk-restart-emacs', then forget it."
  (when (file-exists-p tuned-sk-restart-file)
    (prog1 (with-temp-buffer
             (insert-file-contents tuned-sk-restart-file)
             (goto-char (point-min))
             (condition-case nil (read (current-buffer)) (error nil)))
      (ignore-errors (delete-file tuned-sk-restart-file)))))

(defun tuned-sk--restart-buffer (place)
  "Return the buffer PLACE describes, or nil when its file is gone."
  (condition-case nil
      (let ((file (plist-get place :file))
            (dir (plist-get place :dired)))
        (cond
         ((and file (file-exists-p file))
          (find-file-noselect file))
         ((and dir (file-directory-p (if (consp dir) (car dir) dir)))
          (dired-noselect dir))))
    (error nil)))

(defun tuned-sk-initial-buffer-choice ()
  "Show the place from before a restart, or the home screen."
  (let* ((place (tuned-sk--take-restart-place))
         (buffer (and (consp place) (tuned-sk--restart-buffer place))))
    (if buffer
        (progn
          (setq tuned-sk-restart--pending place
                tuned-sk-restart--buffer buffer)
          buffer)
      (tuned-home))))

(defun tuned-sk--restore-restart-place ()
  "Put point and the window start back after a restart."
  (when (and tuned-sk-restart--pending
             (buffer-live-p tuned-sk-restart--buffer))
    (let* ((place tuned-sk-restart--pending)
           (buffer tuned-sk-restart--buffer)
           (window (or (get-buffer-window buffer t) (selected-window))))
      (setq tuned-sk-restart--pending nil
            tuned-sk-restart--buffer nil)
      (with-current-buffer buffer
        (let ((point (plist-get place :point))
              (start (plist-get place :window-start)))
          (when point
            (goto-char (max (point-min) (min (point-max) point))))
          (when (and point (eq (window-buffer window) buffer))
            (set-window-point window (point))
            (when start
              (set-window-start window
                                (max (point-min)
                                     (min (point-max) start))))))))))

(defun tuned-sk-restore-restart ()
  "Show the place saved by `tuned-sk-restart-emacs', if there is one.
For a session that loads these keys after it has started, when
`initial-buffer-choice' and `emacs-startup-hook' are past.  Return the
buffer shown, or nil."
  (when-let* ((place (tuned-sk--take-restart-place))
              (buffer (and (consp place) (tuned-sk--restart-buffer place))))
    (switch-to-buffer buffer)
    (setq tuned-sk-restart--pending place
          tuned-sk-restart--buffer buffer)
    (tuned-sk--restore-restart-place)
    buffer))

(defun tuned-sk--save-restart-place ()
  "Write this buffer's place for the next start, or drop a stale one.
Return the place that was saved, or nil for a temporary buffer."
  (let ((place (tuned-sk--current-place)))
    (if place
        (with-temp-file tuned-sk-restart-file
          (prin1 place (current-buffer)))
      (ignore-errors (delete-file tuned-sk-restart-file)))
    place))

(defun tuned-sk-restart-emacs ()
  "Restart Emacs and come back to this file and place.
A temporary buffer, one without a file or a dired directory,
restarts into the home buffer instead.  A cancelled restart
forgets the saved place."
  (interactive)
  (tuned-sk--save-restart-place)
  (unwind-protect
      (restart-emacs)
    ;; Only reached when the restart did not happen.
    (ignore-errors (delete-file tuned-sk-restart-file))))

(add-hook 'emacs-startup-hook #'tuned-sk--restore-restart-place)
(setq initial-buffer-choice #'tuned-sk-initial-buffer-choice)

;;; Every leader key with its label, command and what the command does (M-x)
(defun tuned-leader--normalize (binding)
  "Return (LABEL . DEF) for BINDING from a keymap, LABEL nil when it has none."
  (cond
   ((and (consp binding) (stringp (car binding)))
    (cons (car binding) (cdr binding)))
   ((eq (car-safe binding) 'menu-item)
    (and (nth 2 binding) (cons (nth 1 binding) (nth 2 binding))))
   (t (cons nil binding))))

(defun tuned-leader--collect (map prefix)
  "The (KEY LABEL COMMAND) entries under MAP, with KEY spelled after PREFIX.
Prefix keys are not listed themselves; their entries are."
  (let (entries)
    (map-keymap
     (lambda (event binding)
       (let* ((key (string-trim-left
                    (concat prefix " " (key-description (vector event)))))
              (normal (tuned-leader--normalize binding)))
         (when normal
           (let ((label (car normal)) (def (cdr normal)))
             (cond
              ((keymapp def)
               (setq entries (append entries (tuned-leader--collect def key))))
              ((symbolp def)
               (push (list key (or label "") def) entries))
              (t (push (list key (or label "") "(a lambda)") entries)))))))
     map)
    entries))

(defvar tuned-leader--doc-cache (make-hash-table :test 'eq)
  "The first documentation line of each command, as (FUNCTION . LINE).
`documentation' is slow, and every listing asks for every command, so each
answer is kept while the command's function is still the same object.  A
command that is redefined gets a new function, and its line is read again.")

(defun tuned-leader--doc-line (command)
  "The first line of COMMAND's documentation, or an empty string."
  (let ((function (and (symbolp command) (fboundp command)
                       (symbol-function command))))
    (if (null function)
        ""
      (let ((cached (gethash command tuned-leader--doc-cache)))
        (if (and cached (eq (car cached) function))
            (cdr cached)
          (let* ((doc (ignore-errors (documentation command t)))
                 (line (if doc (car (split-string doc "\n")) "")))
            (puthash command (cons function line) tuned-leader--doc-cache)
            line))))))

(defun tuned-leader-describe-bindings ()
  "Find a key under SPC by typing part of its key, label, command or what it does.
The candidates are listed in the minibuffer, and words match in any order.
Choosing one runs its command."
  (interactive)
  (let* ((rows (sort (tuned-leader--collect tuned-leader-map "SPC")
                     (lambda (a b) (string< (car a) (car b)))))
         (alist
          (mapcar (lambda (row)
                    (let* ((command (nth 2 row))
                           (name (if (symbolp command) (symbol-name command) command))
                           (doc (if (symbolp command) (tuned-leader--doc-line command) "")))
                      (cons (format "%-12s %-24s %-36s %s"
                                    (nth 0 row) (nth 1 row) name doc)
                            command)))
                  rows))
         (choice (completing-read
                  "SPC key: "
                  (lambda (string predicate action)
                    (if (eq action 'metadata)
                        '(metadata (category . tuned-leader-binding)
                                   ;; Keep the keys in order, not Vertico's history order.
                                   (display-sort-function . identity)
                                   (cycle-sort-function . identity))
                      (complete-with-action action (mapcar #'car alist)
                                            string predicate)))
                  nil t)))
    (let ((command (cdr (assoc choice alist))))
      (when (symbolp command)
        (call-interactively command)))))

;;; Every key bound now, not only the SPC tree (the home screen's [?] link)
(defconst tuned-key-bindings--hidden-keys
  "\\(mouse\\|menu-bar\\|tool-bar\\|tab-bar\\|wheel\\|drag\\|down-\\|up-\\|double-\\|triple-\\)"
  "Keys whose description matches this are pointer and menu events: not listed.")

(defconst tuned-key-bindings--named-keys
  "\\`<\\(f[0-9]+\\|return\\|backspace\\|tab\\|escape\\|delete\\|home\\|end\\|prior\\|next\\|left\\|right\\|up\\|down\\)>\\'"
  "The named keys worth listing: function keys and the editing keys.
Other keys in angle brackets, such as <Scroll_Lock> or <XF86Back>, are left out.")

(defun tuned-key-bindings--shown-p (key command)
  "Non-nil when KEY bound to COMMAND belongs in the all-keys list."
  (and (symbolp command)
       (not (eq command 'self-insert-command))
       (not (string-match-p tuned-key-bindings--hidden-keys key))
       (or (not (string-prefix-p "<" key))
           (string-match-p tuned-key-bindings--named-keys key))))

(defun tuned-key-bindings--entries (sources)
  "The (KEY LABEL COMMAND) entries of SOURCES, each a (MAP . PREFIX) pair.
The first source that binds a key wins, so a state's own key beats the global
one.  Entries are sorted by key."
  (let ((seen (make-hash-table :test #'equal))
        entries)
    (dolist (source sources)
      (dolist (entry (tuned-leader--collect (car source) (cdr source)))
        (let ((key (car entry)) (command (nth 2 entry)))
          (when (and (tuned-key-bindings--shown-p key command)
                     (not (gethash key seen)))
            (puthash key t seen)
            (push entry entries)))))
    (sort entries (lambda (a b) (string< (car a) (car b))))))

(defun tuned-key-bindings--command-list ()
  "Every command bound now that is defined, once each, sorted by name."
  (sort (seq-uniq
         (seq-filter (lambda (command) (and (symbolp command) (fboundp command)))
                     (mapcar (lambda (row) (nth 2 row))
                             (tuned-key-bindings--entries
                              (tuned-key-bindings--all-sources)))))
        (lambda (a b) (string< (symbol-name a) (symbol-name b)))))

(defun tuned-key-bindings--all-sources ()
  "The keymaps that make up the keys available now, most specific first."
  (delq nil
        (list (cons tuned-leader-map "SPC")
              (and (boundp 'evil-normal-state-map)
                   (cons evil-normal-state-map ""))
              (and (boundp 'evil-motion-state-map)
                   (cons evil-motion-state-map ""))
              (cons global-map ""))))

(defvar tuned-key-bindings--candidates nil
  "The candidates of every key bound now, as (LABEL . COMMAND), or nil.
Built on first use.  A file load is how keys are added, so a load clears
this, and the next use, or an idle moment, builds it again.")

(defvar tuned-key-bindings--candidates-timer nil
  "The idle timer that rebuilds `tuned-key-bindings--candidates', if pending.")

(defun tuned-key-bindings--candidate-alist ()
  "Return the candidates of every key bound now, building them if needed."
  (or tuned-key-bindings--candidates
      (setq tuned-key-bindings--candidates
            (mapcar (lambda (row)
                      (let* ((command (nth 2 row))
                             (name (symbol-name command)))
                        (cons (format "%-18s %-40s %s"
                                      (nth 0 row) name
                                      (tuned-leader--doc-line command))
                              command)))
                    (tuned-key-bindings--entries
                     (tuned-key-bindings--all-sources))))))

(defvar tuned-key-bindings-slice-seconds 0.008
  "Most seconds one idle slice of `tuned-key-bindings--prebuild' takes.")

(defvar tuned-key-bindings--unread nil
  "Commands whose documentation the pending rebuild has not read yet.")

(defun tuned-key-bindings--warm-docs (commands)
  "Read the documentation lines of the first of COMMANDS; return the rest.
One is always read.  More follow until a key is waiting or
`tuned-key-bindings-slice-seconds' is up."
  (let ((deadline (time-add nil tuned-key-bindings-slice-seconds)))
    (while (progn (when commands
                    (tuned-leader--doc-line (pop commands)))
                  (and commands
                       (not (input-pending-p))
                       (time-less-p nil deadline))))
    commands))

(defun tuned-key-bindings--prebuild ()
  "Build the candidates in idle moments, so the next use is at once.
Reading every command's documentation in one go held Emacs for over 50 ms
the first time, so it is read a slice per idle tick; the list is made once
all of it is read."
  (setq tuned-key-bindings--candidates-timer nil)
  (unless tuned-key-bindings--candidates
    (setq tuned-key-bindings--unread
          (tuned-key-bindings--warm-docs
           (or tuned-key-bindings--unread
               (mapcar (lambda (row) (nth 2 row))
                       (tuned-key-bindings--entries
                        (tuned-key-bindings--all-sources))))))
    (if tuned-key-bindings--unread
        (setq tuned-key-bindings--candidates-timer
              (run-with-idle-timer
               (time-add (or (current-idle-time) 0) 0.02)
               nil #'tuned-key-bindings--prebuild))
      (tuned-key-bindings--candidate-alist))))

(defun tuned-key-bindings--after-load (&rest _)
  "Forget the candidates after a file loads, and rebuild them when idle."
  (setq tuned-key-bindings--candidates nil
        tuned-key-bindings--unread nil)
  (when (and (not tuned-key-bindings--candidates-timer)
             (not noninteractive))
    (setq tuned-key-bindings--candidates-timer
          (run-with-idle-timer 1 nil #'tuned-key-bindings--prebuild))))

(add-hook 'after-load-functions #'tuned-key-bindings--after-load)

(defun tuned-describe-all-key-bindings ()
  "Find any key bound now: the SPC tree, Evil's states and the global keys.
Type part of a key, a command name or what it does; the candidates are
listed in the minibuffer.  Choosing one runs its command.  SPC ? opens it
outside tuned-emacs buffers, and so does ? on the Home screen."
  (interactive)
  (let* ((alist (tuned-key-bindings--candidate-alist))
         (choice (completing-read
                  "Key: "
                  (lambda (string predicate action)
                    (if (eq action 'metadata)
                        '(metadata (category . tuned-leader-binding)
                                   (display-sort-function . identity)
                                   (cycle-sort-function . identity))
                      (complete-with-action action (mapcar #'car alist)
                                            string predicate)))
                  nil t)))
    (let ((command (cdr (assoc choice alist))))
      (when command
        (call-interactively command)))))

(declare-function tuned-help "tuned-help" ())

(defun tuned-universal-help ()
  "Show the help for this buffer.  This is SPC ?, in every buffer.
In a tuned-emacs buffer, whose own map binds ? to `tuned-help', it lists
that buffer's keys, as ? does.  Anywhere else it lists every key bound now,
with `tuned-describe-all-key-bindings'.  No Vim key is taken: ? stays Vim's
backward search in ordinary buffers."
  (interactive)
  (if (and (current-local-map)
           (eq (keymap-lookup (current-local-map) "?") 'tuned-help))
      (call-interactively #'tuned-help)
    (call-interactively #'tuned-describe-all-key-bindings)))

;;; Leader keys that sit on Spacemacs' own positions, with the commands I use
(tuned-sk-bind tuned-leader-map
  "RET" "switch buffer"  #'ivy-switch-buffer
  "?"   "help"           #'tuned-universal-help
  "*"   "project symbol" #'tuned-sk-search-project-at-point
  "/"   "search buffer"  #'swiper
  "x"   "M-x"            #'execute-extended-command
  "b w" "read-only"      #'read-only-mode
  "f T" "imenu"          #'imenu
  "g f" "git files"      #'project-find-file
  "s i" "imenu"          #'imenu
  "w c" "close window"   #'delete-window
  "w g" "golden ratio"   #'golden-ratio)

;;; Vim extras that ship with Spacemacs
(setq evil-escape-key-sequence "fd" evil-escape-delay 0.1)
;; Not in the minibuffer: after every `f' evil-escape waits up to the delay for
;; a `d', and the ivy list waits with it (100 ms per `f', seen in traces).
;; C-g and ESC leave the minibuffer.
(defvar evil-escape-inhibit-functions)
(with-eval-after-load 'evil-escape
  (add-hook 'evil-escape-inhibit-functions #'minibufferp))
(when (fboundp 'evil-escape-mode) (evil-escape-mode 1))
(when (fboundp 'global-evil-surround-mode) (global-evil-surround-mode 1))
;; `tuned-modeline' draws the number itself: when it is on already, winum must
;; not put a second one in front.
(setq winum-auto-setup-mode-line (not (bound-and-true-p tuned-modeline-mode)))
(when (fboundp 'winum-mode) (winum-mode 1))

(provide 'tuned-key-bindings)
;;; tuned-key-bindings.el ends here
