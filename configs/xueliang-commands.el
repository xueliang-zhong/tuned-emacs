;;; xueliang-commands.el --- my SPC and function keys, and their commands -*- lexical-binding: t; -*-

;;; Commentary:

;; Loaded by xueliang-config.el and by xueliang-term-config.el, so the two
;; have the same keys.  The Spacemacs-position keys are in
;; lisp/tuned-key-bindings.el, which must be loaded before
;; `xueliang-leader-setup' is called.

;;; Code:

(defvar xueliang-dotfiles-dir "~/workspace/dotfiles/"
  "The author's own dotfiles checkout, where the justfile recipes live.")
(defvar xueliang-personal-el-pattern "~/workspace/life-notes/*.el"
  "Wildcard for my personal Emacs Lisp files, loaded after this file.")

(defvar xueliang-links-file "~/workspace/xzhong-links.txt")

(defvar tuned-leader-map)
(declare-function evil-define-key* "evil-core")
(declare-function dired-up-directory "dired")
(declare-function tuned-dired-find-file-other-window "tuned-dired")
(defvar evil-insert-state-local-map)
(declare-function counsel-imenu "counsel")
(declare-function swiper "swiper")
(declare-function org-link-open-from-string "ol")
(declare-function org-sort-entries "org")
(declare-function outline-up-heading "outline")
(declare-function evil-next-line "evil-commands")
(declare-function evil-insert-state "evil-states")
(declare-function evil-window-delete "evil-commands")
(declare-function eshell-send-input "esh-mode")
(declare-function eshell-bol "esh-mode")
(declare-function tuned-dired "tuned-dired")
(declare-function tuned-dired-noselect "tuned-dired")
(declare-function tuned-tagbar-toggle "tuned-tagbar")
(declare-function tuned-git-status "tuned-git-status")
(defvar tuned-tagbar-side)
(defvar tuned-panel-layout)
(defvar tuned-home-panel-help)
(declare-function tuned-scratch-buffer "tuned-scratch-buffer")
(declare-function tuned-panel--role-side "tuned-panel")
(declare-function tuned-panel--role "tuned-panel")
(declare-function tuned-panel--buffers "tuned-panel")
(declare-function tuned-panel-window "tuned-panel")
(declare-function tuned-panel-show "tuned-panel")
(declare-function tuned-panel-toggle-side "tuned-panel")
(declare-function evil-append-line "evil-commands")
(declare-function tuned-eshell "tuned-eshell")

;; Splits, project search and snippets are tuned-key-bindings' commands, which
;; every user has; these are the names my other code calls them by.
(defalias 'xueliang-split-right #'tuned-sk-split-right)
(defalias 'xueliang-split-below #'tuned-sk-split-below)
(defalias 'xueliang-search-project #'tuned-sk-search-project)
(defalias 'xueliang-search-project-at-point #'tuned-sk-search-project-at-point)
(defalias 'xueliang-insert-snippet #'tuned-sk-insert-snippet)
(defalias 'xueliang-new-snippet #'tuned-sk-new-snippet)

(defun xueliang-complete-line ()
  "Like vim's Blines completion." (interactive)
  (let ((line (xueliang-read-in-order "Complete Line > "
                                      (split-string (buffer-string) "\n" t)
                                      (string-trim-right (or (thing-at-point 'line) "")))))
    (delete-region (line-beginning-position) (line-end-position))
    ;; Drop font-lock's face properties; redisplay adds them back where needed.
    (insert (substring-no-properties line))))

;; Layout stays  | sidebar | code window |  : open the file in the code
;; window, never in Git status, eshell, the tagbar or another special
;; window.  `tuned-dired-find-file-other-window' picks the window, and
;; splits only when there is no editing window to reuse.
(defun xueliang-dired-open ()
  "Open the file at point in a source window, reusing it if there is one."
  (interactive)
  (tuned-dired-find-file-other-window))

(defun xueliang-dired-setup ()
  "Set up built-in Dired, which `emacs DIRECTORY' and project commands open."
  (setq dired-use-ls-dired nil)           ; BSD ls on macOS has no --dired
  (setq-default dired-listing-switches "-alh") ; List file details in human-readable format
  (with-eval-after-load 'dired
    (require 'dired-x)                    ; Enable dired-x for extra features
    ;; h goes up a folder; l and RET open the file in the code window.
    ;; Bound in normal state: evil-collection binds RET there too, and a
    ;; normal-state binding beats one in plain `dired-mode-map'.
    ;; The function, not the `evil-define-key' macro: a compile without Evil
    ;; would turn the macro into a call that fails.
    (evil-define-key* 'normal dired-mode-map
      "h"              #'dired-up-directory
      "l"              #'xueliang-dired-open
      (kbd "RET")      #'xueliang-dired-open
      (kbd "<return>") #'xueliang-dired-open)
    (keymap-set dired-mode-map "TAB" #'dired-display-file)) ; preview, stay in dired
  )

(defun xueliang-cd-current-dir ()
  "cd to directory of current buffer/file." (interactive)
  (when buffer-file-name
    (cd (file-name-directory buffer-file-name))
    (message "pwd: %s" default-directory)))

(defun xueliang-open-scratch-buffer-window ()
  "Show the persistent scratch buffer on the right, or jump to it.
With `tuned-panel-mode' on, `tuned-scratch-buffer' shows its own
*tuned-scratch* as a tab of the side panel instead; *scratch* is unchanged."
  (interactive)
  (if (bound-and-true-p tuned-panel-mode)
      (tuned-scratch-buffer)
    (let ((buffer (get-scratch-buffer-create)))
      (if-let* ((window (get-buffer-window buffer t)))
          (select-window window)
        (xueliang-split-right)
        (switch-to-buffer buffer)))))

(defun xueliang-git-status-window ()
  "Open my Git status, preferring a right split." (interactive)
  (setq-local split-width-threshold 10) ; prefer vsplit
  (xueliang-cd-current-dir)
  (tuned-git-status))

(defun xueliang-git-status--window ()
  "Return the window of this frame that shows a Git status, or nil."
  (seq-find (lambda (window)
              (with-current-buffer (window-buffer window)
                (derived-mode-p 'tuned-git-status-mode)))
            (window-list nil 'nomini)))

(defun xueliang-git-status-toggle ()
  "Open my Git status and select it, or hide it when it is showing.
It opens as `SPC g g' does, but with the cursor in it.  With
`tuned-panel-mode' on, F8 hides the panel that shows a Git status,
whichever panel or source window is selected.  Without the panel, the
status window is quit."
  (interactive)
  (if-let* ((window (xueliang-git-status--window)))
      (if (bound-and-true-p tuned-panel-mode)
          (tuned-panel-toggle-side (tuned-panel--role-side 'git-status))
        (quit-window nil window))
    (xueliang-git-status-window)
    (when-let* ((window (xueliang-git-status--window)))
      (select-window window))))

(defun xueliang-just-make ()
  "Run `just all' in the dotfiles, asynchronously."
  (interactive)
  (xueliang-just-run "all"))

(defun xueliang-just-run (&rest args)
  "Run `just' with ARGS in the dotfiles, asynchronously.
ARGS are the recipe and its arguments.  Output streams into
`*compilation*', so `next-error' jumps to the failing file:line, the
buffer keeps the log, and a failed recipe stays visible instead of
disappearing with the shell command's temporary buffer."
  (let ((default-directory (expand-file-name xueliang-dotfiles-dir)))
    (compile (mapconcat #'identity (cons "just" args) " "))))

(defun xueliang-eshell-open ()
  "Open eshell in the current file's directory, ready to type.
With `tuned-panel-mode' on, eshell is a tab of the side panel.
Otherwise `tuned-windows-mode' splits the window: eshell reuses its own
window when it has one and never replaces Git status, Dired or the tagbar."
  (interactive)
  (xueliang-cd-current-dir)
  (if (bound-and-true-p tuned-panel-mode)
      (tuned-eshell)
    (eshell))
  (evil-append-line 1))

;; One-line commands
(defun xueliang-find-file-in-dotfiles () (interactive)
  (let ((default-directory xueliang-dotfiles-dir)) (call-interactively #'find-file)))

;; Only the commands defined here; Spacemacs-position keys are in
;; tuned-key-bindings.el
(defun xueliang-leader (&rest specs)
  "Bind KEY LABEL COMMAND triples from SPECS under the SPC leader."
  (while specs
    (keymap-set tuned-leader-map (pop specs) (cons (pop specs) (pop specs)))))

;; F6: file tree, in the side panel or as a narrow far-left window
(defconst xueliang-dired-sidebar--parameter 'xueliang-dired-sidebar
  "Window parameter that marks the window F6 opened.")

;; Completion in file order: ivy or any sorter would otherwise re-sort lists
;; such as a links file or the lines of the buffer
(defun xueliang-read-in-order (prompt candidates &optional initial)
  "Pick one of CANDIDATES with PROMPT, keeping their order (the UI may re-sort)."
  (completing-read prompt
                   (lambda (str pred action)
                     (if (eq action 'metadata)
                         '(metadata (display-sort-function . identity)
                                    (cycle-sort-function . identity))
                       (complete-with-action action candidates str pred)))
                   nil nil initial))

(defun xueliang-eshell-quit ()
  "C-d: close this eshell.
In the side panel only its tab closes: the buffer goes and the panel
shows another tab, or closes after its last one.  Elsewhere the eshell
window goes with the buffer, as `kill-buffer-and-window' does."
  (interactive)
  (if (window-parameter nil 'tuned-panel)
      (kill-buffer)
    (kill-buffer-and-window)))

(defun xueliang-eshell-setup ()
  "Insert-state keys for eshell, then start ready to type a command."
  (define-keymap :keymap evil-insert-state-local-map
    ;; RET submits the command. Newer evil-collection binds it to `newline'
    ;; (repl-newline theme), which silently swallows the command.
    "RET"        #'eshell-send-input
    "<return>"   #'eshell-send-input
    "s-<return>" #'eshell-send-input
    ;; Readline-style keys: C-a line start, C-k kill, C-r history, C-d quit
    "C-a"        #'eshell-bol
    "C-k"        #'kill-line
    "C-r"        #'counsel-esh-history
    "TAB"        #'completion-at-point
    "C-d"        #'xueliang-eshell-quit
    "<f1>"       #'evil-force-normal-state) ; F1 acts like ESC, just like tmux
  (evil-insert-state))

(defun xueliang-dired-sidebar--window ()
  "Return the window F6 opened, or nil."
  (seq-find (lambda (window)
              (window-parameter window xueliang-dired-sidebar--parameter))
            (window-list)))

(defun xueliang-dired-sidebar--dired-p (window)
  "Non-nil when WINDOW shows a `tuned-dired' buffer."
  (with-current-buffer (window-buffer window)
    (derived-mode-p 'tuned-dired-mode)))

(defun xueliang-dired-sidebar--width ()
  "Return the sidebar width in columns, a fifth of the frame."
  (max 20 (round (* 0.2 (frame-width)))))

(defun xueliang-dired-panel ()
  "Toggle the panel's Dired, or show the current directory in it.
When Dired's panel is showing Dired, F6 hides that panel, whichever panel
or source window is selected; otherwise it shows the current file's
directory in the panel's Dired tab.  An open Dired tab is reused: it moves
to the directory, so the panel keeps one Dired.  The panel shows the file
names only, as the far-left sidebar did, and the line at point is
highlighted, as it was there."
  (let* ((side (tuned-panel--role-side 'dired))
         (panel (tuned-panel-window side)))
    (if (and panel (xueliang-dired-sidebar--dired-p panel))
        (tuned-panel-toggle-side side)
      (xueliang-cd-current-dir)
      (let ((directory default-directory)
            (dired (seq-find (lambda (buffer)
                               (with-current-buffer buffer
                                 (derived-mode-p 'tuned-dired-mode)))
                             (tuned-panel--buffers))))
        (if dired
            (progn
              ;; Select the open Dired, so `tuned-dired' moves it to the
              ;; directory instead of opening another one.
              (tuned-panel-show dired t)
              (tuned-dired directory))
          (tuned-dired directory))
        (when-let* ((window (tuned-panel-window side)))
          (with-current-buffer (window-buffer window)
            (when (derived-mode-p 'dired-mode)
              (hl-line-mode 1))))))))

(defun xueliang-dired-sidebar ()
  "Toggle Dired on the far left, or in the side panel.
Without the panel, the sidebar is its own window split off the frame root,
so opening it never deletes, reuses or replaces another window; closing it
deletes only the sidebar.  With `tuned-panel-mode' on, Dired is a tab of
the side panel: F6 hides the panel when it shows Dired, and otherwise
shows the current directory there; see `xueliang-dired-panel'."
  (interactive)
  (if (bound-and-true-p tuned-panel-mode)
      (xueliang-dired-panel)
    (xueliang-dired-sidebar--toggle)))

(defun xueliang-dired-sidebar--toggle ()
  "Open the far-left Dired sidebar, or close it; see `xueliang-dired-sidebar'."
  (if-let* ((sidebar (xueliang-dired-sidebar--window)))
      (if (xueliang-dired-sidebar--dired-p sidebar)
          ;; A sole window cannot be deleted; replacing its buffer closes the view.
          (if (one-window-p)
              (kill-buffer (window-buffer sidebar))
            (delete-window sidebar))
        ;; The window was turned into something else; give it back to Dired.
        (select-window sidebar)
        (tuned-dired default-directory)
        (dired-hide-details-mode 1))
    (xueliang-cd-current-dir)
    (let ((buffer (tuned-dired-noselect default-directory))
          (window (split-window (frame-root-window)
                                (- (xueliang-dired-sidebar--width)) 'left)))
      (set-window-parameter window xueliang-dired-sidebar--parameter t)
      (set-window-buffer window buffer)
      (select-window window)
      (dired-hide-details-mode 1)
      (hl-line-mode 1))))

(defun xueliang-tagbar ()
  "Toggle the tagbar, in the side panel or as its own sidebar.
With `tuned-panel-mode' on, F7 hides the tagbar's panel when it shows the
tagbar, whichever panel or source window is selected; otherwise it shows
the tagbar there, bringing a hidden tab to the front.  Without the panel,
`tuned-tagbar-toggle' keeps its own toggle."
  (interactive)
  (if (bound-and-true-p tuned-panel-mode)
      (let* ((side (tuned-panel--role-side 'tagbar))
             (panel (tuned-panel-window side)))
        (if (and panel
                 (with-current-buffer (window-buffer panel)
                   (derived-mode-p 'tuned-tagbar-mode)))
            (tuned-panel-toggle-side side)
          (tuned-tagbar-toggle)))
    (tuned-tagbar-toggle)))

(defun xueliang-imenu-or-org-today ()
  "In Org jump to today's timestamp, elsewhere imenu." (interactive)
  (if (derived-mode-p 'org-mode)
      (swiper (format-time-string "<%Y-%m-%d"))
    (counsel-imenu)))

;; F12: fast search in a pre-compiled URL list
(defun xueliang-open-knowledge-links ()
  "Pick a line from my links file and open its URL or file link." (interactive)
  (let ((line (xueliang-read-in-order
               "Knowledge Link: "
               (with-temp-buffer (insert-file-contents xueliang-links-file)
                                 (split-string (buffer-string) "\n" t)))))
    (when (string-match "\\(\\(?:https?://\\|file:\\)[^ \t]+\\)" line)
      (require 'org) (org-link-open-from-string (match-string 1 line)))))

(defun xueliang-org-upheading-sort-by-priority ()
  "Move up one Org heading and sort its child entries by priority."
  (interactive)
  (when (derived-mode-p 'org-mode)
    (evil-next-line 1)
    (outline-up-heading 1 t) (org-sort-entries nil ?o)))

(defun xueliang-eshell-popup ()
  "Open eshell in the current file's directory, or toggle its panel.
With `tuned-panel-mode' on, eshell is a tab of the side panel: when that
panel is showing a shell, F5 hides the panel, whichever panel or source
window is selected; otherwise it shows the shell for the current folder.
The + page opens the shell even when its panel is showing one; see
`xueliang-eshell-open'."
  (interactive)
  (if (not (bound-and-true-p tuned-panel-mode))
      (xueliang-eshell-open)
    (let* ((side (tuned-panel--role-side 'eshell))
           (panel (tuned-panel-window side)))
      (if (and (not (bound-and-true-p tuned-panel--opening-tool))
               panel
               (eq (tuned-panel--role (window-buffer panel)) 'eshell))
          (tuned-panel-toggle-side side)
        (xueliang-eshell-open)))))

(add-hook 'eshell-mode-hook #'xueliang-eshell-setup)

(defun xueliang-panel-layout-setup ()
  "Put the tagbar on the left: in Dired's panel, or as its own sidebar."
  (setq tuned-tagbar-side 'left
        tuned-panel-layout
        '((left dired tagbar)
          (bottom quickfix eshell async-compile)
          (right git-status scratch jobs doctor byte-compile native-compile))))

(defun xueliang-function-keys-setup ()
  "Bind the function keys, F2 (the input method) excepted."
  (xueliang-panel-layout-setup)
  (setq tuned-home-panel-help         ; the home screen lists these
        '("F5    show or hide the shell"
          "F6    show or hide the files"
          "F7    show or hide the tags"
          "F8    show or hide Git status"
          "F9    this home screen"))
  (define-keymap :keymap global-map
    "<f3>"   #'counsel-imenu
    "<f4>"   #'evil-window-delete
    "<f5>"   #'xueliang-eshell-popup ; eshell panel on/off
    "<f6>"   #'xueliang-dired-sidebar ; Dired panel on/off
    "<f7>"   #'xueliang-tagbar          ; Tagbar-like imenu sidebar
    "<f8>"   #'xueliang-git-status-toggle ; Git status on/off
    "<f9>"   #'tuned-home
    "<f10>"  #'xueliang-imenu-or-org-today
    "<f11>"  #'xueliang-org-upheading-sort-by-priority ; sort Org subtree
    "<f12>"  #'xueliang-open-knowledge-links
    "C-<f4>" #'kill-buffer-and-window))

(defun xueliang-leader-setup ()
  "Bind the SPC keys of the commands above."
  (xueliang-leader "'"   "eshell"         #'xueliang-eshell-open ; here, ready to type
             "b s" "scratch window" #'xueliang-open-scratch-buffer-window
             "c c" "just all"       #'xueliang-just-make
             "f p" "dotfiles"       #'xueliang-find-file-in-dotfiles
             "g b" "blame"          #'tuned-gblame
             "g g" "git status"     #'xueliang-git-status-window))

(provide 'xueliang-commands)
;;; xueliang-commands.el ends here
