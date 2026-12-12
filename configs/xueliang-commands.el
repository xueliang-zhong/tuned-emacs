;;; xueliang-commands.el --- my SPC keys and their commands -*- lexical-binding: t; -*-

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

(defvar tuned-leader-map)
(declare-function counsel-rg "counsel")
(declare-function counsel-git-grep "counsel")
(declare-function yas-minor-mode "yasnippet")
(declare-function yas-insert-snippet "yasnippet")
(declare-function yas-new-snippet "yasnippet")
(declare-function evil-append-line "evil-commands")
(declare-function tuned-eshell "tuned-eshell")

;; Split and move into the new window, like vim's :vs / :sp
(defun xueliang-split-right () (interactive) (select-window (split-window-right)))

(defun xueliang-split-below () (interactive) (select-window (split-window-below)))

;; Project search: ripgrep where it is installed, git grep where it is not
;; (git is on Windows too).  `SPC p s', `SPC s p' and `SPC *' all go through it.
(defun xueliang-search-project (&optional initial)
  "Search the project with ripgrep, or with git grep where ripgrep is not installed.
INITIAL is the text the search starts with."
  (interactive)
  (if (executable-find "rg")
      (counsel-rg initial)
    (counsel-git-grep initial)))

;; `SPC *': like Vim's <leader>*, search the project for the symbol
;; under the cursor.  No symbol under point just opens an empty prompt.
(defun xueliang-search-project-at-point ()
  "Search the project for the symbol at point."
  (interactive)
  (xueliang-search-project (thing-at-point 'symbol t)))

(defun xueliang-insert-snippet ()
  "Insert a yasnippet for the current mode (Spacemacs SPC i s)."
  (interactive)
  (require 'yasnippet)
  (yas-minor-mode 1)
  (yas-insert-snippet))

(defun xueliang-new-snippet ()
  "Create a new yasnippet for the current mode."
  (interactive)
  (require 'yasnippet)
  (yas-new-snippet))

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
