;;; tuned-parity-kit.el --- write down what a configuration does -*- lexical-binding: t; -*-

;; Run in a child batch Emacs, one per configuration:
;;
;;   emacs -Q --batch -l tests/tuned-parity-kit.el \
;;     --eval '(tuned-parity-kit-run "full" ROOT PACKAGES CRAFTED HOME OUT)'
;;
;; Each line of OUT is CONTEXT<tab>KEY<tab>VALUE: what a key runs, in every
;; Evil state of several kinds of buffer and in the minibuffer maps; every
;; SPC key and Ex command; and the settings that change how editing behaves.

;;; Code:

(require 'cl-lib)
(require 'seq)
(require 'subr-x)

(declare-function tuned-leader--collect "tuned-key-bindings")
(defvar tuned-leader-map)
(defvar evil-ex-commands)

(defconst tuned-parity-kit-settings
  '(truncate-lines indent-tabs-mode tab-width scroll-margin
    scroll-conservatively use-short-answers create-lockfiles
    backup-by-copying vc-follow-symlinks delete-selection-mode
    electric-pair-mode column-number-mode save-place-mode savehist-mode
    global-auto-revert-mode global-auto-revert-non-file-buffers
    kill-do-not-save-duplicates winner-mode winum-mode
    global-evil-surround-mode evil-escape-mode evil-escape-key-sequence
    evil-escape-delay evil-shift-width evil-want-C-u-scroll
    evil-want-C-i-jump evil-want-C-h-delete evil-want-Y-yank-to-eol
    evil-want-fine-undo evil-undo-system evil-search-module
    evil-symbol-word-search evil-respect-visual-line-mode
    evil-emacs-state-modes evil-insert-state-modes evil-motion-state-modes
    tuned-completion-mode tuned-completion-style tuned-completion-auto-prefix
    tuned-panel-mode tuned-windows-mode max-mini-window-height
    switch-to-buffer-obey-display-actions switch-to-buffer-in-dedicated-window
    tab-always-indent completion-cycle-threshold dired-dwim-target
    which-key-mode repeat-mode
    native-comp-jit-compilation native-comp-enable-subr-trampolines)
  "Variables whose values both configurations should agree on.")

(defun tuned-parity-kit--keys ()
  "Every key looked up in every buffer state."
  (append
   (mapcar #'char-to-string (number-sequence 33 126))
   '("SPC" "TAB" "RET" "DEL" "<escape>" "<up>" "<down>" "<left>" "<right>"
     "<prior>" "<next>" "<home>" "<end>" "<backtab>" "C-<f4>" "s-x" "C-SPC"
     "C-." "C-M-u")
   (cl-loop for c from ?a to ?z collect (format "C-%c" c))
   (cl-loop for c from ?a to ?z collect (format "M-%c" c))
   (cl-loop for c from ?0 to ?9 collect (format "M-%c" c))
   (cl-loop for i from 1 to 12 collect (format "<f%d>" i))
   (cl-loop for prefix in '("g" "z" "[" "]" "*" "%" "C-w" "C-x" "C-c")
            append (cl-loop for c from 33 to 126
                            collect (format "%s %c" prefix c)))
   (cl-loop for c from ?a to ?z collect (format "C-x C-%c" c))
   (cl-loop for c from ?a to ?z collect (format "C-w C-%c" c))))

(defun tuned-parity-kit--value (command)
  "COMMAND, what a key is bound to, as a word."
  (cond ((null command) "-")
        ((keymapp command) "prefix")
        ((symbolp command)
         (symbol-name (or (command-remapping command) command)))
        (t "lambda")))

(defvar tuned-parity-kit--lines nil)

(defun tuned-parity-kit--note (context key value)
  "Record that KEY in CONTEXT is VALUE."
  (push (format "%s\t%s\t%s" context key value) tuned-parity-kit--lines))

(defun tuned-parity-kit--skipped-p (event)
  "Non-nil for an EVENT that is no key: a menu, the mouse, a range."
  (or (consp event)
      (and (symbolp event)
           (string-match-p
            (concat "\\`\\(?:menu-bar\\|tool-bar\\|tab-bar\\|tab-line\\|header-line"
                    "\\|mode-line\\|remap\\|vertical\\|horizontal\\|bottom\\|right\\|left\\)"
                    "\\|mouse\\|wheel\\|drag\\|touch\\|-fringe\\|-margin")
            (symbol-name event))
           (not (memq event '(left right))))))

(defun tuned-parity-kit--bound (map prefix seen)
  "Put every key sequence MAP binds, after PREFIX, into the table SEEN.
Sequences longer than four events are not followed."
  (map-keymap
   (lambda (event binding)
     (unless (tuned-parity-kit--skipped-p event)
       (let ((keys (vconcat prefix (vector event))))
         (puthash (key-description keys) t seen)
         (when (and (< (length keys) 4) (keymapp binding))
           (tuned-parity-kit--bound binding keys seen)))))
   map))

(defun tuned-parity-kit--all-keys (maps)
  "The listed keys, and every key sequence one of MAPS binds."
  (let ((seen (make-hash-table :test #'equal)))
    (dolist (key (tuned-parity-kit--keys))
      (puthash (key-description (kbd key)) t seen))
    (dolist (map maps)
      (tuned-parity-kit--bound map [] seen))
    (sort (hash-table-keys seen) #'string<)))

(defun tuned-parity-kit--buffer (name buffer states)
  "Record every key in BUFFER, called NAME, in each of the Evil STATES."
  (save-window-excursion
    (switch-to-buffer buffer)
    (dolist (state states)
      (funcall (intern (format "evil-%s-state" state)))
      (dolist (key (tuned-parity-kit--all-keys (current-active-maps t)))
        (tuned-parity-kit--note
         (format "%s/%s" name state) key
         (tuned-parity-kit--value
          (ignore-errors (key-binding (kbd key)))))))))

(defun tuned-parity-kit--map (name map)
  "Record every key of the keymap MAP, called NAME."
  (dolist (key (tuned-parity-kit--all-keys (list map)))
    (let ((command (lookup-key map (kbd key))))
      (tuned-parity-kit--note
       name key (tuned-parity-kit--value
                 (and (not (numberp command)) command))))))

(defun tuned-parity-kit--collect (folder)
  "Record the whole configuration, using the files of FOLDER."
  (setq tuned-parity-kit--lines nil)
  (let ((file (expand-file-name "sample.el" folder)))
    (write-region "(message \"hello\")\n" nil file nil 'quiet)
    (find-file file)
    (tuned-parity-kit--buffer "elisp" (current-buffer)
                              '(normal insert visual motion)))
  (with-current-buffer (get-buffer-create "sample.txt")
    (text-mode)
    (tuned-parity-kit--buffer "text" (current-buffer) '(normal insert)))
  (require 'dired)
  (tuned-parity-kit--buffer "dired" (dired-noselect folder) '(normal visual))
  (require 'tuned-dired)
  (tuned-parity-kit--buffer "tuned-dired" (tuned-dired-noselect folder)
                            '(normal visual))
  (require 'tuned-git-status)
  (with-current-buffer (get-buffer-create "sample-status")
    (tuned-git-status-mode)
    (tuned-parity-kit--buffer "git-status" (current-buffer) '(normal visual)))
  (require 'eshell)
  (let ((default-directory folder))
    (save-window-excursion
      (tuned-parity-kit--buffer "eshell" (eshell) '(insert normal))))
  (tuned-parity-kit--map "minibuffer" minibuffer-local-map)
  (require 'ivy)
  (tuned-parity-kit--map "ivy" (symbol-value 'ivy-minibuffer-map))
  (tuned-parity-kit--map "ex-line" (symbol-value 'evil-command-line-map))
  (dolist (row (tuned-leader--collect tuned-leader-map "SPC"))
    (tuned-parity-kit--note "leader" (nth 0 row)
                            (tuned-parity-kit--value (nth 2 row))))
  (dolist (entry evil-ex-commands)
    (tuned-parity-kit--note "ex" (car entry) (format "%s" (cdr entry))))
  (dolist (variable tuned-parity-kit-settings)
    (tuned-parity-kit--note "setting" variable
                            (if (boundp variable)
                                (prin1-to-string (default-value variable))
                              "-")))
  (nreverse tuned-parity-kit--lines))

(defun tuned-parity-kit-run (which root packages crafted home out)
  "Load the WHICH configuration and write what it does to OUT.
WHICH is \"full\" or \"term\"; ROOT is the checkout, PACKAGES the package
directory, CRAFTED the Crafted Emacs checkout and HOME an empty
`user-emacs-directory', so no file of the user's is read or written."
  (setq user-emacs-directory (file-name-as-directory home))
  (defvar tuned-root)
  (defvar tuned-crafted-home)
  (defvar tuned-load-author-config)
  (defvar xueliang-personal-el-pattern)
  (setq tuned-root (file-name-as-directory root)
        tuned-crafted-home (file-name-as-directory crafted)
        tuned-load-author-config t
        load-prefer-newer t
        ;; Personal files are not part of either configuration.
        xueliang-personal-el-pattern (expand-file-name "none/*.el" home))
  (add-to-list 'load-path (expand-file-name "lisp" root))
  (if (equal which "full")
      (progn
        (load (expand-file-name "early-init" root) nil t)
        (setq package-user-dir packages)
        (load (expand-file-name "init" root) nil t)
        (run-hooks 'after-init-hook 'emacs-startup-hook))
    ;; What a terminal start runs before the config: early-init.el and the
    ;; head of init.el.
    (load (expand-file-name "early-init" root) nil t)
    (require 'tuned-core)
    (tuned-disable-native-compilation)
    (setq package-user-dir packages)
    (setq tuned-term-session t)
    (load (expand-file-name "configs/xueliang-config" root) nil t))
  (let ((lines (tuned-parity-kit--collect (file-name-as-directory home)))
        (coding-system-for-write 'utf-8-unix))
    (write-region (concat (mapconcat #'identity lines "\n") "\n")
                  nil out nil 'quiet))
  ;; Nothing to save: the home is thrown away.
  (setq kill-emacs-hook nil)
  (cancel-function-timers 'savehist-autosave))

(provide 'tuned-parity-kit)
;;; tuned-parity-kit.el ends here
