;;; tuned-help.el --- a ? key in every tuned-emacs buffer, listing its keys -*- lexical-binding: t; -*-

;; Author: Xueliang Zhong
;; Version: 0.2.0
;; Package-Requires: ((emacs "30.1"))
;; Keywords: help

;;; Commentary:

;; Every tuned-emacs buffer (Dired, Git status, the jobs list and so on) binds
;; `?' to `tuned-help'.  It lists the keys that work in this buffer, each with
;; what it does, in an ivy list.  Typing filters
;; the list by key or by description; RET runs the command of the entry picked.
;; C-g leaves it.
;;
;; Each mode with a `?' list written with `tuned-help-define-menu' has its keys
;; grouped, with a short description of each command, in the order written.
;; A key there is one printable character, a control key such as C-k, or one
;; of the named keys RET and TAB.  The keys are checked by the tests.
;;
;; A mode without a written list gets an automatic one: the keys active in the
;; buffer when `?' is pressed, from its keymaps.  Only single printable keys are
;; listed, and the argument commands (digit-argument and the like) are left out.
;; The keys the list uses itself (q and ?) are left out too.
;;
;; Home is the one buffer without `?': it is the start screen, and its keys are
;; shown on it.

;;; Code:

(require 'seq)
(require 'subr-x)
(require 'evil nil t) ; optional: the normal and motion state binding
(eval-when-compile (require 'tuned-tel))

(defconst tuned-help--reserved '("q" "?")
  "Keys the help list does not show: it uses them to leave or to show itself.
C-g and ESC are not printable, so they are never shown either.")

(defconst tuned-help--named-keys '("RET" "TAB")
  "Named keys a written list may show, besides single characters and C- keys.
RET and TAB often run a buffer's main command, such as opening the item at
point or folding a section.  The automatic list still shows only printable
characters.")

(defconst tuned-help--max-description 44
  "The longest description of a key in the help list, in characters.")

(defvar tuned-help--entries nil
  "The (KEY . COMMAND) pairs for the buffer whose help is being shown.")

(defvar tuned-help--menu-specs nil
  "The groups of each written list, as (MODE . GROUPS), for the tests.")

(defun tuned-help--excluded-maps ()
  "The global keymaps, which are not the keys of one buffer."
  (delq nil (mapcar (lambda (symbol)
                      (and (boundp symbol) (keymapp (symbol-value symbol))
                           (symbol-value symbol)))
                    '(global-map
                      evil-normal-state-map evil-motion-state-map
                      evil-insert-state-map evil-visual-state-map
                      evil-emacs-state-map evil-operator-state-map
                      evil-replace-state-map))))

(defconst tuned-help--noise
  '(digit-argument negative-argument universal-argument
    universal-argument-more self-insert-command)
  "Commands the list never shows: they only feed a count or type a character.")

(defun tuned-help--printable-p (event)
  "Non-nil when EVENT is a printable ASCII character a help key can be."
  (declare (ftype (function (integer) boolean)))
  (and (natnump event) (<= 33 event 126)))

(tel-declare tuned-help--printable-p ((event int)) bool)

(tel-theorem help-printable-iff ((event int))
  :prop (iff (equal (tuned-help--printable-p event) t)
             (and (<= 33 event) (<= event 126)))
  :by ((unfold tuned-help--printable-p) (grind)))

(defun tuned-help--collect ()
  "Return the (KEY . COMMAND) pairs of the keys active in this buffer.
The first map that binds a key wins, so the buffer's own keys beat the
shared ones, also when its binding is one the list cannot show, such as a
prefix or a lambda.  Keys bound to `self-insert-command' are not listed."
  (let ((seen (make-hash-table :test #'equal))
        (excluded (tuned-help--excluded-maps))
        entries)
    (dolist (map (current-active-maps t))
      (unless (memq map excluded)
        (map-keymap
         (lambda (event def)
           ;; A nil binding falls through to the next map.
           (when (and def (tuned-help--printable-p event))
             (let ((key (string event)))
               (unless (gethash key seen)
                 (puthash key t seen)
                 (when (and (symbolp def) (commandp def)
                            (not (memq def tuned-help--noise))
                            (not (member key tuned-help--reserved)))
                   (push (cons key def) entries))))))
         map)))
    (sort (nreverse entries) (lambda (a b) (string< (car a) (car b))))))

(defun tuned-help--description (command)
  "A short description of COMMAND: the first line of its documentation."
  (let* ((doc (documentation command t))
         (line (if doc (car (split-string doc "\n")) (symbol-name command))))
    (truncate-string-to-width (string-trim line) tuned-help--max-description
                              nil nil "…")))

;;;###autoload
(defun tuned-help ()
  "Show the keys of this buffer, the same in every tuned-emacs buffer.
The keys are listed for completion: typing filters them, and RET runs the
command of the entry picked.  C-g leaves the list."
  (interactive)
  (let ((groups (tuned-help--written-groups)))
    (if groups
        (tuned-help--choose (tuned-help--written-items groups))
      (setq tuned-help--entries (tuned-help--collect))
      (if tuned-help--entries
          (tuned-help--choose (tuned-help--automatic-items tuned-help--entries))
        (message "No keys to show in %s" (buffer-name))))))

(defun tuned-help--written-groups ()
  "The groups of the written list for this buffer's mode, or nil.
A mode derived from one with a list uses that list."
  (cdr (seq-find (lambda (entry) (derived-mode-p (car entry)))
                 tuned-help--menu-specs)))

(defun tuned-help--spec-description (description)
  "Return DESCRIPTION as the list shows it.
A string is shown as it is.  A function is called, in the buffer where ?
was pressed, for a key whose meaning depends on where it is used."
  (if (functionp description) (funcall description) description))

(defun tuned-help--written-items (groups)
  "The (GROUP KEY DESCRIPTION COMMAND) items of the written GROUPS."
  (mapcan (lambda (group)
            (mapcar (lambda (spec)
                      (list (car group) (nth 0 spec)
                            (tuned-help--spec-description (nth 1 spec))
                            (nth 2 spec)))
                    (cdr group)))
          groups))

(defun tuned-help--automatic-items (entries)
  "The (GROUP KEY DESCRIPTION COMMAND) items of the automatic ENTRIES."
  (mapcar (lambda (entry)
            (list "" (car entry) (tuned-help--description (cdr entry)) (cdr entry)))
          entries))

(defun tuned-help--ordered (alist)
  "A completion table of the labels of ALIST, in ALIST's order, not sorted.
The groups keep the order they were written in."
  (lambda (string pred action)
    (if (eq action 'metadata)
        '(metadata (display-sort-function . identity)
                   (cycle-sort-function . identity))
      (complete-with-action action alist string pred))))

(defun tuned-help--choose (items)
  "Ask for one of ITEMS by completion, and run its command."
  (let* ((alist (mapcar (lambda (item)
                          (cons (string-trim
                                 (format "%-12s %-3s %-44s"
                                         (nth 0 item) (nth 1 item) (nth 2 item)))
                                (nth 3 item)))
                        items))
         (choice (completing-read "Key: " (tuned-help--ordered alist) nil t))
         (command (cdr (assoc choice alist))))
    (call-interactively command)))

(defun tuned-help--register (mode groups)
  "Record that the list GROUPS is the help of MODE."
  (setq tuned-help--menu-specs
        (cons (cons mode groups)
              (assq-delete-all mode tuned-help--menu-specs))))

(defun tuned-help--bind-menu-keys (map groups)
  "Bind the keys of the list GROUPS in Evil's normal and motion states, in MAP.
Evil's own state maps come before a mode's map, so without this a key the
mode binds, such as n in Dired, would run Evil's command.  The list then
shows what the key really does."
  (when (fboundp 'evil-define-key*)
    (dolist (group groups)
      (dolist (spec (cdr group))
        (let ((key (kbd (nth 0 spec))) (command (nth 2 spec)))
          (evil-define-key* 'normal map key command)
          (evil-define-key* 'motion map key command))))))

(defmacro tuned-help-define-menu (mode &rest groups)
  "Define the help list of the major mode MODE, with GROUPS.
Each group is (TITLE (KEY DESCRIPTION COMMAND) ...).  KEY is one character,
a control key such as \"C-k\", or a name in `tuned-help--named-keys', and it
must be a key that MODE's buffer really binds to COMMAND; the keys are also
bound in Evil's normal and motion states, so they work there too.
DESCRIPTION is a string, or a function called when ? is pressed, for a key
that does different things in different places."
  `(progn
     (tuned-help--bind-menu-keys ,(intern (format "%s-map" mode)) ',groups)
     (tuned-help--register ',mode ',groups)))

(defun tuned-help-bind (map)
  "Bind `?' to `tuned-help' in MAP, and in Evil's normal and motion states."
  (keymap-set map "?" #'tuned-help)
  (when (fboundp 'evil-define-key*)
    (evil-define-key* 'normal map "?" #'tuned-help)
    (evil-define-key* 'motion map "?" #'tuned-help)))

(provide 'tuned-help)
;;; tuned-help.el ends here
