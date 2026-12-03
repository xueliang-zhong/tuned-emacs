;;; tuned-help.el --- a ? key in every tuned-emacs buffer, showing its keys -*- lexical-binding: t; -*-

;; Author: Xueliang Zhong
;; Version: 0.1.0
;; Package-Requires: ((emacs "30.1"))
;; Keywords: help

;;; Commentary:

;; Every tuned-emacs buffer (Dired, Git status, the jobs list and so on) binds
;; `?' to `tuned-help'.  It opens a transient menu, as Magit's `?' does, that
;; lists the keys that work in this buffer, each with what it does.  A key in
;; the menu runs its command; ESC and C-g leave the menu.
;;
;; Each mode with a `?' menu has one written with `tuned-help-define-menu':
;; its keys are grouped, with a short description of each command, laid out
;; in columns as Magit lays out its menu.  The menu's keys are checked
;; against the real bindings by the profile check in the tests.
;;
;; A mode without a written menu gets an automatic one: the keys active in
;; the buffer when `?' is pressed, from its keymaps.  Only single printable
;; keys are listed, and the argument commands (digit-argument and the like)
;; are left out.  The keys the menu uses itself (q, ?, C-g and ESC) are left
;; out too.
;;
;; Home is the one buffer without `?': it is the start screen, and its keys
;; are shown on it.

;;; Code:

(require 'seq)
(require 'subr-x)
(require 'transient)
(require 'evil nil t) ; optional: the normal and motion state binding

(defconst tuned-help--reserved '("q" "?")
  "Keys the help menu does not list: it uses them to leave or to show itself.
C-g and ESC are not printable, so they are never listed either.")

(defconst tuned-help--max-description 44
  "The longest description of a key in the help menu, in characters.")

(defvar tuned-help--entries nil
  "The (KEY . COMMAND) pairs for the buffer whose help is being shown.")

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
  "Commands a menu never lists: they only feed a count or type a character.")

(defun tuned-help--printable-p (event)
  "Non-nil when EVENT is a printable ASCII character a menu key can be."
  (and (integerp event) (<= 33 event 126)))

(defun tuned-help--collect ()
  "Return the (KEY . COMMAND) pairs of the keys active in this buffer.
The first map that binds a key wins, so the buffer's own keys beat the
shared ones.  Keys bound to `self-insert-command' are not listed."
  (let ((seen (make-hash-table :test #'equal))
        (excluded (tuned-help--excluded-maps))
        entries)
    (dolist (map (current-active-maps t))
      (unless (memq map excluded)
        (map-keymap
         (lambda (event def)
           (when (and (tuned-help--printable-p event)
                      (symbolp def) (commandp def)
                      (not (memq def tuned-help--noise)))
             (let ((key (string event)))
               (unless (or (member key tuned-help--reserved)
                           (gethash key seen))
                 (puthash key t seen)
                 (push (cons key def) entries)))))
         map)))
    (sort (nreverse entries) (lambda (a b) (string< (car a) (car b))))))

(defun tuned-help--description (command)
  "A short description of COMMAND: the first line of its documentation."
  (let* ((doc (documentation command t))
         (line (if doc (car (split-string doc "\n")) (symbol-name command))))
    (truncate-string-to-width (string-trim line) tuned-help--max-description
                              nil nil "…")))

(defun tuned-help--specs ()
  "The menu's suffix specifications: one (KEY DESCRIPTION COMMAND) per entry.
A transient's children must be suffixes, not columns, so the menu is one
column of keys.  The count of keys is in the menu's title."
  (mapcar (lambda (entry)
            (list (car entry)
                  (tuned-help--description (cdr entry))
                  (cdr entry)))
          tuned-help--entries))

(defun tuned-help--setup-children (_children)
  "Return the menu's children: a suffix for each key of the buffer."
  (transient-parse-suffixes 'tuned-help-menu (tuned-help--specs)))

(transient-define-prefix tuned-help-menu ()
  "The keys of the buffer the menu was opened from.
Press a key to run its command; ESC or C-g leaves the menu."
  [:setup-children tuned-help--setup-children])

;;;###autoload
(defun tuned-help ()
  "Show the keys of this buffer in a menu, the same in every tuned-emacs buffer.
A key in the menu runs its command.  ESC and C-g leave the menu.  A buffer
with more keys than `tuned-help-menu-max-keys' lists them with completion."
  (interactive)
  (let ((menu (tuned-help--menu-for)))
    (if menu
        (let ((items (tuned-help--written-items (tuned-help--written-groups))))
          (if (> (length items) tuned-help-menu-max-keys)
              (tuned-help--choose items)
            (funcall menu)))
      (setq tuned-help--entries (tuned-help--collect))
      (cond ((null tuned-help--entries)
             (message "No keys to show in %s" (buffer-name)))
            ((> (length tuned-help--entries) tuned-help-menu-max-keys)
             (tuned-help--choose (tuned-help--automatic-items tuned-help--entries)))
            (t (transient-setup 'tuned-help-menu))))))

(defvar tuned-help-menu-max-keys 20
  "The most keys a `?' menu shows as a transient menu.
A buffer with more keys than this lists them with completion, as a list
the minibuffer (vertico) filters as you type: a transient menu that is
wider than the frame has its columns cut off.")

(defun tuned-help--written-groups ()
  "The groups of the written menu for this buffer's mode, or nil."
  (cdr (seq-find (lambda (entry) (derived-mode-p (car entry)))
                 tuned-help--menu-specs)))

(defun tuned-help--written-items (groups)
  "The (GROUP KEY DESCRIPTION COMMAND) items of the written menu GROUPS."
  (mapcan (lambda (group)
            (mapcar (lambda (spec)
                      (list (car group) (nth 0 spec) (nth 1 spec) (nth 2 spec)))
                    (cdr group)))
          groups))

(defun tuned-help--automatic-items (entries)
  "The (GROUP KEY DESCRIPTION COMMAND) items of the automatic menu ENTRIES."
  (mapcar (lambda (entry)
            (list "" (car entry) (tuned-help--description (cdr entry)) (cdr entry)))
          entries))

(defun tuned-help--choose (items)
  "Ask for one of ITEMS by completion, and run its command.
Typing filters the list, by key or by description."
  (let* ((table (mapcar (lambda (item)
                          (cons (string-trim
                                 (format "%-3s %-44s %s"
                                         (nth 1 item) (nth 2 item) (nth 0 item)))
                                (nth 3 item)))
                        items))
         (choice (completing-read "Key: " table nil t)))
    (call-interactively (cdr (assoc choice table)))))

(defvar tuned-help--menus nil
  "The written menus, as (MODE . PREFIX-COMMAND), newest first.")

(defvar tuned-help--menu-specs nil
  "The groups of each written menu, as (MODE . GROUPS), for the tests.")

(defun tuned-help--register (mode name groups)
  "Record that the menu NAME, laid out as GROUPS, is the help of MODE."
  (setq tuned-help--menus
        (cons (cons mode name)
              (assq-delete-all mode tuned-help--menus)))
  (setq tuned-help--menu-specs
        (cons (cons mode groups)
              (assq-delete-all mode tuned-help--menu-specs))))

(defun tuned-help--menu-for ()
  "The written menu for the major mode of this buffer, or nil.
A mode derived from one with a menu uses that menu."
  (cdr (seq-find (lambda (entry) (derived-mode-p (car entry)))
                 tuned-help--menus)))

(defun tuned-help--bind-menu-keys (map groups)
  "Bind the keys of the menu GROUPS in Evil's normal and motion states, in MAP.
Evil's own state maps come before a mode's map, so without this a key the
mode binds, such as n in Dired, would run Evil's command.  The menu then
shows what the key really does."
  (when (fboundp 'evil-define-key*)
    (dolist (group groups)
      (dolist (spec (cdr group))
        (let ((key (kbd (nth 0 spec))) (command (nth 2 spec)))
          (evil-define-key* 'normal map key command)
          (evil-define-key* 'motion map key command))))))

(defconst tuned-help-menu-column-rows 26
  "The most lines a column of a written help menu may take.
A column taller than the frame is cut off at the bottom, and a menu wider
than the frame at the right, so a long menu is split into more columns.")

(defun tuned-help--columns (groups)
  "Pack GROUPS, in order, into columns of at most `tuned-help-menu-column-rows'.
Each group takes its title line and one line per key; a group is never split
between columns, and a group taller than a column gets a column of its own.
Return a list of columns, each a list of groups."
  (let (columns column (rows 0))
    (dolist (group groups)
      (let ((size (1+ (length (cdr group)))))
        (when (and column (> (+ rows size) tuned-help-menu-column-rows))
          (push (nreverse column) columns)
          (setq column nil rows 0))
        (push group column)
        (setq rows (+ rows size))))
    (when column (push (nreverse column) columns))
    (nreverse columns)))

(defun tuned-help--column-layout (column)
  "The transient layout vector of COLUMN, a list of groups shown one under another.
The first group's title heads the column.  Each later group's title is a
line of its own inside the column, under the keys before it: transient
allows only one level of groups, so the sections are headings of one group."
  (let ((items nil) (first t))
    (dolist (group column)
      (unless first (push (car group) items))
      (setq first nil)
      (dolist (spec (cdr group))
        (push (list (nth 0 spec) (nth 1 spec) (nth 2 spec)) items)))
    `[,(car (car column)) ,@(nreverse items)]))

(defmacro tuned-help-define-menu (mode &rest groups)
  "Define the help menu of the major mode MODE, laid out as GROUPS.
Each group is (TITLE (KEY DESCRIPTION COMMAND) ...).  The groups are shown
side by side, as Magit's menu shows its sections, and a group that would
make a column taller than `tuned-help-menu-column-rows' starts a new column.
KEY must be a key that MODE's buffer really binds to COMMAND; the keys are
also bound in Evil's normal and motion states, so they work there too."
  (let ((name (intern (format "tuned-help-%s-menu" mode))))
    `(progn
       (transient-define-prefix ,name ()
         ,(format "The keys of %s." mode)
         [,@(mapcar #'tuned-help--column-layout
                    (tuned-help--columns groups))])
       (tuned-help--bind-menu-keys ,(intern (format "%s-map" mode)) ',groups)
       (tuned-help--register ',mode ',name ',groups))))

(defun tuned-help-bind (map)
  "Bind `?' to `tuned-help' in MAP, and in Evil's normal and motion states."
  (keymap-set map "?" #'tuned-help)
  (when (fboundp 'evil-define-key*)
    (evil-define-key* 'normal map "?" #'tuned-help)
    (evil-define-key* 'motion map "?" #'tuned-help)))

;; ESC leaves a transient.  Transient's own keys are ESC ESC ESC (all of
;; them) and C-g (one level); a single ESC, which a GUI sends as a key, was
;; not one of them.
(with-eval-after-load 'transient
  (keymap-set transient-base-map "<escape>" #'transient-quit-one))

(provide 'tuned-help)
;;; tuned-help.el ends here
