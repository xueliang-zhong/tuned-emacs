;;; tuned-quickfix.el --- one quickfix list and window, as in Vim -*- lexical-binding: t; -*-

;; Author: Xueliang Zhong
;; Version: 0.1.0
;; Package-Requires: ((emacs "30.1"))
;; Keywords: convenience, matching

;;; Commentary:

;; Vim keeps one quickfix list and shows it in one window at the bottom of
;; the screen.  `ivy-occur' instead opens a new *ivy-occur ...* buffer each
;; time, so the buffers pile up and each opens in a different window.
;;
;; Here every occur from an ivy list goes into the one quickfix buffer,
;; which replaces the last list, and the buffer is shown in a window of
;; `tuned-quickfix-height' lines at the bottom of the frame.  `ivy-occur' is
;; remapped in the ivy list, so every key bound to it (C-c C-o, and C-q or
;; M-w in the author's configuration) fills the quickfix list instead.  The
;; buffer is still an ivy occur buffer: RET opens the item at point, j and k
;; move, g refreshes the list and w edits the lines of a grep (wgrep).
;;
;; The buffer is named after the search, as *quickfix "defun"*, the way an
;; *ivy-occur swiper "defun"* buffer is: swiper and counsel's grep commands
;; read the search back from the quoted part of the name when they fill or
;; refresh the list.  It is renamed for each list; there is still one buffer.
;;
;; The quickfix list is also the buffer that `next-error' steps through, so
;; the Vim commands work from any window:
;;   :copen, :cwindow  show and select the quickfix window
;;   :cclose           close it, wherever the list is shown
;;   :cn, :cp          go to the next and previous item (Evil's own)
;;   ]q, [q            the same, as in vim-unimpaired
;; M-x tuned-quickfix-toggle shows or hides the window.
;;
;; Without ivy the module still loads: the window commands work on the last
;; list, and only the ivy remap waits for ivy.

;;; Code:

(require 'seq)
(eval-when-compile (require 'tuned-tel))

(defgroup tuned-quickfix nil
  "One quickfix list and window, as in Vim."
  :group 'convenience
  :prefix "tuned-quickfix-")

(defcustom tuned-quickfix-height 10
  "Height of the quickfix window, in lines, as Vim's :copen."
  :type 'integer
  :group 'tuned-quickfix)

(defvar tuned-quickfix--current nil
  "The one quickfix buffer, whatever its name now.")

(defun tuned-quickfix--buffer ()
  "Return the live quickfix buffer, or nil when there is no list yet."
  (and (buffer-live-p tuned-quickfix--current) tuned-quickfix--current))

(defun tuned-quickfix--name (search)
  "Return the quickfix buffer's name for SEARCH, or the plain name for nil.
The search is quoted as in an ivy occur buffer's name, where swiper and
counsel read it back."
  (declare (ftype (function ((or null string)) string)))
  (if search (format "*quickfix \"%s\"*" search) "*quickfix*"))

(tel-declare tuned-quickfix--name
  ((search (or null string))) string)

(tel-theorem quickfix-name-none ()
  :prop (equal (tuned-quickfix--name nil) "*quickfix*")
  :by ((unfold tuned-quickfix--name) (grind)))

(tel-theorem quickfix-name-some ((search string))
  :prop (equal (tuned-quickfix--name search)
               (concat "*quickfix \"" search "\"*"))
  :by ((unfold tuned-quickfix--name) (grind)))

(defun tuned-quickfix--window ()
  "Return the window showing the quickfix buffer in this frame, or nil."
  (when-let* ((buffer (tuned-quickfix--buffer)))
    (get-buffer-window buffer)))

(defun tuned-quickfix--list ()
  "Return the quickfix buffer, or signal that there is no list yet."
  (or (tuned-quickfix--buffer)
      (user-error "No quickfix list yet: C-c C-o in an ivy list makes one")))

(defun tuned-quickfix--fill (fill &optional search)
  "Empty the quickfix buffer, call FILL in it and return the buffer.
The buffer is reused, so its old text goes and the last list is replaced;
it is renamed after SEARCH.  The major mode and the buffer's own variables
of the last list go too, because an occur function sets some of them only
when it turns its mode on.  `buffer-read-only' outlives a change of major
mode, so it is cleared before FILL inserts the new list."
  (let ((buffer (or (tuned-quickfix--buffer)
                    (generate-new-buffer (tuned-quickfix--name search)))))
    (setq tuned-quickfix--current buffer)
    (with-current-buffer buffer
      (rename-buffer (tuned-quickfix--name search) t)
      (let ((inhibit-read-only t))
        (erase-buffer))
      (fundamental-mode)
      (setq buffer-read-only nil)
      (funcall fill))
    buffer))

(defvar tuned-panel-mode)
(declare-function tuned-panel-show "tuned-panel" (buffer &optional select))
(declare-function tuned-panel-hide-buffer "tuned-panel" (buffer))
(declare-function tuned-panel-restore-buffer "tuned-panel" (buffer))

(defun tuned-quickfix--show ()
  "Show the quickfix buffer at the bottom of the frame and return its window.
The window is a side window, so splitting the other windows never moves it,
and its height is kept when the frame is resized.  With `tuned-panel-mode'
on, the list is a tab of its panel, the bottom one unless
`tuned-panel-layout' says otherwise."
  (if (bound-and-true-p tuned-panel-mode)
      (tuned-panel-show (tuned-quickfix--list))
    (display-buffer-in-side-window
     (tuned-quickfix--list)
     `((side . bottom)
       (slot . 0)
       (window-height . ,tuned-quickfix-height)
       (preserve-size . (nil . t))
       (dedicated . t)))))

;;;###autoload
(defun tuned-quickfix-open ()
  "Show the quickfix window and select it, as Vim's :copen.
A window already showing the list is selected, not joined by a second one."
  (interactive)
  (select-window (or (tuned-quickfix--window) (tuned-quickfix--show))))

(defun tuned-quickfix--remove (window buffer)
  "Stop showing the list BUFFER in WINDOW.
A panel shows its other tab or closes; another window is closed.  The only
editing window stays, with the buffer it showed before."
  (cond
   ((and (bound-and-true-p tuned-panel-mode)
         (window-parameter window 'tuned-panel))
    (tuned-panel-hide-buffer buffer))
   ((or (window-parameter window 'window-side)
        (seq-some (lambda (other)
                    (and (not (eq other window))
                         (not (window-parameter other 'window-side))))
                  (window-list nil 'nomini)))
    (delete-window window))
   (t
    (set-window-dedicated-p window nil)
    (switch-to-prev-buffer window)
    (when (eq (window-buffer window) buffer)
      (set-window-buffer window (get-scratch-buffer-create))))))

;;;###autoload
(defun tuned-quickfix-close ()
  "Close the quickfix window, as Vim's :cclose.  The list is kept.
Every window of the frame stops showing it.  A panel maximized on the list
goes back to its side first, with the other panels (`tuned-panel-mode')."
  (interactive)
  (when (tuned-quickfix--window)
    (let ((buffer (tuned-quickfix--buffer)))
      (when (bound-and-true-p tuned-panel-mode)
        (tuned-panel-restore-buffer buffer))
      (dolist (window (get-buffer-window-list buffer 'nomini))
        ;; Hiding one panel tab may already have dealt with the next.
        (when (and (window-live-p window)
                   (eq (window-buffer window) buffer))
          (tuned-quickfix--remove window buffer))))))

;;;###autoload
(defun tuned-quickfix-toggle ()
  "Close the quickfix window when it is shown, otherwise open it."
  (interactive)
  (if (tuned-quickfix--window)
      (tuned-quickfix-close)
    (tuned-quickfix-open)))

(defun tuned-quickfix-take (buffer)
  "Make BUFFER the list `next-error' steps through, and open its window."
  (setq next-error-last-buffer buffer)
  (tuned-quickfix-open))

;;;###autoload
(defun tuned-quickfix-next (&optional n)
  "Go to the Nth next item of the quickfix list, as Vim's ]q."
  (interactive "p")
  (let ((next-error-last-buffer (tuned-quickfix--list)))
    (next-error n)))

;;;###autoload
(defun tuned-quickfix-previous (&optional n)
  "Go to the Nth previous item of the quickfix list, as Vim's [q."
  (interactive "p")
  (tuned-quickfix-next (- (or n 1))))

;;; From an ivy list

;; ivy's state is a structure; its text is set through the slot's offset,
;; which needs neither ivy nor its `setf' expander when this file compiles.
(require 'cl-lib)
(defvar ivy-last)
(defvar ivy-text)
(defvar ivy--old-cands)
(defvar ivy--occurs-list)
(defvar ivy-occur-last)
(defvar ivy-minibuffer-map)
(declare-function ivy-state-caller "ivy")
(declare-function ivy-state-collection "ivy")
(declare-function ivy-state-dynamic-collection "ivy")
(declare-function ivy--occur-default "ivy" (cands))
(declare-function ivy-occur-next-error "ivy" (n &optional reset))
(declare-function ivy-exit-with-action "ivy" (action &optional exit-code))

;;;###autoload
(defun tuned-quickfix-from-ivy ()
  "Put the candidates of the ivy list into the quickfix list and open it.
This is `ivy-occur' with one buffer: the list replaces the last one instead
of opening a new *ivy-occur* buffer.  The caller's own occur function fills
it, so a swiper or ripgrep list is a grep list, as with `ivy-occur'."
  (interactive)
  (unless (window-minibuffer-p)
    (user-error "No completion session is active"))
  (let* ((state ivy-last)
         (text ivy-text)
         (occur (or (plist-get ivy--occurs-list (ivy-state-caller state))
                    #'ivy--occur-default))
         (candidates (if (ivy-state-dynamic-collection state)
                         (funcall (ivy-state-collection state) text)
                       ivy--old-cands))
         (buffer (tuned-quickfix--fill (lambda () (funcall occur candidates))
                                       text)))
    (with-current-buffer buffer
      ;; As `ivy-occur' does, so g (`ivy-occur-revert-buffer') searches again.
      (aset state (cl-struct-slot-offset 'ivy-state 'text) text)
      (setq ivy-occur-last state)
      (setq-local next-error-function #'ivy-occur-next-error))
    (ivy-exit-with-action (lambda (_) (tuned-quickfix-take buffer)))))

(with-eval-after-load 'ivy
  (keymap-set ivy-minibuffer-map "<remap> <ivy-occur>" #'tuned-quickfix-from-ivy))

;;; Evil: :copen, :cclose and ]q, [q

(declare-function evil-ex-define-cmd "evil-ex" (cmd function))
(declare-function evil-define-key* "evil-core" (state keymap key def &rest bindings))
(defvar evil-normal-state-map)
(defvar evil-motion-state-map)
(defvar evil-collection-unimpaired-mode-map)

(with-eval-after-load 'evil
  (evil-ex-define-cmd "cope[n]" #'tuned-quickfix-open)
  (evil-ex-define-cmd "cw[indow]" #'tuned-quickfix-open)
  (evil-ex-define-cmd "ccl[ose]" #'tuned-quickfix-close)
  (dolist (map (list evil-normal-state-map evil-motion-state-map))
    (keymap-set map "] q" #'tuned-quickfix-next)
    (keymap-set map "[ q" #'tuned-quickfix-previous)))

;; evil-collection's unimpaired keys send ]q and [q to Flycheck or Flymake;
;; in Vim they step through the quickfix list.  Its mode map comes before the
;; state maps, so the keys are bound there too.
(with-eval-after-load 'evil-collection-unimpaired
  (evil-define-key* 'normal evil-collection-unimpaired-mode-map
                    (kbd "] q") #'tuned-quickfix-next
                    (kbd "[ q") #'tuned-quickfix-previous))

(provide 'tuned-quickfix)
;;; tuned-quickfix.el ends here
