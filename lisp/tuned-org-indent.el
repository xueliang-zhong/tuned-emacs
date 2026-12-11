;;; tuned-org-indent.el --- Fast virtual indentation for org-indent  -*- lexical-binding: t; -*-

;; Author: Xueliang Zhong
;; Version: 0.1.0
;; Package-Requires: ((emacs "30.1") (org "9.6"))
;; Keywords: outlines, convenience

;;; Commentary:
;; `org-indent-mode' draws the outline indentation with `line-prefix' and
;; `wrap-prefix' text properties, one pair per line.  On a large file the
;; initial pass is slow.  This module replaces the pass and keeps everything
;; else of org-indent (the mode, its hooks, its refresh after edits, the
;; faces, the user options).  Pure Emacs Lisp; the result is the same text
;; properties the original sets.
;;
;; Where the time went, and what replaces it:
;;
;; - `org-at-item-p' parses the line with `org-element-at-point' for every
;;   line.  Here a line is a list item when its first non-blank character can
;;   start a bullet and `org-item-re' matches, except inside the verbatim
;;   blocks (src, example, export, comment, verse), which are tracked by one
;;   search per block.  Both give the same answer on every line; the tests
;;   compare whole buffers against the original.
;; - `org-list-item-body-column' re-matches and measures the line.  Here the
;;   column comes from the indentation and the bullet already in hand.
;; - Each line built its own `wrap-prefix' string and got its own
;;   `add-text-properties' call.  Here the strings are cached per (level,
;;   indentation), so equal lines share one object, and a run of lines with
;;   the same pair of strings gets a single call.  Fewer calls and fewer
;;   text-property intervals also make later redisplay and edits cheaper.
;; - The time and input checks of the sliced pass run every
;;   `tuned-org-indent--check-interval' lines, not on every line.
;; - The first idle slice indents the window first, so the text you look at
;;   is right at once; the rest of the buffer follows in idle slices.
;;
;; Enable with `tuned-org-indent-mode' (global).  It advises
;; `org-indent-add-properties' and `org-indent-initialize-buffer' only;
;; turning it off restores the original behavior.

;;; Code:

(require 'cl-lib)

(defvar org-indent--text-line-prefixes)
(defvar org-indent--heading-line-prefixes)
(defvar org-indent--inlinetask-line-prefixes)
(defvar org-indent-mode)
(defvar org-indent-mode-hook)
(defvar org-indent--initial-marker)
(defvar org-indent-agentized-buffers)
(defvar org-indent-agent-resume-timer)
(defvar org-indent-agent-resume-delay)
(defvar org-adapt-indentation)
(defvar org-outline-regexp)
(defvar org-list-allow-alphabetical)
(defvar org-list-two-spaces-after-bullet-regexp)
(defvar org-property-start-re)
(defvar org-property-end-re)
(defvar org-property-re)
(declare-function org-get-limited-outline-regexp "org" (&optional toplevel))
(declare-function org-item-re "org-list" ())
(declare-function org-at-planning-p "org" ())
(declare-function org-at-clock-log-p "org-clock" ())
(declare-function org-indent-initialize-agent "org-indent" ())

(defgroup tuned-org-indent nil
  "Fast virtual indentation for `org-indent-mode'."
  :group 'org-indent
  :prefix "tuned-org-indent-")

(defcustom tuned-org-indent-window-first t
  "Non-nil means the first idle slice indents what the windows show first."
  :type 'boolean)

(defconst tuned-org-indent--check-interval 128
  "Lines between two checks for pending input or an expired time slice.")

(defconst tuned-org-indent--wrap-columns 160
  "Indentations up to this column get a cached `wrap-prefix' string.")

(defconst tuned-org-indent--verbatim-begin-re
  "^[ \t]*#\\+begin_\\(src\\|example\\|export\\|comment\\|verse\\)\\(?:[ \t]\\|$\\)"
  "A line that opens a block whose content is not parsed as Org elements.")

;;;; Cached prefix strings

;; A `wrap-prefix' is the line prefix plus some spaces (or the stars of a
;; headline), with the `org-indent' face.  The caches are keyed on the prefix
;; vectors `org-indent--compute-prefixes' makes, so a new vector (after the
;; mode is enabled again or the indentation changes) starts a fresh cache.

(defvar tuned-org-indent--text-owner nil)
(defvar tuned-org-indent--text-wraps nil
  "Vector, by level, of vectors of wrap strings, by indentation.")
(defvar tuned-org-indent--heading-owner nil)
(defvar tuned-org-indent--heading-wraps nil)
(defvar tuned-org-indent--task-owner nil)
(defvar tuned-org-indent--task-wraps nil)

(defun tuned-org-indent--make-wrap (line tail)
  "Return LINE followed by TAIL as a string with the `org-indent' face."
  (let ((s (concat line tail)))
    (add-text-properties 0 (length s) (list 'face 'org-indent) s)
    s))

(defsubst tuned-org-indent--text-wrap (level indentation)
  "Return the wrap string of a text line of LEVEL indented to INDENTATION."
  (if (>= indentation tuned-org-indent--wrap-columns)
      (tuned-org-indent--make-wrap (aref org-indent--text-line-prefixes level)
                                   (make-string indentation ?\s))
    (let ((row (aref tuned-org-indent--text-wraps level)))
      (unless row
        (setq row (make-vector tuned-org-indent--wrap-columns nil))
        (aset tuned-org-indent--text-wraps level row))
      (or (aref row indentation)
          (aset row indentation
                (tuned-org-indent--make-wrap
                 (aref org-indent--text-line-prefixes level)
                 (make-string indentation ?\s)))))))

(defsubst tuned-org-indent--heading-wrap (cache prefixes level)
  "Return the wrap string of a headline with LEVEL stars.
CACHE is the vector of already built strings; PREFIXES the line prefixes."
  (or (aref cache level)
      (aset cache level
            (tuned-org-indent--make-wrap
             (aref prefixes level) (concat (make-string level ?*) " ")))))

(defun tuned-org-indent--sync-caches ()
  "Drop the caches that belong to prefix vectors that are no longer current."
  (unless (eq tuned-org-indent--text-owner org-indent--text-line-prefixes)
    (setq tuned-org-indent--text-owner org-indent--text-line-prefixes
          tuned-org-indent--text-wraps
          (make-vector (length org-indent--text-line-prefixes) nil)))
  (unless (eq tuned-org-indent--heading-owner org-indent--heading-line-prefixes)
    (setq tuned-org-indent--heading-owner org-indent--heading-line-prefixes
          tuned-org-indent--heading-wraps
          (make-vector (length org-indent--heading-line-prefixes) nil)))
  (unless (eq tuned-org-indent--task-owner org-indent--inlinetask-line-prefixes)
    (setq tuned-org-indent--task-owner org-indent--inlinetask-line-prefixes
          tuned-org-indent--task-wraps
          (make-vector (length org-indent--inlinetask-line-prefixes) nil))))

;;;; Context at the start of a region

(defun tuned-org-indent--verbatim-end (name bound)
  "Return the start of the line that ends the NAME block, searching to BOUND.
Point is on the block's opening line.  A headline ends the
search: it also ends the block for Org's parser.  Return nil when the block
is not closed, in which case Org does not see a block either."
  (let ((case-fold-search t))
    (save-excursion
      (end-of-line)
      (when (re-search-forward
             (concat "^\\(?:\\*+ \\|[ \t]*#\\+end_" (regexp-quote name)
                     "\\(?:[ \t]*$\\)\\)")
             bound t)
        (let ((bol (line-beginning-position)))
          (and (not (eq (char-after bol) ?*)) bol))))))

(defun tuned-org-indent--start-context (limited-bol-re)
  "Return (LEVEL . BLOCK-END) for the line at point.
LEVEL is the level of the headline above, 0 before the first one.  BLOCK-END is
the position of the line that closes the verbatim block point is inside, or
0.  LIMITED-BOL-RE matches a headline start at the beginning of a line."
  (let* ((case-fold-search t)
         (here (point))
         (head (and (re-search-backward limited-bol-re nil t)
                    (cons (match-beginning 0) (- (match-end 0) (match-beginning 0) 1))))
         (level (if head (cdr head) 0))
         (block-end 0))
    (goto-char here)
    ;; Inside a verbatim block when the nearest delimiter above is a "begin".
    (when (re-search-backward
           "^[ \t]*#\\+\\(begin\\|end\\)_\\(src\\|example\\|export\\|comment\\|verse\\)\\(?:[ \t]\\|$\\)"
           (if head (car head) 1) t)
      (when (string-equal-ignore-case (match-string 1) "begin")
        (let ((name (match-string 2)))
          (setq block-end (or (tuned-org-indent--verbatim-end name nil) 0))
          ;; The block must still be open at HERE.
          (when (<= block-end here) (setq block-end 0)))))
    (goto-char here)
    (cons level block-end)))

;;;; The pass

(defun tuned-org-indent-add-properties (beg end &optional delay)
  "Add indentation properties between BEG and END.
Same contract as `org-indent-add-properties': DELAY, when non-nil, is a time
value; the pass then throws `interrupt' with the position it stopped at, on
pending input or after DELAY."
  (save-match-data
    (save-excursion
      (save-restriction
        (widen)
        (tuned-org-indent--sync-caches)
        (goto-char beg)
        (forward-line 0)
        (let* ((case-fold-search t)
               (outline-re org-outline-regexp)
               (limited-re (org-get-limited-outline-regexp))
               (limited-bol-re (if (string-prefix-p "^" limited-re)
                                   limited-re
                                 (concat "^" limited-re)))
               (item-re (org-item-re))
               (alpha (bound-and-true-p org-list-allow-alphabetical))
               (two-spaces org-list-two-spaces-after-bullet-regexp)
               (headline-data (eq org-adapt-indentation 'headline-data))
               (text-prefixes org-indent--text-line-prefixes)
               (heading-prefixes org-indent--heading-line-prefixes)
               (task-prefixes org-indent--inlinetask-line-prefixes)
               (heading-wraps tuned-org-indent--heading-wraps)
               (task-wraps tuned-org-indent--task-wraps)
               (top (1- (length text-prefixes)))
               (ctx (tuned-org-indent--start-context limited-bol-re))
               (level (car ctx))
               (block-end (cdr ctx))
               (time-limit (and delay (time-add nil delay)))
               (countdown tuned-org-indent--check-interval)
               (gc-cons-threshold (max gc-cons-threshold (* 128 1024 1024)))
               (run-beg nil) (run-line nil) (run-wrap nil))
          (cl-flet ((flush (to)
                      (when run-beg
                        (add-text-properties
                         run-beg to
                         (list 'line-prefix run-line 'wrap-prefix run-wrap)))))
            (with-silent-modifications
              (while (and (<= (point) end) (not (eobp)))
                (let ((bol (point)) line wrap)
                  ;; Periodic interrupt checks (see the commentary).
                  (when (and delay (<= (setq countdown (1- countdown)) 0))
                    (setq countdown tuned-org-indent--check-interval)
                    (cond
                     ((input-pending-p)
                      (flush bol) (throw 'interrupt bol))
                     ((time-less-p time-limit nil)
                      (flush bol)
                      (setq org-indent-agent-resume-timer
                            (run-with-idle-timer
                             (time-add (current-idle-time)
                                       org-indent-agent-resume-delay)
                             nil #'org-indent-initialize-agent))
                      (throw 'interrupt bol))))
                  (when (and (> block-end 0) (>= bol block-end))
                    (setq block-end 0))
                  (let* ((c (char-after))
                         (indent
                          (if (or (eq c ?\s) (eq c ?\t))
                              (let ((ws (skip-chars-forward " ")))
                                (if (eq (char-after) ?\t)
                                    (progn (skip-chars-forward " \t") (current-column))
                                  ws))
                            0)))
                    (setq c (char-after))
                    (cond
                     ;; Headline or inline task.
                     ((and (eq c ?*) (eq indent 0)
                           (progn (goto-char bol) (looking-at outline-re)))
                      (let* ((nstars (- (match-end 0) bol 1))
                             (k (min nstars top))
                             (task (not (looking-at-p limited-re))))
                        (if task
                            (setq line (aref task-prefixes k)
                                  wrap (tuned-org-indent--heading-wrap
                                        task-wraps task-prefixes k))
                          (setq line (aref heading-prefixes k)
                                wrap (tuned-org-indent--heading-wrap
                                      heading-wraps heading-prefixes k)
                                level nstars))))
                     ;; List item: the wrap prefix is where the body starts.
                     ((and (eq block-end 0)
                           c
                           (or (eq c ?-) (eq c ?+) (eq c ?*)
                               (and (>= c ?0) (<= c ?9))
                               (and alpha (or (and (>= c ?a) (<= c ?z))
                                              (and (>= c ?A) (<= c ?Z)))))
                           (progn (goto-char bol) (looking-at item-re)))
                      (let ((start (progn (skip-chars-forward " \t") (point))))
                        (skip-chars-forward "^ \t\n")
                        (let ((body (+ indent (- (point) start)
                                       (if (and two-spaces
                                                (string-match-p
                                                 two-spaces
                                                 (buffer-substring-no-properties
                                                  start (point))))
                                           2 1))))
                          (setq line (aref text-prefixes (min level top))
                                wrap (tuned-org-indent--text-wrap
                                      (min level top) body)))))
                     ;; Regular line.
                     (t
                      ;; A verbatim block opens here: find where it closes.
                      (when (and (eq block-end 0) (eq c ?#)
                                 (progn (goto-char bol)
                                        (looking-at tuned-org-indent--verbatim-begin-re)))
                        (let ((name (match-string 1)))
                          (setq block-end
                                (or (tuned-org-indent--verbatim-end name nil) 0))))
                      (if (and headline-data
                               (progn (goto-char bol)
                                      (or (org-at-planning-p)
                                          (org-at-clock-log-p)
                                          (looking-at-p org-property-start-re)
                                          (looking-at-p org-property-end-re)
                                          (looking-at-p org-property-re))))
                          (let ((k (min level top)))
                            (setq line (aref heading-prefixes k)
                                  wrap (tuned-org-indent--heading-wrap
                                        heading-wraps heading-prefixes k)))
                        (let ((k (min level top)))
                          (setq line (aref text-prefixes k)
                                wrap (tuned-org-indent--text-wrap k indent)))))))
                  ;; Extend the current run, or flush it and start another.
                  (unless (and run-beg (eq line run-line) (eq wrap run-wrap))
                    (flush bol)
                    (setq run-beg bol run-line line run-wrap wrap))
                  (forward-line 1)))
              (flush (point)))))))))

;;;; Window first

(defvar-local tuned-org-indent--window-done nil
  "Non-nil once the windows of this buffer were indented first.")

(defun tuned-org-indent--window-first (buffer _delay)
  "Indent what the windows show of BUFFER, once, before the sliced pass."
  (when (and tuned-org-indent-window-first (buffer-live-p buffer))
    (with-current-buffer buffer
      (when (and org-indent-mode (not tuned-org-indent--window-done))
        (setq tuned-org-indent--window-done t)
        (dolist (win (get-buffer-window-list buffer nil t))
          (let ((beg (window-start win))
                (end (save-excursion
                       (goto-char (window-start win))
                       (forward-line (* 2 (window-body-height win)))
                       (point))))
            (tuned-org-indent-add-properties beg end)))))))

(defun tuned-org-indent--reset-window-done ()
  (setq tuned-org-indent--window-done nil))

(defun tuned-org-indent--kick (buffer)
  "Start the agent for BUFFER now instead of after its 0.2 s idle wait."
  (when (and (buffer-live-p buffer) (fboundp 'org-indent-initialize-agent))
    (with-current-buffer buffer
      (when (and org-indent-mode (memq buffer org-indent-agentized-buffers))
        (org-indent-initialize-agent)))))

(defun tuned-org-indent--after-mode (&rest _)
  "Schedule the first slice as soon as Emacs is idle."
  (when (bound-and-true-p org-indent-mode)
    (run-with-idle-timer 0 nil #'tuned-org-indent--kick (current-buffer))))

;;;###autoload
(define-minor-mode tuned-org-indent-mode
  "Make `org-indent-mode' indent buffers much faster.
Replaces the line pass of org-indent with `tuned-org-indent-add-properties'
and indents the windows first."
  :global t
  :group 'tuned-org-indent
  (cond
   (tuned-org-indent-mode
    (advice-add 'org-indent-add-properties :override
                #'tuned-org-indent-add-properties)
    (advice-add 'org-indent-initialize-buffer :before
                #'tuned-org-indent--window-first)
    (advice-add 'org-indent-mode :after #'tuned-org-indent--after-mode)
    (add-hook 'org-indent-mode-hook #'tuned-org-indent--reset-window-done))
   (t
    (advice-remove 'org-indent-add-properties #'tuned-org-indent-add-properties)
    (advice-remove 'org-indent-initialize-buffer #'tuned-org-indent--window-first)
    (advice-remove 'org-indent-mode #'tuned-org-indent--after-mode)
    (remove-hook 'org-indent-mode-hook #'tuned-org-indent--reset-window-done))))

(provide 'tuned-org-indent)
;;; tuned-org-indent.el ends here
