;;; tuned-git-commands.el --- Async Vim-fugitive style Git commands  -*- lexical-binding: t; -*-

;; Author: Xueliang Zhong
;; Version: 0.1.0
;; Package-Requires: ((emacs "30.1") (tuned-git-status "0.1.0"))
;; Keywords: tools, vc, convenience

;;; Commentary:
;; The G* commands, in the spirit of vim-fugitive:
;;   Gstatus  show the status buffer from tuned-git-status.el
;;   Gblame   toggle the blame window on the left of the current file
;;   Gwrite   stage the current file
;;   Gcommit  commit the current file with an "Update <file>" message
;; All of them are also available as Ex commands (`:Gstatus', `:Gblame',
;; `:Gwrite', `:Gcommit').  The status buffer itself lives in
;; tuned-git-status.el.

;;; Code:

(require 'tuned-help) ; the ? key
(require 'subr-x)         ; truncate-string-to-width
(require 'tuned-git-show) ; faces, `--show-commit' and, through it, the core
(require 'tuned-async)    ; owned processes
(require 'tuned-spinner)  ; the loader
(eval-when-compile (require 'tuned-tel))
(declare-function tuned-git-core-write "tuned-git-core" (job))
(declare-function tuned-git-core-executable "tuned-git-core" ())

;; ============================================================
;; GBlame - git blame on the left, like vim's :Gblame
;; ============================================================
;; `tuned-gblame' (SPC g b, or :Gblame) shows one line of blame for
;; every line of the current file in a narrow window on the left:
;; abbreviated commit, author and date, aligned with the file.  Different
;; commits get different hash colours, so the boundaries between commits
;; stand out; uncommitted lines stay dim.  The window follows the source
;; window while scrolling, highlights the line at point, refreshes after
;; saving, and closes with `q'.  RET on a blame line shows that commit.
;;
;; `git blame' runs asynchronously: the window is filled at once with one
;; placeholder line per source line, so scrolling and point still line up,
;; and the mode-line loader of `tuned-spinner' says the data is on its way.
;; A refresh keeps the old lines visible until the new ones arrive, so
;; saving never makes the blame window flicker.  The process runs in the
;; GBlame buffer's `blame' slot of `tuned-async', so a newer request or a
;; killed buffer throws an older answer away.
(defface tuned-gblame-current-line
  '((t :inherit highlight))
  "Face for the line at point in the GBlame window."
  :group 'faces)

(defvar-local tuned-gblame--buffer nil
  "GBlame buffer of this source buffer, when GBlame is open.")
(defvar-local tuned-gblame--root nil
  "Repository root of the source buffer's file.")
(defvar-local tuned-gblame--file nil
  "Absolute name of the file being blamed.")

(defvar-local tuned-gblame--source nil
  "Source buffer of this GBlame buffer.")
(defvar-local tuned-gblame--rows nil
  "(TOP . RUNS) of the row heights this GBlame buffer last copied.")
(defvar-local tuned-gblame--row-overlays nil
  "The overlays that hide or raise the rows of this GBlame buffer.")
(defvar-local tuned-gblame--timer nil
  "The pending read of the blame after an edit of this source buffer.")
(defvar-local tuned-gblame--temp nil
  "The file that holds the text being blamed.")
(defvar-local tuned-gblame--seen nil
  "The (SOURCE . BLAME) views as this GBlame buffer last aligned them.")
(defvar-local tuned-gblame--highlight nil
  "Overlay marking the source line in this GBlame buffer.")

(defvar-local tuned-gblame--blank nil
  "Non-nil while this GBlame buffer holds only placeholder lines.")

(defvar-local tuned-gblame--center nil
  "Overlay drawing the loader in the middle of a blank GBlame window.")

(defun tuned-gblame--draw-center (frame)
  "Draw FRAME in the middle of this GBlame window while it is blank.
nil, or a buffer that already shows blame, removes it.  It is drawn on an
empty placeholder line, so the window stays aligned with the source file."
  (setq tuned-gblame--center
        (tuned-spinner-draw-center
         tuned-gblame--center
         (and frame tuned-gblame--blank (concat frame "  git blame…")) 'in-place)))

(defun tuned-gblame--start-spinner ()
  "Show the loader in this GBlame buffer's mode-line slot.
The blame window is narrow, so the loader sits at the left edge of the
mode line, which is not truncated.  It runs until the blame answers.
While the window is still blank, the same frames are drawn in its middle
too, on the slot's clock."
  (tuned-spinner-mode-line-start "git blame" :also #'tuned-gblame--draw-center))

(defun tuned-gblame--stop-spinner ()
  "End the loader in this GBlame buffer's mode-line slot."
  (tuned-spinner-mode-line-stop))

(defun tuned-gblame--placeholders (lines)
  "Fill this GBlame buffer with LINES empty lines.
One line per source line keeps scrolling and point aligned while the
blame is still loading.  A later render replaces them."
  (setq tuned-gblame--blank t)
  (let ((inhibit-read-only t))
    (erase-buffer)
    (dotimes (_ lines) (insert "\n"))
    (when (overlayp tuned-gblame--highlight)
      (delete-overlay tuned-gblame--highlight))
    (setq tuned-gblame--highlight (make-overlay (point-min) (point-min)))
    (overlay-put tuned-gblame--highlight 'face 'tuned-gblame-current-line)))

(defun tuned-gblame--render (records)
  "Replace this GBlame buffer with blame RECORDS.
Keep point on the same line, so a refresh does not jump."
  ;; The blame is in: the middle loader goes at once, even while the
  ;; mode line keeps its loader for its minimum time.
  (setq tuned-gblame--blank nil
        ;; The new text has not been aligned: the source leads.
        tuned-gblame--seen nil
        tuned-gblame--rows nil)
  (tuned-gblame--draw-center nil)
  (let ((inhibit-read-only t)
        (line (line-number-at-pos)))
    (erase-buffer)
    (tuned-gblame--insert records)
    (goto-char (point-min))
    (when (overlayp tuned-gblame--highlight)
      (delete-overlay tuned-gblame--highlight))
    (setq tuned-gblame--highlight (make-overlay (point) (point)))
    (overlay-put tuned-gblame--highlight 'face 'tuned-gblame-current-line)
    (goto-char (point-min))
    (forward-line (1- (max 1 line)))))

(defun tuned-gblame--resync ()
  "Align the GBlame window with its source window after a render."
  (when (and (buffer-live-p tuned-gblame--source)
             (get-buffer-window (current-buffer) t))
    (with-current-buffer tuned-gblame--source
      (tuned-gblame--sync (get-buffer-window tuned-gblame--source t)))))

(defun tuned-gblame--fail (output)
  "Report a failed `git blame' in this GBlame buffer, showing OUTPUT.
The mode line keeps the error, so the message stays visible while the
placeholders remain for alignment."
  (tuned-spinner-mode-line-fail "git blame" output))

(defun tuned-gblame--teardown ()
  "Stop the loader and the process of this GBlame buffer."
  (tuned-gblame--stop-spinner)
  (tuned-async-cancel 'blame)
  (when tuned-gblame--temp
    (ignore-errors (delete-file tuned-gblame--temp))))

(defun tuned-gblame--parse (output)
  "Return blame records (LINE HASH AUTHOR TIME) parsed from OUTPUT.
OUTPUT is the text of `git blame --porcelain' or `--line-porcelain'.  With
the first, only one line of each commit carries AUTHOR and TIME; see
`tuned-gblame--complete'."
  (let (records
        (line nil) (hash nil) (author nil) (time nil))
    (dolist (text (split-string output "\n"))
      (cond
       ((string-match "\\`\\([0-9a-f]+\\) [0-9]+ \\([0-9]+\\)" text)
        (setq hash (match-string 1 text)
              line (string-to-number (match-string 2 text))
              author nil
              time nil))
       ((string-prefix-p "author " text)
        (setq author (substring text 7)))
       ((string-prefix-p "author-time " text)
        (setq time (string-to-number (substring text 12))))
       ;; The tab-prefixed line is the content and ends a record.
       ((and hash (string-prefix-p "\t" text))
        (push (list line hash (or author "?") time) records)
        (setq hash nil))))
    records))

(defun tuned-gblame--complete (records)
  "Give every one of RECORDS the author and time of its commit.
`git blame --porcelain' writes them once per commit, which is a fraction of
the text `--line-porcelain' writes and parses as much faster.  RECORDS are
changed in place and returned."
  (let ((known (make-hash-table :test #'equal)))
    (dolist (record records)
      (when (and (nth 3 record) (not (gethash (nth 1 record) known)))
        (puthash (nth 1 record) (nthcdr 2 record) known)))
    (dolist (record records)
      (unless (nth 3 record)
        (when-let* ((details (gethash (nth 1 record) known)))
          (setcdr (cdr record) (list (nth 0 details) (nth 1 details))))))
    records))

(defun tuned-gblame--pad (text width)
  "Return TEXT padded with spaces to WIDTH display columns."
  (concat text (make-string (max 0 (- width (string-width text))) ?\s)))

(defvar tuned-gblame-hash-faces
  '(font-lock-keyword-face        ; blue
    font-lock-warning-face        ; orange
    font-lock-string-face         ; green
    font-lock-function-name-face  ; magenta
    font-lock-doc-face            ; brown
    font-lock-constant-face       ; purple
    font-lock-type-face)          ; pink
  "Faces that colour different commits in a GBlame window.
A commit gets the next face the first time it appears in the file, so
commits next to each other are easy to tell apart.  The faces inherit
from the active theme; set this to nil to colour every hash with
`tuned-git-status-hash'.")

(defun tuned-gblame--format (record face)
  "Return the display line for one blame RECORD.
Its hash is coloured with FACE."
  (pcase-let ((`(,_ ,hash ,author ,time) record))
    (when (string-match-p "\\`0+\\'" hash)
      (setq author "Not Committed Yet"))
    (let ((short (substring hash 0 (min 8 (length hash))))
          (author (truncate-string-to-width author 18 nil nil "…"))
          (date (if time (format-time-string "%Y-%m-%d" time) "")))
      (concat (propertize short 'face face)
              " "
              (tuned-gblame--pad author 18)
              " "
              (propertize date 'face 'tuned-git-status-comment)))))

(defun tuned-gblame--insert (records)
  "Insert one line per source line for blame RECORDS.
Different commits get different hash colours, so the boundaries between
commits are easy to see."
  (let ((table (make-hash-table :test #'eql))
        (faces (vconcat tuned-gblame-hash-faces))
        (face-of (make-hash-table :test #'equal))
        (next 0)
        (lines 0)
        ;; Every line of a commit reads the same: format it once.
        (text-of (make-hash-table :test #'equal)))
    (dolist (record records)
      (puthash (car record) record table)
      (setq lines (max lines (car record))))
    (dotimes (i lines)
      (let* ((record (gethash (1+ i) table))
             (hash (and record (cadr record)))
             (face (cond
                    ((null record) nil)
                    ;; An uncommitted line gets no colour of its own.
                    ((string-match-p "\\`0+\\'" hash)
                     'tuned-git-status-comment)
                    ((gethash hash face-of))
                    ((zerop (length faces))
                     'tuned-git-status-hash)
                    (t
                     (let ((face (aref faces (mod next (length faces)))))
                       (setq next (1+ next))
                       (puthash hash face face-of)
                       face))))
             (start (point)))
        (insert (if record
                    (or (gethash hash text-of)
                        (puthash hash (tuned-gblame--format record face)
                                 text-of))
                  "")
                "\n")
        (when record
          (add-text-properties start (1- (point))
                               (list 'tuned-gblame-hash hash)))))))

(defun tuned-gblame--fill (buffer root file)
  "Start filling BUFFER with the blame of FILE in ROOT.
The git process runs asynchronously: the buffer shows one placeholder
line per source line and a loader until the output arrives."
  (with-current-buffer buffer
    (unless (> (buffer-size) 0)
      (tuned-gblame--placeholders
       (if (buffer-live-p tuned-gblame--source)
           (with-current-buffer tuned-gblame--source
             (count-lines (point-min) (point-max)))
         0)))
    (tuned-gblame--start-spinner)
    (when tuned-gblame--temp
      (ignore-errors (delete-file tuned-gblame--temp)))
    (setq tuned-gblame--temp (make-temp-file "tuned-gblame-"))
    (let ((temp tuned-gblame--temp))
      (with-current-buffer tuned-gblame--source
        (let ((coding-system-for-write buffer-file-coding-system))
          (save-restriction
            (widen)
            (write-region (point-min) (point-max) temp nil 'quiet)))))
    (tuned-async-run
     :name "tuned-gblame"
     :command (append (list (tuned-git-core-executable) "--no-pager" "-c" "core.quotepath=false"
                        "blame" "--porcelain" "--contents" tuned-gblame--temp "--")
                      (list (file-relative-name file root)))
     :directory root
     :slot 'blame
     :on-done (lambda (output code)
                (tuned-gblame--stop-spinner)
                (if (zerop code)
                    (progn
                      (tuned-gblame--render
                       (tuned-gblame--complete (tuned-gblame--parse output)))
                      (tuned-gblame--resync))
                  (tuned-gblame--fail output))))))

(defun tuned-gblame--view (window &optional start)
  "Return (WINDOW TOP LINE): the first line WINDOW shows and that of its point.
START, when given, is where WINDOW is about to start."
  (with-current-buffer (window-buffer window)
    (list window
          (line-number-at-pos (or start (window-start window)))
          (line-number-at-pos (window-point window)))))

(tel-type gblame-side (member source blame))

(defun tuned-gblame--leader (seen source blame selected)
  "Return which window the other one follows: `source', `blame' or nil.
SOURCE and BLAME are the two views now (see `tuned-gblame--view'), SEEN
is (SOURCE . BLAME) as they were last aligned, or nil, and SELECTED is
`blame' when the GBlame window is selected.  The window that moved leads,
the selected one when both did.  A GBlame window not aligned yet follows
the source."
  (declare (ftype (function ((or null cons) list list (member source blame)) (or null (member source blame)))))
  (if (or (null seen) (not (equal (car (cdr seen)) (car blame))))
      'source
    (let ((source-moved (not (equal (car seen) source)))
          (blame-moved (not (equal (cdr seen) blame))))
      (cond ((and blame-moved (eq selected 'blame)) 'blame)
            (source-moved 'source)
            (blame-moved 'blame)))))

(tel-declare tuned-gblame--leader
  ((seen (or null (cons (list nat) (list nat))))
   (source (list nat)) (blame (list nat)) (selected gblame-side))
  (or null gblame-side)
  :requires (and (consp source) (consp blame)
                 (or (null seen) (consp (cdr seen)))))

(tel-theorem blame-leader-settles
    ((source (list nat)) (blame (list nat)) (selected gblame-side))
  :prop (implies (and (consp source) (consp blame))
                 :then (equal (tuned-gblame--leader (cons source blame) source blame selected)
                              nil))
  :by ((intro h) (unfold tuned-gblame--leader) (grind)))

(tel-theorem blame-leader-blame-moved
    ((s (list nat)) (b (list nat)) (blame (list nat)) (selected gblame-side))
  :prop (implies (and (consp s) (consp b) (consp blame)
                      (equal (car b) (car blame))
                      (not (equal b blame)))
                 :then (equal (tuned-gblame--leader (cons s b) s blame selected)
                              'blame))
  :by ((intro h) (unfold tuned-gblame--leader) (grind)))

(tel-theorem blame-leader-source-moved
    ((s (list nat)) (b (list nat)) (source (list nat)) (selected gblame-side))
  :prop (implies (and (consp s) (consp b) (consp source)
                      (not (equal s source)))
                 :then (equal (tuned-gblame--leader (cons s b) source b selected)
                              'source))
  :by ((intro h) (unfold tuned-gblame--leader) (grind)))

(tel-theorem blame-leader-new-window
    ((s (list nat)) (b (list nat)) (source (list nat)) (blame (list nat))
     (selected gblame-side))
  :prop (implies (and (consp s) (consp b) (consp source) (consp blame)
                      (not (equal (car b) (car blame))))
                 :then (equal (tuned-gblame--leader (cons s b) source blame selected)
                              'source))
  :by ((intro h) (unfold tuned-gblame--leader) (grind)))

(defun tuned-gblame--follow (window view)
  "Make WINDOW show the lines of VIEW, keeping its point's column."
  (pcase-let ((`(,_ ,top ,line) view))
    (with-current-buffer (window-buffer window)
      (let* ((height (max 1 (window-body-height window)))
             ;; Keep point inside the visible lines: otherwise redisplay
             ;; scrolls back and the window never appears to follow.
             (target (if (and (>= line top)
                              (< (save-excursion
                                   (goto-char (point-min))
                                   (forward-line (1- top))
                                   (let ((from (point)))
                                     (forward-line (- line top))
                                     (count-screen-lines from (point) nil window)))
                                 height))
                         line
                       top))
             (column (save-excursion
                       (goto-char (window-point window))
                       (current-column))))
        (set-window-start window
                          (save-excursion
                            (goto-char (point-min))
                            (forward-line (1- top))
                            (point))
                          t)
        (set-window-point window
                          (save-excursion
                            (goto-char (point-min))
                            (forward-line (1- target))
                            (move-to-column column)
                            (point)))))))

(defun tuned-gblame--header-p (window)
  "Non-nil when WINDOW has a header line."
  (let ((parameter (window-parameter window 'header-line-format)))
    (and (not (eq parameter 'none))
         (or parameter
             (buffer-local-value 'header-line-format (window-buffer window)))
         t)))

(declare-function tuned-context--fit "tuned-context" (window &optional start))

(defun tuned-gblame--level (source blame start)
  "Give the BLAME window a header line when the SOURCE window has one.
Without it the file's lines sit a row below their blame.  START is where
SOURCE is about to start, or nil."
  ;; The context bar comes and goes with the source's first line.
  (when (fboundp 'tuned-context--fit)
    (tuned-context--fit source start))
  ;; The same faces, so that the header lines are as tall.
  (let ((faces (buffer-local-value 'face-remapping-alist
                                   (window-buffer source))))
    (with-current-buffer (window-buffer blame)
      (unless (equal faces face-remapping-alist)
        (setq-local face-remapping-alist (copy-tree faces)))))
  (let ((header (if (tuned-gblame--header-p source) " " 'none)))
    (unless (equal header (window-parameter blame 'header-line-format))
      (set-window-parameter blame 'header-line-format header)
      (force-mode-line-update t))))

(defun tuned-gblame--heights (window)
  "Return (TOP . RUNS), the heights of the rows WINDOW shows.
TOP is the line of its start.  Each run is (LINES . PIXELS): LINES lines
that are PIXELS tall each, a wrapped line with all its rows and a hidden
line not at all."
  (with-current-buffer (window-buffer window)
    (save-excursion
      (goto-char (window-start window))
      (let ((room (window-body-height window t))
            (from (point))
            runs top)
        (forward-line 0)
        (setq top (line-number-at-pos))
        (while (and (> room 0) (not (eobp)))
          (if (invisible-p (point))
              ;; A fold goes in one step, however long it is.
              (let ((start (point)))
                (goto-char (next-single-char-property-change (point) 'invisible))
                (unless (bolp) (forward-line 1))
                (push (cons (count-lines start (point)) 0) runs))
            (let ((height (cdr (window-text-pixel-size
                                window (max from (point))
                                (line-beginning-position 2)))))
              (push (cons 1 height) runs)
              (setq room (- room height))
              (forward-line 1))))
        (cons top (nreverse runs))))))

(defun tuned-gblame--level-rows (source blame)
  "Make each row of the BLAME window as tall as that of SOURCE beside it."
  (let ((rows (tuned-gblame--heights source)))
    (with-current-buffer (window-buffer blame)
      (unless (equal rows tuned-gblame--rows)
        (setq tuned-gblame--rows rows)
        (mapc #'delete-overlay tuned-gblame--row-overlays)
        (setq tuned-gblame--row-overlays nil)
        (save-excursion
          (goto-char (point-min))
          (forward-line (1- (car rows)))
          (pcase-dolist (`(,lines . ,height) (cdr rows))
            (let ((start (point)))
              (forward-line lines)
              (let ((overlay (make-overlay start (point))))
                (if (= height 0)
                    (overlay-put overlay 'invisible t)
                  ;; A blank as tall as the source's row.  At the start of
                  ;; the line, where a truncated line still draws it: a
                  ;; `line-height' on the newline is lost there.
                  (overlay-put overlay 'before-string
                               (propertize
                                " " 'display
                                `(space :width (1) :height (,height)))))
                (push overlay tuned-gblame--row-overlays)))))))))

(defun tuned-gblame--pre-redisplay (window)
  "Level the GBlame window and its source before either is drawn.
WINDOW is one of the two.  Whatever changed the rows, a fold, a face, an
image or a timer, is drawn here.  Both buffers run this: redisplay may ask
only about the selected window."
  (let* ((buffer (window-buffer window))
         (blame (or (buffer-local-value 'tuned-gblame--buffer buffer) buffer))
         (source (and (buffer-live-p blame)
                      (buffer-local-value 'tuned-gblame--source blame)))
         (source-window (and (buffer-live-p source)
                             (if (eq buffer source) window
                               (get-buffer-window source t))))
         (blame-window (and source-window
                            (if (eq buffer blame) window
                              (get-buffer-window blame t)))))
    (when blame-window
      (tuned-gblame--level source-window blame-window
                           (window-start source-window))
      (tuned-gblame--level-rows source-window blame-window))))

(defun tuned-gblame--after-change (&rest _)
  "Read the blame again soon: an edit moved the lines."
  (when (timerp tuned-gblame--timer)
    (cancel-timer tuned-gblame--timer))
  (setq tuned-gblame--timer
        (run-with-idle-timer 0.3 nil (lambda (buffer)
                                       (when (buffer-live-p buffer)
                                         (with-current-buffer buffer
                                           (tuned-gblame--refresh))))
                             (current-buffer))))

(defun tuned-gblame--sync (&optional window new-start)
  "Keep a file's window and its GBlame window on the same lines.
WINDOW is either of the two and defaults to the selected one;
`window-scroll-functions' also passes its NEW-START.  Whichever moved
leads: see `tuned-gblame--leader'."
  (let* ((window (or window (selected-window)))
         (buffer (window-buffer window))
         (blame (or (buffer-local-value 'tuned-gblame--buffer buffer) buffer))
         (source (and (buffer-live-p blame)
                      (buffer-local-value 'tuned-gblame--source blame)))
         (find (lambda (wanted)
                 (cond ((eq buffer wanted) window)
                       ((eq (window-buffer (selected-window)) wanted)
                        (selected-window))
                       (t (get-buffer-window wanted t)))))
         (source-window (and (buffer-live-p source) (funcall find source)))
         (blame-window (and source-window (funcall find blame))))
    (when blame-window
      (tuned-gblame--level source-window blame-window
                           (and (eq source-window window) new-start))
      (let* ((view (lambda (w)
                     (tuned-gblame--view w (and (eq w window) new-start))))
             (source-view (funcall view source-window))
             (blame-view (funcall view blame-window)))
        (with-current-buffer blame
          (when-let* ((leader (tuned-gblame--leader
                               tuned-gblame--seen source-view blame-view
                               (if (eq (window-buffer (selected-window)) blame)
                                   'blame
                                 'source))))
            (let ((leading (if (eq leader 'source) source-view blame-view)))
              (tuned-gblame--follow
               (if (eq leader 'source) blame-window source-window)
               leading)
              ;; The source has new lines at the top: level it again.
              (when (eq leader 'blame)
                (tuned-gblame--level source-window blame-window
                                     (window-start source-window)))
              (when tuned-gblame--highlight
                (save-excursion
                  (goto-char (point-min))
                  (forward-line (1- (nth 2 leading)))
                  (move-overlay tuned-gblame--highlight
                                (line-beginning-position)
                                (line-end-position)))))
            (setq tuned-gblame--seen
                  (cons (funcall view source-window)
                        (funcall view blame-window))))
          (tuned-gblame--level-rows source-window blame-window))))))

(defun tuned-gblame--refresh ()
  "Redraw this source buffer's GBlame window, if it is open."
  (when (and (buffer-live-p tuned-gblame--buffer)
             tuned-gblame--root
             tuned-gblame--file)
    (tuned-gblame--fill tuned-gblame--buffer
                           tuned-gblame--root tuned-gblame--file)
    (when-let* ((window (get-buffer-window (current-buffer) t)))
      (tuned-gblame--sync window))))

(defun tuned-gblame--cleanup ()
  "Forget this GBlame buffer in its source buffer."
  (when (buffer-live-p tuned-gblame--source)
    (with-current-buffer tuned-gblame--source
      (setq tuned-gblame--buffer nil)
      (when (timerp tuned-gblame--timer)
        (cancel-timer tuned-gblame--timer)
        (setq tuned-gblame--timer nil))
      (remove-hook 'post-command-hook #'tuned-gblame--sync t)
      (remove-hook 'window-scroll-functions #'tuned-gblame--sync t)
      (remove-hook 'after-save-hook #'tuned-gblame--refresh t)
      (remove-hook 'after-revert-hook #'tuned-gblame--refresh t)
      (remove-hook 'after-change-functions #'tuned-gblame--after-change t)
      (remove-hook 'pre-redisplay-functions #'tuned-gblame--pre-redisplay t)
      (remove-hook 'kill-buffer-hook #'tuned-gblame--close t))))

(defun tuned-gblame--close ()
  "Close this source buffer's GBlame window.
Return non-nil when a GBlame buffer was open."
  (when (buffer-live-p tuned-gblame--buffer)
    (let ((window (get-buffer-window tuned-gblame--buffer t)))
      (when (window-live-p window)
        (delete-window window)))
    (kill-buffer tuned-gblame--buffer)
    t))

(defun tuned-gblame-quit ()
  "Close the GBlame window."
  (interactive)
  (let ((source tuned-gblame--source))
    (if (buffer-live-p source)
        (with-current-buffer source
          (tuned-gblame--close))
      (when-let* ((window (get-buffer-window (current-buffer) t)))
        (delete-window window))
      (kill-buffer (current-buffer)))))

(defun tuned-gblame-refresh ()
  "Re-run git blame for the current GBlame window."
  (interactive)
  (let ((source tuned-gblame--source))
    (unless (buffer-live-p source)
      (user-error "The source buffer is gone"))
    (with-current-buffer source
      (tuned-gblame--refresh))))

(defun tuned-gblame-show-commit ()
  "Show the commit that last touched the line at point."
  (interactive)
  (let ((hash (get-text-property (line-beginning-position)
                                 'tuned-gblame-hash)))
    (cond
     ((null hash) (user-error "No blame information on this line"))
     ((string-match-p "\\`0+\\'" hash)
      (user-error "This line is not committed yet"))
     ((fboundp 'tuned-git-show-commit)
      (let ((default-directory (or tuned-gblame--root default-directory)))
        (tuned-git-show-commit hash)))
     (t (message "Commit %s" hash)))))

(defun tuned-gblame ()
  "Toggle a git blame window on the left of the current file.
Each line shows the abbreviated commit, author and date, aligned with
the file; scrolling or moving in either window moves the other.  It is an
ordinary split, so `C-w C-w' focuses it and `:only'/`C-w c' close it.
`git blame' runs in the background: the window opens at once with a
loader at the left of its mode line, and saving refreshes it without
blocking.
`RET' shows the commit at point, `g' refreshes, `q' closes the window."
  (interactive)
  (unless buffer-file-name
    (user-error "This buffer is not visiting a file"))
  (if (and (buffer-live-p tuned-gblame--buffer)
           (get-buffer-window tuned-gblame--buffer t))
      (progn
        (tuned-gblame--close)
        (message "GBlame closed"))
    ;; The buffer may survive a window closed with :only, C-w c or :q.
    ;; Drop it before opening a fresh one.
    (tuned-gblame--close)
    (let* ((source (current-buffer))
           (file (file-truename buffer-file-name))
           (root (locate-dominating-file file ".git")))
      (unless root
        (user-error "Not inside a Git repository"))
      (setq root (file-name-as-directory (expand-file-name root)))
      (let ((blame (get-buffer-create
                    (format "*GBlame: %s*" (file-name-nondirectory file)))))
        (with-current-buffer blame
          (tuned-gblame-mode)
          (setq tuned-gblame--source source
                tuned-gblame--root root
                tuned-gblame--file file)
          (add-hook 'post-command-hook #'tuned-gblame--sync nil t)
          (add-hook 'window-scroll-functions #'tuned-gblame--sync nil t)
          (add-hook 'pre-redisplay-functions #'tuned-gblame--pre-redisplay nil t)
          (add-hook 'kill-buffer-hook #'tuned-gblame--cleanup nil t)
          (add-hook 'kill-buffer-hook #'tuned-gblame--teardown nil t))
        (tuned-gblame--fill blame root file)
        (with-current-buffer source
          (setq tuned-gblame--root root
                tuned-gblame--file file
                tuned-gblame--buffer blame)
          (add-hook 'post-command-hook #'tuned-gblame--sync nil t)
          (add-hook 'window-scroll-functions #'tuned-gblame--sync nil t)
          (add-hook 'after-save-hook #'tuned-gblame--refresh nil t)
          (add-hook 'after-revert-hook #'tuned-gblame--refresh nil t)
          (add-hook 'after-change-functions #'tuned-gblame--after-change nil t)
          (add-hook 'pre-redisplay-functions #'tuned-gblame--pre-redisplay nil t)
          (add-hook 'kill-buffer-hook #'tuned-gblame--close nil t))
        (display-buffer blame
                        '((display-buffer-in-direction)
                          (direction . left)
                          (window-width . 44)))
        (with-current-buffer source
          (tuned-gblame--sync (get-buffer-window source t)))))))

(defvar-keymap tuned-gblame-mode-map
  :doc "Keymap for `tuned-gblame-mode'."
  :parent special-mode-map
  "RET" #'tuned-gblame-show-commit
  "<return>" #'tuned-gblame-show-commit
  "g" #'tuned-gblame-refresh
  "q" #'tuned-gblame-quit)

(define-derived-mode tuned-gblame-mode special-mode "GBlame"
  "Major mode for `tuned-gblame' buffers."
  (setq-local truncate-lines t)
  ;; The row heights copied from the source already hold its spacing.
  (setq-local line-spacing 0)
  ;; The blame window is narrow: keep the loader at the left edge of the
  ;; mode line, where it is not truncated.
  (tuned-spinner-mode-line-install))
(tuned-help-bind tuned-gblame-mode-map)

(tuned-help-define-menu tuned-gblame-mode
  ("Move"
   ("<" "Go to the beginning" beginning-of-buffer)
   (">" "Go to the end" end-of-buffer))
  ("View"
   ("g" "Refresh the blame" tuned-gblame-refresh)))

;; Evil's normal state would otherwise take RET, g and q first.
(require 'evil nil t) ; evil-define-key* below is a function, safe in compiled code
(with-eval-after-load 'evil
  (evil-define-key* 'normal tuned-gblame-mode-map
    (kbd "RET") #'tuned-gblame-show-commit
    (kbd "<return>") #'tuned-gblame-show-commit
    "g" #'tuned-gblame-refresh
    "q" #'tuned-gblame-quit)
  ;; Same command as vim-fugitive's :Gblame
  (evil-ex-define-cmd "Gblame" #'tuned-gblame))

;; ============================================================
;; Vim-fugitive style commands
;; ============================================================
;; The G* names match vim-fugitive's :Gwrite and :Gcommit, which are also
;; available as Ex commands.  Both act on the current file's directory, so
;; they work from any buffer that visits a tracked file.  They queue their
;; git commands on the repository, the same queue the status buffer uses
;; for staging, push and pull, so the two never race over `.git/index.lock'
;; and a Gwrite before a Gcommit always runs first.
(defun tuned-git-commands--file-directory ()
  "Return the current file's directory, or `default-directory'."
  (if buffer-file-name
      (file-name-directory (expand-file-name buffer-file-name))
    default-directory))

(defun tuned-git-commands--run (args action)
  "Queue git ARGS on the current file's repository, message ACTION on success.
The job joins the same queue as the status buffer's staging, push and
pull, so a Gwrite cannot collide with a running pull over
`.git/index.lock', and a Gwrite followed by a Gcommit runs in that
order.  A pre-commit hook that takes seconds no longer blocks Emacs.
The job is unowned: closing the file buffer must not kill a commit
halfway through its hooks.  When it finishes, the queue's drain
refreshes the repository's status buffer, if one exists, without
showing it."
  (let* ((dir (tuned-git-commands--file-directory))
         (root (or (locate-dominating-file dir ".git")
                   (file-name-as-directory (expand-file-name dir)))))
    (tuned-git-core-write
     (list :root root
           :attempts (list args)
           :action action))))

(defun Gwrite ()
  "Stage the current file, like vim-fugitive's :Gwrite."
  (interactive)
  (unless buffer-file-name
    (user-error "This buffer is not visiting a file"))
  (let ((file (expand-file-name buffer-file-name)))
    (tuned-git-commands--run (list "add" "--" file)
                          (format "Staged %s" (file-name-nondirectory file)))))

(defun Gcommit ()
  "Commit the current file, like vim-fugitive's :Gcommit."
  (interactive)
  (unless buffer-file-name
    (user-error "This buffer is not visiting a file"))
  (let ((name (file-name-nondirectory buffer-file-name)))
    (tuned-git-commands--run (list "commit" "-m" (format "Update %s" name))
                          (format "Committed %s" name))))

;; Gstatus is the one command here that opens the status view.  Its autoload
;; keeps this file usable without loading the status buffer's rendering code.
(autoload 'tuned-git-status "tuned-git-status" nil t)
(defalias 'Gstatus 'tuned-git-status)

(with-eval-after-load 'evil
  (evil-ex-define-cmd "Gstatus" #'Gstatus)
  (evil-ex-define-cmd "Gwrite" #'Gwrite)
  (evil-ex-define-cmd "Gcommit" #'Gcommit))

(provide 'tuned-git-commands)
;;; tuned-git-commands.el ends here
