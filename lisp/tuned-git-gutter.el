;;; tuned-git-gutter.el --- Git change signs beside the text, without a diff process -*- lexical-binding: t; -*-

;; Author: Xueliang Zhong
;; Version: 0.1.0
;; Package-Requires: ((emacs "30.1") (tuned-async "0.1.0"))
;; Keywords: tools, vc

;;; Commentary:
;; Signs for the lines that differ from the Git index: added, changed, and
;; where lines were deleted.
;;
;; Where the time goes, and what is done about it:
;;
;; - Opening a file runs nothing.  The buffer is noted, and an idle timer
;;   looks at it after the file is on the screen.
;; - git runs once per file and index version, asynchronously, to print the
;;   index blob (`cat-file --filters', so line endings are the work tree's).
;;   It is run again only when the index file has changed.
;; - The diff is done here, so an edit or a save costs no process.  The equal
;;   head and tail are skipped by comparing the two buffers in C; only the
;;   lines between them are split and compared, by Myers' greedy algorithm.
;;   Past `tuned-git-gutter-max-changes' changed lines the middle is shown as
;;   one change.
;; - Overlays are reused: an update moves the ones it has.
;;
;; lean/Tuned/GitGutter.lean models the diff, the hunks, the signs and the
;; stamp rule, and proves them; the tests compare this file with that model.
;;
;; A graphic frame draws the signs in the left fringe, a terminal in a
;; one-column left margin.

;;; Code:

(require 'cl-lib)

(declare-function tuned-async-start "tuned-async")
(declare-function tuned-async-own "tuned-async")
(declare-function tuned-async-slot "tuned-async")
(declare-function tuned-async-on-exit "tuned-async")
(declare-function tuned-async-exit-code "tuned-async")
(declare-function tuned-async-output "tuned-async")
(declare-function tuned-git-core-git-command "tuned-git-core")

(defgroup tuned-git-gutter nil
  "Git change signs beside the text."
  :group 'tools
  :prefix "tuned-git-gutter-")

(defcustom tuned-git-gutter-idle-delay 0.1
  "Idle seconds before the signs of a slow buffer follow an edit.
A buffer is slow when its last update took more than
`tuned-git-gutter-fast-cost'; the others wait `tuned-git-gutter-fast-delay'."
  :type 'number)

(defcustom tuned-git-gutter-fast-delay 0.01
  "Idle seconds before the signs of a quick buffer follow an edit or a visit."
  :type 'number)

(defcustom tuned-git-gutter-fast-cost 0.002
  "An update longer than this many seconds makes its buffer a slow one.
The next update of a slow buffer waits `tuned-git-gutter-idle-delay', so
that it does not sit between two keystrokes."
  :type 'number)

(defcustom tuned-git-gutter-max-size (* 4 1024 1024)
  "Buffers longer than this many characters get no signs."
  :type 'integer)

(defcustom tuned-git-gutter-max-changes 400
  "Changed lines the diff looks for before it gives up.
The text between the equal head and tail is then one change.  The search
takes time in the square of this number."
  :type 'integer)

(defcustom tuned-git-gutter-max-signs 3000
  "The most lines that get a sign in one buffer."
  :type 'integer)

(defface tuned-git-gutter-add '((t :inherit success))
  "Sign of an added line.")
(defface tuned-git-gutter-change '((t :inherit warning))
  "Sign of a changed line.")
(defface tuned-git-gutter-delete '((t :inherit error))
  "Sign of deleted lines.")

(when (fboundp 'define-fringe-bitmap)
  (define-fringe-bitmap 'tuned-git-gutter-bar (make-vector 40 #b00111100) nil 8 'center)
  (define-fringe-bitmap 'tuned-git-gutter-gone [#x80 #xc0 #xe0 #xf0 #xf0 #xe0 #xc0 #x80]
    nil 8 'top))

;;; State

;; All of it is permanent: a revert may run the major mode again, and the
;; overlays must not be left behind without their list.
(defvar-local tuned-git-gutter--index nil
  "The index file of this buffer's repository, or nil if not found yet.")
(defvar-local tuned-git-gutter--base nil
  "A hidden buffer with the index blob, or nil if there is nothing to diff.")
(defvar-local tuned-git-gutter--stamp nil
  "The index stamp the current base was asked for under, or nil.")
(defvar-local tuned-git-gutter--asked nil
  "The index stamp of the request in flight, or nil.")
(defvar-local tuned-git-gutter--overlays nil
  "The sign overlays, top to bottom.")
(defvar-local tuned-git-gutter--file nil
  "The file the state above belongs to.")
(defvar-local tuned-git-gutter--cost nil
  "Seconds the last update of this buffer took, or nil before the first.")
(dolist (symbol '(tuned-git-gutter--cost
                  tuned-git-gutter--index tuned-git-gutter--base
                  tuned-git-gutter--stamp tuned-git-gutter--asked
                  tuned-git-gutter--overlays tuned-git-gutter--file))
  (put symbol 'permanent-local t))

(defvar tuned-git-gutter--pending nil
  "Buffers the idle timer has to look at.")
(defvar tuned-git-gutter--timer nil
  "The idle timer of `tuned-git-gutter--pending', while one is armed.")
(defvar tuned-git-gutter--armed nil
  "The idle delay `tuned-git-gutter--timer' was armed with.")

;;; The diff

(defun tuned-git-gutter--myers (a b cap)
  "Return the edits from line vector A to line vector B, or nil past CAP edits.
Equal lines are `eq' in A and B.  An edit is a cons (X . Y): a deletion of
A's line X before B's line Y, or, with Y stored as `lognot', an insertion of
B's line Y before A's line X.  The list is in order; t stands for no edits."
  (let* ((n (length a))
         (m (length b))
         (max (min cap (+ n m)))
         (off (1+ max))
         (xs (make-vector (+ 3 (* 2 max)) nil))
         (paths (make-vector (+ 3 (* 2 max)) nil))
         (found nil)
         (d 0))
    ;; The path of no edits.
    (let ((x 0))
      (while (and (< x n) (< x m) (eq (aref a x) (aref b x))) (setq x (1+ x)))
      (aset xs off x)
      (when (and (= x n) (= x m)) (setq found t)))
    (while (and (not found) (< d max))
      (setq d (1+ d))
      (let ((k (- d)))
        (while (and (not found) (<= k d))
          (let* ((i (+ off k))
                 ;; An insertion comes from diagonal k+1, a deletion from k-1.
                 (up (and (< k d) (aref xs (1+ i))))
                 (left (and (> k (- d)) (aref xs (1- i))))
                 (ins (and up (< (- up k 1) m) up))
                 (del (and left (< left n) (1+ left)))
                 (x (cond ((and ins del) (if (< ins del) del ins))
                          (t (or ins del)))))
            (if (null x)
                (aset xs i nil)
              (let ((path (if (eql x ins)
                              (cons (cons x (lognot (- x k 1))) (aref paths (1+ i)))
                            (cons (cons (1- x) (- x k)) (aref paths (1- i)))))
                    (y (- x k)))
                (while (and (< x n) (< y m) (eq (aref a x) (aref b y)))
                  (setq x (1+ x) y (1+ y)))
                (aset xs i x)
                (aset paths i path)
                (when (and (= x n) (= y m))
                  (setq found (nreverse (copy-sequence path)))))))
          (setq k (+ k 2)))))
    found))

(defun tuned-git-gutter--hunks (a b cap)
  "Return the hunks that turn line vector A into line vector B.
A hunk is a list (OLD-START OLD-LENGTH NEW-START NEW-LENGTH), lines counted
from 0.  Past CAP edits the answer is one hunk for everything."
  (let ((edits (and (<= (abs (- (length a) (length b))) cap)
                    (tuned-git-gutter--myers a b cap))))
    (cond
     ((eq edits t) nil)
     ((null edits)
      (and (or (> (length a) 0) (> (length b) 0))
           (list (list 0 (length a) 0 (length b)))))
     (t
      (let (hunks hunk)
        (dolist (edit edits)
          (let* ((insert (< (cdr edit) 0))
                 (x (car edit))
                 (y (if insert (lognot (cdr edit)) (cdr edit))))
            (unless (and hunk
                         (= x (+ (nth 0 hunk) (nth 1 hunk)))
                         (= y (+ (nth 2 hunk) (nth 3 hunk))))
              (when hunk (push hunk hunks))
              (setq hunk (list x 0 y 0)))
            (if insert
                (cl-incf (nth 3 hunk))
              (cl-incf (nth 1 hunk)))))
        (nreverse (cons hunk hunks)))))))

(defun tuned-git-gutter--lines (beg end table)
  "Return the lines between BEG and END as a vector of numbers.
A line keeps its newline.  Equal lines get equal numbers from TABLE."
  (let (lines)
    (save-excursion
      (goto-char beg)
      (while (< (point) end)
        (let ((from (point)))
          (search-forward "\n" end 'move)
          (let ((line (buffer-substring-no-properties from (point))))
            (push (or (gethash line table)
                      (puthash line (hash-table-count table) table))
                  lines)))))
    (vconcat (nreverse lines))))

(defun tuned-git-gutter--same (a a-end b b-end length)
  "Non-nil if the LENGTH characters before A-END in A and B-END in B are equal."
  (eql 0 (compare-buffer-substrings a (- a-end length) a-end
                                    b (- b-end length) b-end)))

(defun tuned-git-gutter--common-tail (a a-end b b-end limit)
  "Return how many characters before A-END in A and B-END in B are equal.
No more than LIMIT.  The comparison goes backward in blocks, so the time is
in the length of the answer, not of the buffers."
  (let ((length 0)
        (step 64))
    (while (and (> step 0) (< length limit))
      (let ((take (min step (- limit length))))
        (if (tuned-git-gutter--same a (- a-end length) b (- b-end length) take)
            (setq length (+ length take)
                  step (* 2 step))
          (setq step (/ take 2)))))
    length))

(defun tuned-git-gutter--line-start-p (buffer position start)
  "Non-nil if POSITION in BUFFER begins a line or is START."
  (or (= position start)
      (with-current-buffer buffer (eq (char-before position) ?\n))))

(defun tuned-git-gutter--diff (base current cap)
  "Return the hunks that turn the text of BASE into the text of CURRENT.
Both buffers are taken whole.  See `tuned-git-gutter--hunks' for a hunk and
CAP."
  (with-current-buffer current
    (save-excursion
      (save-restriction
        (widen)
        (let* ((case-fold-search nil)
               ;; One collection costs more than a diff: the line strings of
               ;; a big middle would cause many.
               (gc-cons-threshold (max gc-cons-threshold (* 64 1024 1024)))
               (a-max (with-current-buffer base (1+ (buffer-size))))
               (b-max (1+ (buffer-size)))
               (first (compare-buffer-substrings base 1 a-max current 1 b-max)))
          (unless (eql first 0)
            ;; The head: the equal characters, back to the start of a line.
            (goto-char (abs first))
            (let* ((head (progn (forward-line 0) (point)))
                   (before (count-lines 1 head))
                   (limit (- (min a-max b-max) head))
                   (tail (tuned-git-gutter--common-tail
                          base a-max current b-max limit)))
              ;; The tail must begin a line in both texts.
              (unless (and (tuned-git-gutter--line-start-p base (- a-max tail) head)
                           (tuned-git-gutter--line-start-p current (- b-max tail) head))
                (goto-char (- b-max tail))
                (setq tail (if (search-forward "\n" b-max t) (- b-max (point)) 0)))
              (let* ((table (make-hash-table :test #'equal))
                     (a (with-current-buffer base
                          (tuned-git-gutter--lines head (- a-max tail) table)))
                     (b (tuned-git-gutter--lines head (- b-max tail) table)))
                (mapcar (lambda (hunk)
                          (list (+ before (nth 0 hunk)) (nth 1 hunk)
                                (+ before (nth 2 hunk)) (nth 3 hunk)))
                        (tuned-git-gutter--hunks a b cap))))))))))

(defun tuned-git-gutter--signs (hunks lines &optional limit)
  "Return the signs of HUNKS in a buffer of LINES lines, top to bottom.
A sign is a cons (LINE . KIND), KIND one of `add', `change' and `delete'.
A deletion marks the line that follows it, or the last line at the end.
At most LIMIT signs, if given."
  (let ((left (or limit most-positive-fixnum))
        signs)
    (while (and hunks (> left 0))
      (pcase-let ((`(,_ ,old ,start ,new) (pop hunks)))
        (if (= new 0)
            (progn (push (cons (max 0 (min start (1- lines))) 'delete) signs)
                   (setq left (1- left)))
          (dotimes (i (min new left))
            (push (cons (+ start i) (if (= old 0) 'add 'change)) signs))
          (setq left (- left (min new left))))))
    (nreverse signs)))

;;; Drawing

(defun tuned-git-gutter--string (kind)
  "Return the string that draws a sign of KIND on this display."
  (let ((face (pcase kind
                ('add 'tuned-git-gutter-add)
                ('change 'tuned-git-gutter-change)
                (_ 'tuned-git-gutter-delete))))
    (propertize
     "x" 'display
     (if (display-graphic-p)
         `(left-fringe ,(if (eq kind 'delete)
                            'tuned-git-gutter-gone
                          'tuned-git-gutter-bar)
                       ,face)
       `((margin left-margin)
         ,(propertize (cond ((eq kind 'delete) "_")
                            ((char-displayable-p ?▎) "▎")
                            (t "|"))
                      'face face))))))

(defun tuned-git-gutter--draw (signs)
  "Make the overlays of this buffer show SIGNS, reusing the ones there are."
  (let ((old tuned-git-gutter--overlays)
        (strings nil)
        (line 0)
        new)
    (save-excursion
      (save-restriction
        (widen)
        (goto-char (point-min))
        (dolist (sign signs)
          (forward-line (- (car sign) line))
          (setq line (car sign))
          (let* ((kind (cdr sign))
                 (end (min (point-max) (1+ (point))))
                 (string (or (alist-get kind strings)
                             (setf (alist-get kind strings)
                                   (tuned-git-gutter--string kind))))
                 (overlay (pop old)))
            (if overlay
                (unless (and (= (overlay-start overlay) (point))
                             (= (overlay-end overlay) end))
                  (move-overlay overlay (point) end))
              (setq overlay (make-overlay (point) end))
              (overlay-put overlay 'tuned-git-gutter t))
            (unless (eq (overlay-get overlay 'tuned-git-gutter-kind) kind)
              (overlay-put overlay 'tuned-git-gutter-kind kind)
              (overlay-put overlay 'before-string string))
            (push overlay new)))))
    (mapc #'delete-overlay old)
    (setq tuned-git-gutter--overlays (nreverse new))))

(defun tuned-git-gutter--margin ()
  "Give this buffer a left margin for the signs where there is no fringe."
  (unless (or (display-graphic-p) (> (or left-margin-width 0) 0))
    (setq left-margin-width 1)
    (dolist (window (get-buffer-window-list nil nil t))
      (set-window-margins window 1 (cdr (window-margins window))))))

(defun tuned-git-gutter-update ()
  "Diff this buffer against its base now and draw the signs.
How long it takes decides how soon the next one follows an edit."
  (let ((start (float-time)))
    (tuned-git-gutter--refresh)
    (setq tuned-git-gutter--cost (- (float-time) start))))

(defun tuned-git-gutter--refresh ()
  "Do the work of `tuned-git-gutter-update'."
  (if (and tuned-git-gutter--base
           (<= (buffer-size) tuned-git-gutter-max-size))
      (let ((hunks (tuned-git-gutter--diff tuned-git-gutter--base
                                           (current-buffer)
                                           tuned-git-gutter-max-changes)))
        (tuned-git-gutter--draw
         (and hunks
              (tuned-git-gutter--signs
               hunks
               (save-restriction
                 (widen)
                 (count-lines (point-min) (point-max)))
               tuned-git-gutter-max-signs))))
    (tuned-git-gutter--draw nil)))

;;; The base

(defun tuned-git-gutter--find-index (file)
  "Return the index file of the repository that holds FILE, or nil."
  (when-let* ((root (locate-dominating-file file ".git")))
    (let ((dot (expand-file-name ".git" root)))
      (if (file-directory-p dot)
          (expand-file-name "index" dot)
        ;; A linked work tree or a submodule: ".git" names the directory.
        (with-temp-buffer
          (insert-file-contents dot nil 0 4096)
          (when (looking-at "gitdir: \\(.*\\)")
            (expand-file-name
             "index" (expand-file-name (string-trim-right (match-string 1))
                                       root))))))))

(defun tuned-git-gutter--index-stamp (index)
  "Return what tells one version of the INDEX file from the next."
  (if-let* ((attributes (file-attributes index)))
      (list (file-attribute-modification-time attributes)
            (file-attribute-size attributes)
            (file-attribute-inode-number attributes))
    'none))

(defun tuned-git-gutter--drop-base ()
  "Forget the base of this buffer."
  (when (buffer-live-p tuned-git-gutter--base)
    (kill-buffer tuned-git-gutter--base))
  (setq tuned-git-gutter--base nil))

(defun tuned-git-gutter--receive (stamp output code)
  "Take the reply of the request made under STAMP: OUTPUT and exit CODE."
  ;; The stamp of the request, not of now: a change of the index since then
  ;; must still be seen.
  (setq tuned-git-gutter--stamp stamp
        tuned-git-gutter--asked nil)
  (if (not (eql code 0))
      ;; Untracked, ignored or unmerged: nothing to compare with.
      (tuned-git-gutter--drop-base)
    (let ((text (decode-coding-string (string-to-unibyte output)
                                      (or buffer-file-coding-system 'utf-8))))
      (unless (buffer-live-p tuned-git-gutter--base)
        (setq tuned-git-gutter--base
              (generate-new-buffer " *tuned-git-gutter-base*" t))
        (with-current-buffer tuned-git-gutter--base
          (buffer-disable-undo)))
      (with-current-buffer tuned-git-gutter--base
        (erase-buffer)
        (insert text)))
    (tuned-git-gutter--margin)
    (add-hook 'after-change-functions #'tuned-git-gutter--changed nil t)
    (add-hook 'kill-buffer-hook #'tuned-git-gutter--drop-base nil t))
  (tuned-git-gutter-update))

(defun tuned-git-gutter--request (stamp)
  "Ask git for the index blob of this buffer's file, filed under STAMP."
  (require 'tuned-async)
  (require 'tuned-git-core)
  (let* ((buffer (current-buffer))
         (process (tuned-async-start
                   (tuned-git-core-git-command
                    (list "cat-file" "--filters"
                          (concat ":./" (file-name-nondirectory
                                         tuned-git-gutter--file))))
                   :directory (file-name-directory tuned-git-gutter--file)
                   :name "tuned-git-gutter"
                   :coding 'binary)))
    (setq tuned-git-gutter--asked stamp)
    (tuned-async-own process buffer)
    (tuned-async-slot process 'tuned-git-gutter)
    (tuned-async-on-exit
     process
     (lambda (p)
       (when (buffer-live-p buffer)
         (with-current-buffer buffer
           (when (equal stamp tuned-git-gutter--asked)
             (tuned-git-gutter--receive stamp (tuned-async-output p)
                                        (tuned-async-exit-code p)))))))))

(defun tuned-git-gutter--reset ()
  "Forget everything about this buffer and remove its signs."
  (remove-hook 'after-change-functions #'tuned-git-gutter--changed t)
  (mapc #'delete-overlay tuned-git-gutter--overlays)
  (tuned-git-gutter--drop-base)
  (setq tuned-git-gutter--overlays nil
        tuned-git-gutter--cost nil
        tuned-git-gutter--index nil
        tuned-git-gutter--stamp nil
        tuned-git-gutter--asked nil
        tuned-git-gutter--file nil))

(defun tuned-git-gutter--check ()
  "Ask for a new base if this buffer's index has changed."
  (let ((file (and buffer-file-name
                   (not (buffer-base-buffer))
                   (not (file-remote-p buffer-file-name))
                   (file-truename buffer-file-name))))
    (unless (equal file tuned-git-gutter--file)
      (tuned-git-gutter--reset)
      (setq tuned-git-gutter--file file))
    (when (and file
               (<= (buffer-size) tuned-git-gutter-max-size)
               (or tuned-git-gutter--index
                   (setq tuned-git-gutter--index
                         (tuned-git-gutter--find-index file)))
               (file-directory-p (file-name-directory file)))
      (let ((stamp (tuned-git-gutter--index-stamp tuned-git-gutter--index)))
        (unless (or (equal stamp tuned-git-gutter--stamp)
                    (equal stamp tuned-git-gutter--asked))
          (tuned-git-gutter--request stamp))))))

;;; When to look

(defun tuned-git-gutter--run ()
  "Look at the pending buffers."
  (setq tuned-git-gutter--timer nil
        tuned-git-gutter--armed nil)
  (let ((buffers tuned-git-gutter--pending))
    (setq tuned-git-gutter--pending nil)
    (dolist (buffer buffers)
      (when (buffer-live-p buffer)
        (with-current-buffer buffer
          (with-demoted-errors "tuned-git-gutter: %S"
            (tuned-git-gutter--check)
            (when tuned-git-gutter--base
              (tuned-git-gutter-update))))))))

(defun tuned-git-gutter--delay (buffer)
  "Return the idle seconds to wait before looking at BUFFER."
  (let ((cost (buffer-local-value 'tuned-git-gutter--cost buffer)))
    (if (and cost (> cost tuned-git-gutter-fast-cost))
        tuned-git-gutter-idle-delay
      (min tuned-git-gutter-fast-delay tuned-git-gutter-idle-delay))))

(defun tuned-git-gutter--schedule (&optional buffer)
  "Have the idle timer look at BUFFER, default the current one.
The timer waits as long as the slowest pending buffer asks.  See
`the_timer_is_exact' in lean/Tuned/GitGutter.lean."
  (let* ((buffer (or buffer (current-buffer)))
         (delay (tuned-git-gutter--delay buffer)))
    (unless (memq buffer tuned-git-gutter--pending)
      (push buffer tuned-git-gutter--pending))
    (unless (and tuned-git-gutter--timer
                 (<= delay tuned-git-gutter--armed))
      (when tuned-git-gutter--timer
        (cancel-timer tuned-git-gutter--timer))
      ;; Counted from now even when Emacs has been idle for a while, as when
      ;; a process or a client opens or changes a buffer.
      (setq tuned-git-gutter--armed delay
            tuned-git-gutter--timer
            (run-with-idle-timer (time-add (or (current-idle-time) 0) delay)
                                 nil #'tuned-git-gutter--run)))))

(defun tuned-git-gutter--changed (&rest _)
  "Note an edit of this buffer."
  (tuned-git-gutter--schedule))
(put 'tuned-git-gutter--changed 'permanent-local-hook t)
(put 'tuned-git-gutter--drop-base 'permanent-local-hook t)

(defun tuned-git-gutter--rehook ()
  "Set the edit hook of this buffer again, after a change of major mode.
The mode change keeps the hook, as it is permanent, but Emacs may go on
running the value it had before until Lisp next reads or sets the
variable: on Linux, edits after the change were then not seen."
  (when (buffer-live-p tuned-git-gutter--base)
    (remove-hook 'after-change-functions #'tuned-git-gutter--changed t)
    (add-hook 'after-change-functions #'tuned-git-gutter--changed nil t)))

(defun tuned-git-gutter--visit ()
  "Note a buffer that visits a file."
  (when buffer-file-name
    (tuned-git-gutter--schedule)))

(defun tuned-git-gutter--refresh-shown (&rest _)
  "Note every buffer on the screen: its repository may have changed."
  (walk-windows
   (lambda (window)
     (let ((buffer (window-buffer window)))
       (when (buffer-local-value 'buffer-file-name buffer)
         (tuned-git-gutter--schedule buffer))))
   'no-minibuffer t))

(defun tuned-git-gutter--focus ()
  "Look again when a frame gets the focus: git may have run elsewhere."
  (when (cl-some (lambda (frame) (eq (frame-focus-state frame) t)) (frame-list))
    (tuned-git-gutter--refresh-shown)))

(defconst tuned-git-gutter--hooks
  '((find-file-hook . tuned-git-gutter--visit)
    (after-save-hook . tuned-git-gutter--visit)
    (after-revert-hook . tuned-git-gutter--visit)
    (after-change-major-mode-hook . tuned-git-gutter--rehook)
    (after-set-visited-file-name-hook . tuned-git-gutter--visit)
    (window-buffer-change-functions . tuned-git-gutter--refresh-shown)
    (magit-post-refresh-hook . tuned-git-gutter--refresh-shown))
  "The global hooks of `tuned-git-gutter-mode'.")

;;;###autoload
(define-minor-mode tuned-git-gutter-mode
  "Show beside the text which lines differ from the Git index."
  :global t
  (cond
   (tuned-git-gutter-mode
    (pcase-dolist (`(,hook . ,function) tuned-git-gutter--hooks)
      (add-hook hook function))
    (add-function :after after-focus-change-function #'tuned-git-gutter--focus)
    ;; The status view and :Gwrite refresh after their writes.
    (advice-add 'tuned-git-core-refresh :after #'tuned-git-gutter--refresh-shown)
    (dolist (buffer (buffer-list))
      (when (buffer-local-value 'buffer-file-name buffer)
        (tuned-git-gutter--schedule buffer))))
   (t
    (pcase-dolist (`(,hook . ,function) tuned-git-gutter--hooks)
      (remove-hook hook function))
    (remove-function after-focus-change-function #'tuned-git-gutter--focus)
    (advice-remove 'tuned-git-core-refresh #'tuned-git-gutter--refresh-shown)
    (when tuned-git-gutter--timer
      (cancel-timer tuned-git-gutter--timer))
    (setq tuned-git-gutter--timer nil
          tuned-git-gutter--armed nil
          tuned-git-gutter--pending nil)
    (dolist (buffer (buffer-list))
      ;; A reset kills the hidden base buffer, which is in the same list.
      (when (and (buffer-live-p buffer)
                 (buffer-local-value 'tuned-git-gutter--file buffer))
        (with-current-buffer buffer
          (tuned-git-gutter--reset)))))))

;;; Moving between changes

(defun tuned-git-gutter--starts ()
  "Return the position where each change begins, top to bottom.
A sign continues the change of the sign before it when their lines are
adjacent and neither marks a deletion: a deletion is one sign, and two
other changes have an unchanged line between them.  See
lean/Tuned/GitLanding.lean."
  (let (starts last)
    (dolist (overlay tuned-git-gutter--overlays)
      (unless (and last
                   (not (eq (overlay-get overlay 'tuned-git-gutter-kind) 'delete))
                   (not (eq (overlay-get last 'tuned-git-gutter-kind) 'delete))
                   (= (overlay-start overlay)
                      (save-excursion (goto-char (overlay-start last))
                                      (line-beginning-position 2))))
        (push (overlay-start overlay) starts))
      (setq last overlay))
    (nreverse starts)))

;;;###autoload
(defun tuned-git-gutter-next-hunk ()
  "Go to the next change."
  (interactive)
  (goto-char (or (cl-find-if (lambda (start) (> start (point)))
                             (tuned-git-gutter--starts))
                 (user-error "No further change"))))

;;;###autoload
(defun tuned-git-gutter-previous-hunk ()
  "Go to the previous change."
  (interactive)
  (goto-char (or (cl-find-if (lambda (start) (< start (line-beginning-position)))
                             (reverse (tuned-git-gutter--starts)))
                 (user-error "No earlier change"))))

(provide 'tuned-git-gutter)
;;; tuned-git-gutter.el ends here
