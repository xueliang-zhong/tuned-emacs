;;; tuned-tel-lens.el --- what Lean sees at the cursor in tel -*- lexical-binding: t; -*-

;; Author: Xueliang Zhong
;; Version: 0.1.0
;; Package-Requires: ((emacs "30.1"))
;; Keywords: lisp, languages

;;; Commentary:

;; F8 in an Emacs Lisp buffer with tel forms opens a window on the right
;; that follows the cursor and shows what Lean sees there: the goals before
;; and after the tactic, the errors, and the statement of the declaration.
;; F8 again, or q in that window, closes it.
;;
;; It uses the same table as `tuned-lean-lens': the buffer is handed to
;; `tel emit', the generated Lean is elaborated by
;; `scripts/tuned-lean-lens-export.lean', and the places in the table are
;; mapped back through the line origins that `tel generate' records.  There
;; is no language server, and reading a file does not evaluate it in Emacs:
;; tel only reads its forms.  Lean does elaborate the generated file when
;; its proof is checked.
;;
;; The choices made here are modelled and proved in this file.

;;; Code:

(eval-when-compile (require 'tuned-tel))

(require 'cl-lib)
(require 'json)
(require 'seq)
(require 'subr-x)
(require 'tuned-async)
(require 'tuned-help)
(require 'tuned-lean-lens)
(require 'tuned-tel-mode)

(declare-function evil-define-key* "evil-core")
(declare-function evil-set-initial-state "evil-core")

(defcustom tuned-tel-lens-timeout 300
  "Seconds before Lean is stopped while reading a tel file."
  :type 'number
  :group 'tuned-tel-mode)

(defconst tuned-tel-lens--script
  (expand-file-name
   "../scripts/tuned-tel-lens-export.el"
   (file-name-directory (or load-file-name buffer-file-name
                            (locate-library "tuned-tel-lens"))))
  "The Emacs program that writes the Lean and the line map.")

(defconst tuned-tel-lens--lean-script
  (expand-file-name "tuned-lean-lens-export.lean"
                    (file-name-directory tuned-tel-lens--script))
  "The Lean program that writes the table.")

(defconst tuned-tel-lens--buffer "*tel-lens*"
  "The buffer of the window.")

;; ============================================================
;; Places and spans, and how they compare
;; ============================================================

;; A place is (LINE . COLUMN), lines from 1 and columns in characters.  A
;; span is a list that begins (LINE1 COL1 LINE2 COL2).

(defun tuned-tel-lens--le (a b)
  "Return non-nil when the place A is not after B."
  (or (< (car a) (car b))
      (and (= (car a) (car b)) (<= (cdr a) (cdr b)))))

(tel-declare tuned-tel-lens--le
  ((a (cons int int)) (b (cons int int))) :returns bool)

(tel-theorem tel-lens-le-refl ((a (cons int int)))
  :prop (tuned-tel-lens--le a a)
  :by ((unfold tuned-tel-lens--le) (grind)))

(tel-theorem tel-lens-le-transitive
    ((a (cons int int)) (b (cons int int)) (c (cons int int)))
  :prop (implies (and (tuned-tel-lens--le a b)
                      (tuned-tel-lens--le b c))
                 :then (tuned-tel-lens--le a c))
  :by ((intro h)
       (unfold tuned-tel-lens--le :at h)
       (unfold tuned-tel-lens--le)
       (grind)))

(defun tuned-tel-lens--lt (a b)
  "Return non-nil when the place A is before B."
  (and (tuned-tel-lens--le a b) (not (equal a b))))

(tel-declare tuned-tel-lens--lt
  ((a (cons int int)) (b (cons int int))) :returns bool)

(tel-theorem tel-lens-lt-implies-le
    ((a (cons int int)) (b (cons int int)))
  :prop (implies (tuned-tel-lens--lt a b)
                 :then (tuned-tel-lens--le a b))
  :by ((intro h) (unfold tuned-tel-lens--lt :at h) (grind)))

(tel-theorem tel-lens-lt-irrefl ((a (cons int int)))
  :prop (not (tuned-tel-lens--lt a a))
  :by ((unfold tuned-tel-lens--lt) (grind)))

(tel-theorem tel-lens-le-antisym
    ((a (cons int int)) (b (cons int int)))
  :prop (implies (and (tuned-tel-lens--le a b)
                      (tuned-tel-lens--le b a))
                 :then (equal a b))
  :by ((intro h)
       (unfold tuned-tel-lens--le :at h)
       (cases a
         ((cons al ac)
          (cases b
            ((cons bl bc) (grind)))))))

;; ============================================================
;; From Lean places to places in the Elisp file
;; ============================================================

(defun tuned-tel-lens--line-origin-from (origins at)
  "Return the origin at AT in ORIGINS, or the nearest one before it."
  (when (> at 0)
    (let ((origin (nth (1- at) origins)))
      (if origin
          origin
        (tuned-tel-lens--line-origin-from origins (1- at))))))

(tel-declare tuned-tel-lens--line-origin-from
  ((origins (list (or null string))) (at nat)) :returns (or null string)
  :requires (<= at (length origins))
  :termination-by at)

(tel-theorem tel-lens-line-origin-from-zero
    ((origins (list (or null string))))
  :prop (equal (tuned-tel-lens--line-origin-from origins 0) nil)
  :by ((unfold tuned-tel-lens--line-origin-from) (grind)))

(tel-theorem tel-lens-line-origin-from-hit
    ((origin string) (rest (list (or null string))))
  :prop (equal (tuned-tel-lens--line-origin-from
                (cons origin rest) 1)
               origin)
  :by ((unfold tuned-tel-lens--line-origin-from) (simp)))

(defun tuned-tel-lens--line-origin (origins line)
  "Return the origin of LINE in ORIGINS, or the nearest one before it.
ORIGINS is a list of line descriptions as written by the export
script.  Lines with no origin are the blank and generated ones."
  (tuned-tel-lens--line-origin-from
   origins (min (max 1 line) (length origins))))

(tel-declare tuned-tel-lens--line-origin
  ((origins (list (or null string))) (line nat)) :returns (or null string))

(tel-theorem tel-lens-line-origin-empty ((line nat))
  :prop (equal (tuned-tel-lens--line-origin nil line) nil)
  :by ((unfold tuned-tel-lens--line-origin)
       (unfold tuned-tel-lens--line-origin-from)
       (simp)))

(tel-theorem tel-lens-line-origin-first
    ((origin string) (rest (list (or null string))))
  :prop (equal (tuned-tel-lens--line-origin (cons origin rest) 1)
               origin)
  :by ((unfold tuned-tel-lens--line-origin)
       (unfold tuned-tel-lens--line-origin-from)
       (simp)))

(defun tuned-tel-lens--place-of (position)
  "Return (LINE . COLUMN) of POSITION in the current buffer."
  (save-excursion
    (goto-char (min (max 1 position) (point-max)))
    (cons (line-number-at-pos)
          (- (point) (line-beginning-position)))))

(defun tuned-tel-lens--form-stop (position)
  "Return the position after the Lisp form at POSITION, or the line's end."
  (save-excursion
    (goto-char (min (max 1 position) (point-max)))
    (or (ignore-errors (scan-sexps (point) 1))
        (line-end-position))))

(defun tuned-tel-lens--exact-offset (position exact column)
  "Return POSITION shifted from EXACT to COLUMN, never before POSITION."
  (+ position (max 0 (- column exact))))

(tel-declare tuned-tel-lens--exact-offset
  ((position int) (exact int) (column int)) :returns int)

(tel-theorem tel-lens-exact-offset-not-before
    ((position int) (exact int) (column int))
  :prop (<= position (tuned-tel-lens--exact-offset position exact column))
  :by ((unfold tuned-tel-lens--exact-offset) (grind)))

(tel-theorem tel-lens-exact-offset-no-shift
    ((position int) (exact int) (column int))
  :prop (implies (<= column exact)
                 :then (equal (tuned-tel-lens--exact-offset position exact column)
                              position))
  :by ((intro h) (unfold tuned-tel-lens--exact-offset) (grind)))

(tel-theorem tel-lens-exact-offset-shift
    ((position int) (exact int) (column int))
  :prop (implies (<= exact column)
                 :then (equal (tuned-tel-lens--exact-offset position exact column)
                              (+ position (- column exact))))
  :by ((intro h) (unfold tuned-tel-lens--exact-offset) (grind)))

(defun tuned-tel-lens--origin-place (origin column)
  "Return the source place of COLUMN on the line of ORIGIN.
When ORIGIN has an EXACT Lean column, COLUMN is relative to it; otherwise
the origin's own position is the place of the generated form."
  (let* ((pos (nth 0 origin))
         (exact (nth 1 origin)))
    (if (numberp exact)
        (tuned-tel-lens--place-of
         (tuned-tel-lens--exact-offset pos exact (or column 0)))
      (tuned-tel-lens--place-of pos))))

(defun tuned-tel-lens--mapped-span (origins span)
  "Return SPAN mapped into the source file through ORIGINS, or nil.
SPAN is (L1 C1 L2 C2).  The stop is the end of the Lisp form the generated
code came from, so a tel tactic that made several Lean steps is one span."
  (pcase-let ((`(,l1 ,c1 ,l2 ,c2) span))
    (when-let* ((origin (tuned-tel-lens--line-origin origins l1)))
      (let* ((pos (nth 0 origin))
             (exact (nth 1 origin))
             (start (tuned-tel-lens--origin-place origin c1))
             (stop (if (numberp exact)
                       (let* ((last (tuned-tel-lens--line-origin origins l2))
                              (e (and last (nth 1 last))))
                         (if (and last (numberp e))
                             (tuned-tel-lens--place-of
                              (tuned-tel-lens--exact-offset
                               (nth 0 last) e (or c2 0)))
                           (tuned-tel-lens--place-of
                            (max (1+ pos) (tuned-tel-lens--form-stop pos)))))
                     (tuned-tel-lens--place-of
                      (max (1+ pos) (tuned-tel-lens--form-stop pos))))))
        ;; A span of no width cannot hold the cursor, so give it one column.
        (when (and (equal start stop)
                   (= (car start) (car stop)))
          (setq stop (cons (car stop) (1+ (cdr stop)))))
        (list (car start) (cdr start) (car stop) (cdr stop))))))

(defun tuned-tel-lens--head-stop (place)
  "Return the place after the head word of the form at PLACE."
  (save-excursion
    (goto-char (point-min))
    (forward-line (1- (car place)))
    (forward-char (cdr place))
    (skip-chars-forward "( \t")
    (let ((start (point)))
      (condition-case nil
          (progn (forward-sexp 1)
                 (if (> (point) start)
                     (tuned-tel-lens--place-of (point))
                   place))
        (error place)))))

(tel-type tel-lens-tactic
  (or (tactic int int int int string string)))

(defun tuned-tel-lens--tactic-start (tactic)
  "Return the start place of TACTIC."
  (pcase tactic
    (`(tactic ,line ,column ,_ ,_ ,_ ,_)
     (cons line column))))

(tel-declare tuned-tel-lens--tactic-start
  ((tactic tel-lens-tactic)) :returns (cons int int))

(tel-theorem tel-lens-tactic-start-cons
    ((line int) (column int) (end-line int) (end-column int)
     (before string) (after string))
  :prop (equal (tuned-tel-lens--tactic-start
                (list 'tactic line column end-line end-column
                      before after))
               (cons line column))
  :by (unfold tuned-tel-lens--tactic-start))

(defun tuned-tel-lens--tactic-stop (tactic)
  "Return the stop place of TACTIC."
  (pcase tactic
    (`(tactic ,_ ,_ ,line ,column ,_ ,_)
     (cons line column))))

(tel-declare tuned-tel-lens--tactic-stop
  ((tactic tel-lens-tactic)) :returns (cons int int))

(tel-theorem tel-lens-tactic-stop-cons
    ((line int) (column int) (end-line int) (end-column int)
     (before string) (after string))
  :prop (equal (tuned-tel-lens--tactic-stop
                (list 'tactic line column end-line end-column
                      before after))
               (cons end-line end-column))
  :by (unfold tuned-tel-lens--tactic-stop))

(defun tuned-tel-lens--tactic-before (tactic)
  "Return the goals before of TACTIC."
  (pcase tactic
    (`(tactic ,_ ,_ ,_ ,_ ,before ,_) before)))

(tel-declare tuned-tel-lens--tactic-before
  ((tactic tel-lens-tactic)) :returns string)

(defun tuned-tel-lens--tactic-after (tactic)
  "Return the goals after of TACTIC."
  (pcase tactic
    (`(tactic ,_ ,_ ,_ ,_ ,_ ,after) after)))

(tel-declare tuned-tel-lens--tactic-after
  ((tactic tel-lens-tactic)) :returns string)

(defun tuned-tel-lens--same-key-p (a b)
  "Return non-nil when tactics A and B have the same source span."
  (pcase a
    (`(tactic ,al1 ,ac1 ,al2 ,ac2 ,_ ,_)
     (pcase b
       (`(tactic ,bl1 ,bc1 ,bl2 ,bc2 ,_ ,_)
        (and (= al1 bl1) (= ac1 bc1) (= al2 bl2) (= ac2 bc2)))))))

(tel-declare tuned-tel-lens--same-key-p
  ((a tel-lens-tactic) (b tel-lens-tactic)) :returns bool)

(tel-theorem tel-lens-same-key-refl ((tactic tel-lens-tactic))
  :prop (tuned-tel-lens--same-key-p tactic tactic)
  :by ((unfold tuned-tel-lens--same-key-p) (grind)))

(tel-theorem tel-lens-same-key-symm
    ((a tel-lens-tactic) (b tel-lens-tactic))
  :prop (iff (tuned-tel-lens--same-key-p a b)
             (tuned-tel-lens--same-key-p b a))
  :by ((unfold tuned-tel-lens--same-key-p) (grind)))

(defun tuned-tel-lens--tactic-with-before (tactic before)
  "Return TACTIC with its goals before set to BEFORE."
  (pcase tactic
    (`(tactic ,l1 ,c1 ,l2 ,c2 ,_ ,after)
     (list 'tactic l1 c1 l2 c2 before after))))

(tel-declare tuned-tel-lens--tactic-with-before
  ((tactic tel-lens-tactic) (before string)) :returns tel-lens-tactic)

(tel-theorem tel-lens-tactic-with-before-keeps-key
    ((tactic tel-lens-tactic) (before string))
  :prop (tuned-tel-lens--same-key-p
         (tuned-tel-lens--tactic-with-before tactic before) tactic)
  :by ((unfold tuned-tel-lens--tactic-with-before
               tuned-tel-lens--same-key-p)
       (simp)))

(tel-theorem tel-lens-tactic-with-before-sets-before
    ((tactic tel-lens-tactic) (before string))
  :prop (equal (tuned-tel-lens--tactic-before
                (tuned-tel-lens--tactic-with-before tactic before))
               before)
  :by (unfold tuned-tel-lens--tactic-with-before
              tuned-tel-lens--tactic-before))

(tel-theorem tel-lens-tactic-with-before-keeps-after
    ((tactic tel-lens-tactic) (before string))
  :prop (equal (tuned-tel-lens--tactic-after
                (tuned-tel-lens--tactic-with-before tactic before))
               (tuned-tel-lens--tactic-after tactic))
  :by (unfold tuned-tel-lens--tactic-with-before
              tuned-tel-lens--tactic-after))

(defun tuned-tel-lens--tactic-with-after (tactic after)
  "Return TACTIC with its goals after set to AFTER."
  (pcase tactic
    (`(tactic ,l1 ,c1 ,l2 ,c2 ,before ,_)
     (list 'tactic l1 c1 l2 c2 before after))))

(tel-declare tuned-tel-lens--tactic-with-after
  ((tactic tel-lens-tactic) (after string)) :returns tel-lens-tactic)

(tel-theorem tel-lens-tactic-with-after-keeps-key
    ((tactic tel-lens-tactic) (after string))
  :prop (tuned-tel-lens--same-key-p
         (tuned-tel-lens--tactic-with-after tactic after) tactic)
  :by ((unfold tuned-tel-lens--tactic-with-after
               tuned-tel-lens--same-key-p)
       (simp)))

(tel-theorem tel-lens-tactic-with-after-sets-after
    ((tactic tel-lens-tactic) (after string))
  :prop (equal (tuned-tel-lens--tactic-after
                (tuned-tel-lens--tactic-with-after tactic after))
               after)
  :by (unfold tuned-tel-lens--tactic-with-after
              tuned-tel-lens--tactic-after))

(tel-theorem tel-lens-tactic-with-after-keeps-before
    ((tactic tel-lens-tactic) (after string))
  :prop (equal (tuned-tel-lens--tactic-before
                (tuned-tel-lens--tactic-with-after tactic after))
               (tuned-tel-lens--tactic-before tactic))
  :by (unfold tuned-tel-lens--tactic-with-after
              tuned-tel-lens--tactic-before))

(defun tuned-tel-lens--tactic-with-stop (tactic line column)
  "Return TACTIC with its stop place set to (LINE . COLUMN)."
  (pcase tactic
    (`(tactic ,l1 ,c1 ,_ ,_ ,before ,after)
     (list 'tactic l1 c1 line column before after))))

(tel-declare tuned-tel-lens--tactic-with-stop
  ((tactic tel-lens-tactic) (line int) (column int))
  :returns tel-lens-tactic)

(tel-theorem tel-lens-tactic-with-stop-keeps-start
    ((tactic tel-lens-tactic) (line int) (column int))
  :prop (equal (tuned-tel-lens--tactic-start
                (tuned-tel-lens--tactic-with-stop tactic line column))
               (tuned-tel-lens--tactic-start tactic))
  :by (unfold tuned-tel-lens--tactic-with-stop
              tuned-tel-lens--tactic-start))

(tel-theorem tel-lens-tactic-with-stop-sets-stop
    ((tactic tel-lens-tactic) (line int) (column int))
  :prop (equal (tuned-tel-lens--tactic-stop
                (tuned-tel-lens--tactic-with-stop tactic line column))
               (cons line column))
  :by (unfold tuned-tel-lens--tactic-with-stop
              tuned-tel-lens--tactic-stop))

(defun tuned-tel-lens--contains-p (outer inner)
  "Return non-nil when TACTIC OUTER strictly holds TACTIC INNER."
  (and (not (tuned-tel-lens--same-key-p outer inner))
       (tuned-tel-lens--le (tuned-tel-lens--tactic-start outer)
                           (tuned-tel-lens--tactic-start inner))
       (tuned-tel-lens--le (tuned-tel-lens--tactic-stop inner)
                           (tuned-tel-lens--tactic-stop outer))
       (or (tuned-tel-lens--lt (tuned-tel-lens--tactic-start outer)
                               (tuned-tel-lens--tactic-start inner))
           (tuned-tel-lens--lt (tuned-tel-lens--tactic-stop inner)
                               (tuned-tel-lens--tactic-stop outer)))))

(tel-declare tuned-tel-lens--contains-p
  ((outer tel-lens-tactic) (inner tel-lens-tactic)) :returns bool)

(tel-theorem tel-lens-contains-iff
    ((outer tel-lens-tactic) (inner tel-lens-tactic))
  :prop (iff (tuned-tel-lens--contains-p outer inner)
             (and (not (tuned-tel-lens--same-key-p outer inner))
                  (tuned-tel-lens--le (tuned-tel-lens--tactic-start outer)
                                      (tuned-tel-lens--tactic-start inner))
                  (tuned-tel-lens--le (tuned-tel-lens--tactic-stop inner)
                                      (tuned-tel-lens--tactic-stop outer))
                  (or (tuned-tel-lens--lt (tuned-tel-lens--tactic-start outer)
                                          (tuned-tel-lens--tactic-start inner))
                      (tuned-tel-lens--lt (tuned-tel-lens--tactic-stop inner)
                                          (tuned-tel-lens--tactic-stop outer)))))
  :by ((unfold tuned-tel-lens--contains-p) (grind)))

(tel-theorem tel-lens-contains-not-self ((tactic tel-lens-tactic))
  :prop (not (tuned-tel-lens--contains-p tactic tactic))
  :by ((unfold tuned-tel-lens--contains-p)
       (have h (tuned-tel-lens--same-key-p tactic tactic)
         :by (exact (tel-lens-same-key-refl tactic)))
       (rw h)
       (simp)))

(tel-theorem tel-lens-contains-differs
    ((outer tel-lens-tactic) (inner tel-lens-tactic))
  :prop (implies (tuned-tel-lens--contains-p outer inner)
                 :then (not (tuned-tel-lens--same-key-p outer inner)))
  :by ((intro h)
       (unfold tuned-tel-lens--contains-p :at h)
       (grind)))

(tel-theorem tel-lens-contains-bounds
    ((outer tel-lens-tactic) (inner tel-lens-tactic))
  :prop (implies (tuned-tel-lens--contains-p outer inner)
                 :then (and (tuned-tel-lens--le
                             (tuned-tel-lens--tactic-start outer)
                             (tuned-tel-lens--tactic-start inner))
                            (tuned-tel-lens--le
                             (tuned-tel-lens--tactic-stop inner)
                             (tuned-tel-lens--tactic-stop outer))))
  :by ((intro h)
       (unfold tuned-tel-lens--contains-p :at h)
       (grind)))

(defun tuned-tel-lens--shrink-blocks (tactics)
  "Shorten the span of each tactic of TACTICS that holds another tactic.
A tel form such as `(induction ... (zero ...) ((succ ...) ...))' holds
its tactics inside it.  Its own span is only its head, so it does not
outlast the last step of its proof when the proof is checked."
  (mapcar (lambda (tactic)
            (if (seq-some (lambda (other)
                            (tuned-tel-lens--contains-p tactic other))
                          tactics)
                (let ((stop (tuned-tel-lens--head-stop
                             (tuned-tel-lens--tactic-start tactic))))
                  (tuned-tel-lens--tactic-with-stop
                   tactic (car stop) (cdr stop)))
              tactic))
          tactics))

(defun tuned-tel-lens--has-key (rows tactic)
  "Return non-nil when one of ROWS has the same span as TACTIC."
  (if (null rows)
      nil
    (if (tuned-tel-lens--same-key-p (car rows) tactic)
        t
      (tuned-tel-lens--has-key (cdr rows) tactic))))

(tel-declare tuned-tel-lens--has-key
  ((rows (list tel-lens-tactic)) (tactic tel-lens-tactic))
  :returns bool
  :termination-by (length rows))

(tel-theorem tel-lens-has-key-nil ((tactic tel-lens-tactic))
  :prop (not (tuned-tel-lens--has-key nil tactic))
  :by ((unfold tuned-tel-lens--has-key) (simp)))

(defun tuned-tel-lens--merge-into (merged tactic)
  "Return MERGED with TACTIC appended, or merged by its source span.
MERGED is in source order.  A row with the span of TACTIC keeps its place
and takes the goals after from TACTIC; the goals before stay the first."
  (if (tuned-tel-lens--has-key merged tactic)
      (mapcar (lambda (row)
                (if (tuned-tel-lens--same-key-p row tactic)
                    (tuned-tel-lens--tactic-with-after
                     row (tuned-tel-lens--tactic-after tactic))
                  row))
              merged)
    (append merged (list tactic))))

(tel-declare tuned-tel-lens--merge-into
  ((merged (list tel-lens-tactic)) (tactic tel-lens-tactic))
  :returns (list tel-lens-tactic))

(defun tuned-tel-lens--merge-rows (tactics merged)
  "Return MERGED with each tactic of TACTICS merged in source order."
  (if (null tactics)
      merged
    (tuned-tel-lens--merge-rows
     (cdr tactics)
     (tuned-tel-lens--merge-into merged (car tactics)))))

(tel-declare tuned-tel-lens--merge-rows
  ((tactics (list tel-lens-tactic)) (merged (list tel-lens-tactic)))
  :returns (list tel-lens-tactic)
  :termination-by (length tactics))

(defun tuned-tel-lens--merge-tactics (tactics)
  "Return TACTICS with rows of the same source span merged.
For one tel form that made several Lean steps, the goals before come from
the first step, the goals after from the last, and the row stays where its
first step was."
  (tuned-tel-lens--merge-rows tactics nil))

(tel-declare tuned-tel-lens--merge-tactics
  ((tactics (list tel-lens-tactic)))
  :returns (list tel-lens-tactic))

(tel-theorem tel-lens-merge-tactics-empty ()
  :prop (equal (tuned-tel-lens--merge-tactics nil) nil)
  :by ((unfold tuned-tel-lens--merge-tactics
               tuned-tel-lens--merge-rows)
       (simp)))

(tel-theorem tel-lens-merge-rows-single
    ((tactic tel-lens-tactic) (merged (list tel-lens-tactic)))
  :prop (equal (tuned-tel-lens--merge-rows (list tactic) merged)
               (tuned-tel-lens--merge-into merged tactic))
  :by ((unfold tuned-tel-lens--merge-rows)
       (unfold tuned-tel-lens--merge-rows)
       (simp)))

(tel-theorem tel-lens-merge-into-empty ((tactic tel-lens-tactic))
  :prop (equal (tuned-tel-lens--merge-into nil tactic)
               (list tactic))
  :by ((unfold tuned-tel-lens--merge-into
               tuned-tel-lens--has-key)
       (simp)))

(tel-theorem tel-lens-merge-pair-same
    ((a tel-lens-tactic) (b tel-lens-tactic))
  :prop (implies (tuned-tel-lens--same-key-p a b)
                 :then (equal (tuned-tel-lens--merge-tactics (list a b))
                              (list (tuned-tel-lens--tactic-with-after
                                     a (tuned-tel-lens--tactic-after b)))))
  :by ((intro h)
       (unfold tuned-tel-lens--merge-tactics)
       (unfold tuned-tel-lens--merge-rows)
       (simp (apply-fact List.cons_ne_nil)
             (apply-fact List.headD_cons)
             (apply-fact List.tail_cons))
       (rw (tel-lens-merge-into-empty a))
       (rw (tel-lens-merge-rows-single b (list a)))
       (unfold tuned-tel-lens--merge-into)
       (unfold tuned-tel-lens--has-key)
       (unfold tuned-tel-lens--has-key)
       (simp (apply-fact List.cons_ne_nil)
             (apply-fact List.headD_cons)
             (apply-fact List.tail_cons))
       (simp h)))

(tel-theorem tel-lens-merge-pair-distinct
    ((a tel-lens-tactic) (b tel-lens-tactic))
  :prop (implies (not (tuned-tel-lens--same-key-p a b))
                 :then (equal (tuned-tel-lens--merge-tactics (list a b))
                              (list a b)))
  :by ((intro h)
       (unfold tuned-tel-lens--merge-tactics)
       (unfold tuned-tel-lens--merge-rows)
       (simp (apply-fact List.cons_ne_nil)
             (apply-fact List.headD_cons)
             (apply-fact List.tail_cons))
       (rw (tel-lens-merge-into-empty a))
       (rw (tel-lens-merge-rows-single b (list a)))
       (unfold tuned-tel-lens--merge-into)
       (unfold tuned-tel-lens--has-key)
       (unfold tuned-tel-lens--has-key)
       (simp (apply-fact List.cons_ne_nil)
             (apply-fact List.headD_cons)
             (apply-fact List.tail_cons))
       (simp h)))

(defun tuned-tel-lens--side-name-p (name)
  "Return non-nil when NAME names a declaration tel generated itself."
  (and (string-match-p "tel-side:\\|tel:regexp:\\|«tel:" name) t))

(tel-declare tuned-tel-lens--side-name-p ((name string)) :returns bool)

(tel-theorem tel-lens-side-name-examples ()
  :prop (and (tuned-tel-lens--side-name-p "Elisp.«tel-side:t:1»")
             (tuned-tel-lens--side-name-p "Elisp.«tel:regexp:1»")
             (tuned-tel-lens--side-name-p "Elisp.«tel:car-cdr»")
             (not (tuned-tel-lens--side-name-p "Elisp.t"))
             (not (tuned-tel-lens--side-name-p "tel-side"))
             (not (tuned-tel-lens--side-name-p "")))
  :by (decide))

(defun tuned-tel-lens--decl-span (origins span)
  "Return SPAN mapped to the whole source declaration through ORIGINS.
A `tel-declare' and the defun it describes share one declaration."
  (pcase-let ((`(,l1 ,_ ,_ ,_) span))
    (when-let* ((origin (tuned-tel-lens--line-origin origins l1))
                (pos (nth 0 origin))
                (item-pos (or (nth 2 origin) pos)))
      (let* ((from (min pos item-pos))
             (to (max (tuned-tel-lens--form-stop pos)
                      (tuned-tel-lens--form-stop item-pos)))
             (start (tuned-tel-lens--place-of from))
             (stop (tuned-tel-lens--place-of (max (1+ from) to))))
        (list (car start) (cdr start) (car stop) (cdr stop))))))

(defun tuned-tel-lens--map-table (table origins source-text)
  "Return TABLE from Lean with its places mapped to SOURCE-TEXT.
ORIGINS is the line map written by the export script.  The result keeps
the shape `tuned-lean-lens--text' expects."
  (with-temp-buffer
    (insert source-text)
    (set-syntax-table emacs-lisp-mode-syntax-table)
    (let* ((tactics
            (delq nil
                  (mapcar
                   (lambda (row)
                     (let ((span (tuned-tel-lens--mapped-span
                                  origins (seq-take row 4))))
                       (when span
                         (cons 'tactic
                               (append span (nthcdr 4 row))))))
                   (plist-get table :tactics))))
           (errors
            (delq nil
                  (mapcar
                   (lambda (row)
                     (let ((span (tuned-tel-lens--mapped-span
                                  origins (seq-take row 4))))
                       (when span
                         (append span (nthcdr 4 row)))))
                   (plist-get table :errors))))
           (decls
            (delq nil
                  (mapcar
                   (lambda (row)
                     (pcase-let ((`(,l1 ,_ ,_ ,_ ,name ,theorem ,axioms ,statement)
                                  row))
                       (let* ((origin (tuned-tel-lens--line-origin origins l1))
                              (kind (and origin (nth 3 origin)))
                              (span (and origin
                                         (not (tuned-tel-lens--side-name-p name))
                                         (not (and (nth 4 origin)
                                                   (tuned-tel-lens--side-name-p
                                                    (nth 4 origin))))
                                         (memq (and kind (intern kind))
                                               '(theorem declare type lean))
                                         (tuned-tel-lens--decl-span
                                          origins (seq-take row 4)))))
                         (when span
                           (append span
                                   (list (or (and (nth 4 origin)
                                                  (not (string-empty-p
                                                        (nth 4 origin)))
                                                  (nth 4 origin))
                                             name)
                                         theorem axioms statement))))))
                   (plist-get table :decls))))
           (suggestions
            (delq nil
                  (mapcar
                   (lambda (row)
                     (pcase-let ((`(,l1 ,c1 ,_ ,_ ,text) row))
                       (let ((origin (tuned-tel-lens--line-origin origins l1)))
                         (when origin
                           (let ((place (tuned-tel-lens--origin-place origin c1)))
                             (list (car place) (cdr place) text))))))
                   (plist-get table :suggestions))))
           (steps
            (delq nil
                  (mapcar
                   (lambda (row)
                     (let ((span (tuned-tel-lens--mapped-span
                                  origins (seq-take row 4))))
                       (when span
                         (append span (nthcdr 4 row)))))
                   (plist-get table :steps)))))
      (let ((tactics (tuned-tel-lens--merge-tactics tactics)))
        (list :tactics (tuned-tel-lens--shrink-blocks tactics)
              :macros nil
              :errors errors
              :decls decls
              :suggestions suggestions
              :steps steps)))))

(defun tuned-tel-lens--plain-table (table)
  "Return TABLE with tactic rows as lists `tuned-lean-lens--text' expects."
  (plist-put (copy-sequence table) :tactics
             (mapcar (lambda (tactic)
                       (pcase tactic
                         (`(tactic ,l1 ,c1 ,l2 ,c2 ,before ,after)
                          (list l1 c1 l2 c2 before after))))
                     (plist-get table :tactics))))

;; ============================================================
;; Reading the table
;; ============================================================

(defun tuned-tel-lens--read-json (file)
  "Read the JSON value in FILE, or nil."
  (when (file-readable-p file)
    (with-temp-buffer
      (let ((coding-system-for-read 'utf-8-unix))
        (insert-file-contents file))
      (ignore-errors
        (json-parse-string (buffer-string)
                           :array-type 'list
                           :null-object nil
                           :false-object nil)))))

(defconst tuned-tel-lens--wrapper-kinds
  '("Lean.Parser.Term.byTactic")
  "The syntax kinds of the table that only group tactics.
A `byTactic' spans the whole theorem, which in the Elisp file includes its
statement, so it must not claim the statement as a tactic.")

(defun tuned-tel-lens--read-table (file)
  "Return the Lean table in FILE, or nil."
  (when (file-readable-p file)
    (with-temp-buffer
      (let ((coding-system-for-read 'utf-8-unix))
        (insert-file-contents file))
      (let (kept)
        (dolist (line (split-string (buffer-string) "\n" t))
          (let ((row (ignore-errors
                       (json-parse-string line :array-type 'list))))
            (unless (and (consp row)
                         (equal (car row) "t")
                         (member (cadr row) tuned-tel-lens--wrapper-kinds))
              (push line kept))))
        (tuned-lean-lens--parse
         (concat (mapconcat #'identity (nreverse kept) "\n") "\n"))))))

(defun tuned-tel-lens--emacs ()
  "Return the Emacs program to run the export script with."
  (or (and (file-executable-p
            (expand-file-name invocation-name invocation-directory))
           (expand-file-name invocation-name invocation-directory))
      (executable-find "emacs")
      (user-error "No `emacs' program found")))

(defun tuned-tel-lens--command (input lean table map)
  "Return (DIRECTORY . COMMAND) that reads INPUT into TABLE and MAP.
LEAN is the generated Lean file to write."
  (let ((root (or (tuned-tel-mode--root)
                  (user-error "No `tel' command; see `tuned-tel-mode-program'"))))
    (cons (expand-file-name default-directory)
          (list (tuned-tel-lens--emacs) "-Q" "--batch"
                "-L" (expand-file-name "lisp" root)
                "-l" tuned-tel-lens--script
                "--" input lean table map))))

(defvar-local tuned-tel-lens--state nil
  "The state of this source buffer, nil until F8 was pressed in it.
See `tuned-lean-lens--step'.")

(defvar-local tuned-tel-lens--failure nil
  "Why the last run of this buffer failed, or nil.")

(defvar tuned-tel-lens--source nil
  "The source buffer the window last showed.")

(defvar tuned-tel-lens--key nil
  "What the window was last drawn from.")

(defun tuned-tel-lens--finish (gen output code files source-text)
  "Take the result of run GEN: its OUTPUT, exit CODE and FILES.
SOURCE-TEXT is the text the run read.  FILES is a plist of the paths
:lean, :table and :map."
  (let* ((table (and (eql code 0) (tuned-tel-lens--read-table
                                   (plist-get files :table))))
         (origins (and table (tuned-tel-lens--read-json
                              (plist-get files :map))))
         (data (and table origins
                    (tuned-tel-lens--map-table table origins source-text)))
         (current (eql gen (car (plist-get tuned-tel-lens--state :run)))))
    (when current
      (setq tuned-tel-lens--failure
            (cond (data nil)
                  ((eql code tuned-async-timeout-code)
                   (format "Stopped after %s seconds." tuned-tel-lens-timeout))
                  ((and (eql code 0) (string-empty-p (string-trim output)))
                   "Lean wrote no usable table.")
                  (t (string-trim output))))
      (tuned-tel-lens--dispatch (list 'done gen data)))))

;; ============================================================
;; Updates, edits and runs
;; ============================================================

(defun tuned-tel-lens--dispatch (event)
  "Step the state of the current buffer by EVENT."
  (setq tuned-tel-lens--state
        (tuned-lean-lens--step tuned-tel-lens--state event)))

(defun tuned-tel-lens--watch ()
  "Keep track of the edits and the saves of the current buffer."
  (add-hook 'after-change-functions #'tuned-tel-lens--changed nil t)
  (add-hook 'after-save-hook #'tuned-tel-lens--saved nil t))

(defun tuned-tel-lens--starts-on-open (table run)
  "Return non-nil when opening the window starts a read.
TABLE is the table state `(DATA . DIRTY)', or nil, and RUN whether a read
is already going on."
  (and (not run)
       (or (not table) (cdr table))
       t))

(tel-declare tuned-tel-lens--starts-on-open
  ((table (or null (cons bool bool))) (run bool)) :returns bool)

(tel-theorem tel-lens-open-starts-iff
    ((table (or null (cons bool bool))) (run bool))
  :prop (iff (tuned-tel-lens--starts-on-open table run)
             (and (not run)
                  (or (not table) (cdr table))))
  :by ((unfold tuned-tel-lens--starts-on-open) (grind)))

(tel-theorem tel-lens-open-busy-does-not-start
    ((table (or null (cons bool bool))))
  :prop (not (tuned-tel-lens--starts-on-open table t))
  :by ((unfold tuned-tel-lens--starts-on-open) (grind)))

(tel-theorem tel-lens-open-clean-does-not-start
    ((data bool))
  :prop (not (tuned-tel-lens--starts-on-open (cons data nil) nil))
  :by ((unfold tuned-tel-lens--starts-on-open) (grind)))

(defun tuned-tel-lens--reruns-on-save (window state)
  "Return non-nil when a save reads the buffer again.
Only one with a STATE is read, while the WINDOW is open."
  (and state window t))

(tel-declare tuned-tel-lens--reruns-on-save
  ((window bool) (state bool)) :returns bool)

(tel-theorem tel-lens-save-rereads-only-what-was-read
    ((window bool) (state bool))
  :prop (implies (tuned-tel-lens--reruns-on-save window state)
                 :then (and state window))
  :by ((intro h) (unfold tuned-tel-lens--reruns-on-save :at h) (grind)))

(tel-theorem tel-lens-save-quiet-when-closed
    ((state bool))
  :prop (not (tuned-tel-lens--reruns-on-save nil state))
  :by ((unfold tuned-tel-lens--reruns-on-save) (grind)))

(tel-theorem tel-lens-save-reruns-iff
    ((window bool) (state bool))
  :prop (iff (tuned-tel-lens--reruns-on-save window state)
             (and state window))
  :by ((unfold tuned-tel-lens--reruns-on-save) (grind)))

(defun tuned-tel-lens--changed (beg _end _length)
  "Note a change at BEG."
  (when tuned-tel-lens--state
    (tuned-tel-lens--dispatch
     (list 'edit (1- (save-restriction (widen) beg))))))

(defun tuned-tel-lens--saved ()
  "Read the buffer again after a save, when the window is open."
  (when (tuned-tel-lens--reruns-on-save
         (and (tuned-tel-lens--window) t)
         (and tuned-tel-lens--state t))
    (tuned-tel-lens--start)
    (tuned-tel-lens--redraw (current-buffer))))

(defun tuned-tel-lens--start ()
  "Have tel and Lean read the current buffer."
  (let* ((input (make-temp-file "tuned-tel-lens" nil ".el"))
         (lean (make-temp-file "tuned-tel-lens" nil ".lean"))
         (table (make-temp-file "tuned-tel-lens" nil ".jsonl"))
         (map (make-temp-file "tuned-tel-lens" nil ".json"))
         (files (list :lean lean :table table :map map))
         (buffer (current-buffer))
         (gen (or (plist-get tuned-tel-lens--state :next) 0))
         (source-text (save-restriction
                        (widen)
                        (buffer-substring-no-properties (point-min) (point-max))))
         started)
    (unwind-protect
        (let ((command (tuned-tel-lens--command input lean table map))
              (coding-system-for-write 'utf-8-unix))
          (save-restriction
            (widen)
            (write-region (point-min) (point-max) input nil 'silent))
          (let ((process
                 (tuned-async-run
                  :name "tuned-tel-lens"
                  :command (cdr command)
                  :directory (car command)
                  :slot 'tuned-tel-lens
                  :timeout tuned-tel-lens-timeout
                  :on-done
                  (lambda (text code)
                    (tuned-tel-lens--finish
                     gen
                     (string-replace
                      input (or (buffer-local-value 'buffer-file-name buffer)
                                (buffer-name buffer))
                      text)
                     code files source-text)
                    (tuned-tel-lens--redraw buffer)))))
            (setq started t)
            (tuned-async-finally
             process
             (lambda (_)
               (dolist (file (list input lean table map))
                 (ignore-errors (delete-file file)))))
            (setq tuned-tel-lens--failure nil)
            (tuned-tel-lens--dispatch '(start))))
      (unless started
        (dolist (file (list input lean table map))
          (ignore-errors (delete-file file)))))))

;; ============================================================
;; The window
;; ============================================================

(defun tuned-tel-lens-lookup ()
  "Show the Lean documentation of the word at point.
The toolchain is that of the tel file the window speaks of."
  (interactive)
  (let ((default-directory
         (if (buffer-live-p tuned-tel-lens--source)
             (buffer-local-value 'default-directory tuned-tel-lens--source)
           default-directory)))
    (tuned-lean-lens-lookup)))

(defvar-keymap tuned-tel-lens-mode-map
  :doc "Keys of the tel lens window."
  "q" #'tuned-tel-lens-close
  "<f8>" #'tuned-tel-lens-close
  "TAB" #'tuned-lean-lens-toggle
  "<tab>" #'tuned-lean-lens-toggle
  "<backtab>" #'tuned-lean-lens-toggle-all
  "K" #'tuned-tel-lens-lookup)

(define-derived-mode tuned-tel-lens-mode special-mode "Tel-Lens"
  "Mode of the window that shows what Lean sees in a tel file."
  :group 'tuned-tel-mode
  (setq-local truncate-lines nil
              truncate-partial-width-windows nil
              word-wrap t)
  (setq-local evil-lookup-func #'tuned-tel-lens-lookup)
  (add-hook 'post-command-hook #'tuned-lean-lens--highlight nil t))

(tuned-help-bind tuned-tel-lens-mode-map)

(with-eval-after-load 'evil
  (evil-set-initial-state 'tuned-tel-lens-mode 'motion)
  (evil-define-key* 'motion tuned-tel-lens-mode-map
    "q" #'tuned-tel-lens-close
    (kbd "TAB") #'tuned-lean-lens-toggle
    (kbd "<tab>") #'tuned-lean-lens-toggle
    (kbd "<backtab>") #'tuned-lean-lens-toggle-all
    "K" #'tuned-tel-lens-lookup))

(defun tuned-tel-lens--window ()
  "Return the window that is open, or nil."
  (when-let* ((buffer (get-buffer tuned-tel-lens--buffer)))
    (get-buffer-window buffer 'visible)))

(defun tuned-tel-lens--source-line (number)
  "Return the text of line NUMBER of the current buffer."
  (save-excursion
    (save-restriction
      (widen)
      (goto-char (point-min))
      (forward-line (1- number))
      (buffer-substring-no-properties (point) (line-end-position)))))

(defun tuned-tel-lens--content ()
  "Return the text of the window for the current source buffer."
  (let* ((table (plist-get tuned-tel-lens--state :table))
         (dirty (and table (cdr table)
                     (tuned-lean-lens--place (cdr table))))
         (header
          (cond
           ((plist-get tuned-tel-lens--state :run)
            (tuned-lean-lens--note "Lean is reading the file..."))
           (tuned-tel-lens--failure
            (concat (propertize "tel could not read the file\n" 'face 'error)
                    tuned-tel-lens--failure "\n"))
           (dirty
            (tuned-lean-lens--note
             (format "Edited since line %d; save to refresh." (car dirty))))
           (t ""))))
    (concat header
            (if (string-empty-p header) "" "\n")
            (if table
                (apply #'tuned-lean-lens--text
                       (tuned-tel-lens--plain-table (car table)) dirty
                       (append (tuned-lean-lens--here dirty)
                               (list #'tuned-tel-lens--source-line)))
              ""))))

(defun tuned-tel-lens--draw (text)
  "Show TEXT in the window, keeping its scroll when nothing changed."
  (tuned-lean-lens--paint)
  (with-current-buffer (get-buffer-create tuned-tel-lens--buffer)
    (unless (derived-mode-p 'tuned-tel-lens-mode)
      (tuned-tel-lens-mode))
    (setq-local truncate-lines nil
                truncate-partial-width-windows nil)
    (unless (equal-including-properties text (buffer-string))
      (let ((inhibit-read-only t))
        (erase-buffer)
        (insert text))
      (goto-char (point-min))
      (tuned-lean-lens--apply-folds)
      (setq tuned-lean-lens--highlighted nil)
      (tuned-lean-lens--highlight)
      (dolist (window (get-buffer-window-list nil nil t))
        (set-window-start window (point-min))
        (set-window-point window (point-min))))))

(defun tuned-tel-lens--refresh ()
  "Draw the window for the current buffer, if it is open."
  (cond
   ((not (tuned-tel-lens--window))
    (remove-hook 'post-command-hook #'tuned-tel-lens--follow))
   ((or (derived-mode-p 'emacs-lisp-mode)
        (bound-and-true-p tuned-tel-mode))
    (setq tuned-tel-lens--source (current-buffer))
    (let ((key (list (current-buffer) (point) (buffer-chars-modified-tick)
                     tuned-tel-lens--state tuned-tel-lens--failure)))
      (unless (equal key tuned-tel-lens--key)
        (setq tuned-tel-lens--key key)
        (tuned-tel-lens--draw
         (if tuned-tel-lens--state
             (tuned-tel-lens--content)
           (tuned-lean-lens--note
            "Press F8 to let Lean read this file."))))))
   ((and tuned-tel-lens--source
         (not (buffer-live-p tuned-tel-lens--source)))
    (tuned-tel-lens-close))))

(defun tuned-tel-lens--follow ()
  "Keep the window with the cursor."
  (with-demoted-errors "Tel lens: %S"
    (tuned-tel-lens--refresh)))

(defun tuned-tel-lens--redraw (buffer)
  "Draw again after something happened to BUFFER."
  (when (eq buffer (window-buffer (selected-window)))
    (with-current-buffer buffer
      (tuned-tel-lens--refresh)))
  (when (and (tuned-tel-lens--window)
             (eq buffer tuned-tel-lens--source)
             (not (eq buffer (window-buffer (selected-window)))))
    (with-current-buffer buffer
      (setq tuned-tel-lens--key nil)
      (tuned-tel-lens--draw (tuned-tel-lens--content)))))

(defun tuned-tel-lens-close ()
  "Close the window that shows what Lean sees."
  (interactive)
  (remove-hook 'post-command-hook #'tuned-tel-lens--follow)
  (setq tuned-tel-lens--key nil
        tuned-tel-lens--source nil)
  (when-let* ((buffer (get-buffer tuned-tel-lens--buffer)))
    (dolist (window (get-buffer-window-list buffer nil t))
      (ignore-errors (delete-window window)))
    (kill-buffer buffer)))

(defun tuned-tel-lens--open ()
  "Open the window to the right of the selected one."
  (let ((buffer (get-buffer-create tuned-tel-lens--buffer)))
    (with-current-buffer buffer
      (tuned-tel-lens-mode))
    (let ((window (or (ignore-errors (split-window nil nil 'right))
                      (ignore-errors (split-window nil nil 'below)))))
      (if (not window)
          (display-buffer buffer)
        (set-window-buffer window buffer)
        (set-window-dedicated-p window t)))))

;;;###autoload
(defun tuned-tel-lens ()
  "Show or hide what Lean sees at the cursor in a tel file.
The first use in a buffer hands it to tel and Lean, which read it without
evaluating it in Emacs."
  (interactive)
  (unless (or (derived-mode-p 'emacs-lisp-mode)
              (bound-and-true-p tuned-tel-mode))
    (user-error "Not an Emacs Lisp buffer"))
  (if (and tuned-tel-lens--state (tuned-tel-lens--window))
      (progn
        (tuned-async-cancel 'tuned-tel-lens)
        (setq tuned-tel-lens--state
              (plist-put tuned-tel-lens--state :run nil))
        (tuned-tel-lens-close))
    (tuned-tel-lens--watch)
    (unless (tuned-tel-lens--window)
      (tuned-tel-lens--open))
    (when (tuned-tel-lens--starts-on-open
           (plist-get tuned-tel-lens--state :table)
           (and (plist-get tuned-tel-lens--state :run) t))
      (tuned-tel-lens--start))
    (add-hook 'post-command-hook #'tuned-tel-lens--follow)
    (setq tuned-tel-lens--key nil)
    (tuned-tel-lens--refresh)))

(provide 'tuned-tel-lens)
;;; tuned-tel-lens.el ends here
