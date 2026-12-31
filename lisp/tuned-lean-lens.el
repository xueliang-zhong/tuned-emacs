;;; tuned-lean-lens.el --- what Lean sees at the cursor  -*- lexical-binding: t; -*-

;; Author: Xueliang Zhong
;; Version: 0.1.0
;; Package-Requires: ((emacs "30.1"))
;; Keywords: languages

;;; Commentary:

;; F8 in a `.lean' buffer opens a window on the right that follows the
;; cursor and shows what Lean sees there: the goals before and after the
;; tactic, with the new lines marked, and how a macro expands, step by step.
;; F8 again, or q in that window, closes it.
;;
;; There is no language server.  Lean elaborates a copy of the buffer, when
;; the window is opened and after each save, and writes a table that
;; `scripts/tuned-lean-lens-export.lean' describes; the window only looks
;; the cursor up in it.  Elaborating a file runs it: its `#eval' lines and
;; macros execute.  So Lean reads a buffer only once F8 was pressed in it.
;;
;; Between saves the table is kept: what stands before the first change is
;; still true, so the goals there are shown, and those of a changed or new
;; tactic are not.  On a blank line inside a proof the goals after the
;; tactic above are shown, which is where the next tactic starts from.
;;
;; The choices made here are modelled and proved in lean/Tuned/LeanLens.lean.

;;; Code:

(eval-when-compile (require 'tuned-tel))

(require 'cl-lib)
(require 'seq)
(require 'subr-x)
(require 'tuned-async)
(require 'tuned-help)
(require 'tuned-lean)

(declare-function evil-define-key* "evil-core")
(declare-function evil-set-initial-state "evil-core")

(defcustom tuned-lean-lens-timeout 300
  "Seconds before Lean is stopped while reading a file."
  :type 'number
  :group 'tuned-lean)

(defface tuned-lean-lens-before '((t :extend t))
  "The goals a tactic starts from.
Its background follows the theme, see `tuned-lean-lens-tints'."
  :group 'tuned-lean)

(defface tuned-lean-lens-after '((t :extend t))
  "The goals a tactic leaves.
Its background follows the theme, see `tuned-lean-lens-tints'."
  :group 'tuned-lean)

(defface tuned-lean-lens-current '((t :extend t))
  "The section the cursor is in, where it has no color of its own."
  :group 'tuned-lean)

(defface tuned-lean-lens-before-current '((t :extend t))
  "The section of the goals before, drawn brighter while the cursor is in it."
  :group 'tuned-lean)

(defface tuned-lean-lens-after-current '((t :extend t))
  "The section of the goals after, drawn brighter while the cursor is in it."
  :group 'tuned-lean)

(defface tuned-lean-lens-new-current '((t :extend t))
  "A new goal line, drawn brighter while the cursor is in its section."
  :group 'tuned-lean)

(defface tuned-lean-lens-line '((t :extend t))
  "The source line the window speaks about, on top of it.
Its background follows the theme, see `tuned-lean-lens-tints'."
  :group 'tuned-lean)

(defface tuned-lean-lens-tactic '((t :weight bold))
  "The tactic in that line.
Its background follows the theme, see `tuned-lean-lens-tints'."
  :group 'tuned-lean)

(defface tuned-lean-lens-new '((t :inherit diff-added :extend t))
  "A goal line the tactic added or changed.
Its background follows the theme, see `tuned-lean-lens-tints'."
  :group 'tuned-lean)

(defcustom tuned-lean-lens-tints
  '((tuned-lean-lens-before "#9d7cd8" 9)
    (tuned-lean-lens-after "#2ac3a0" 8)
    (tuned-lean-lens-new "#73d060" 17)
    (tuned-lean-lens-current "#a9b1d6" 10)
    (tuned-lean-lens-before-current "#9d7cd8" 17)
    (tuned-lean-lens-after-current "#2ac3a0" 16)
    (tuned-lean-lens-new-current "#73d060" 32)
    (tuned-lean-lens-line "#2ac3a0" 8)
    (tuned-lean-lens-tactic "#2ac3a0" 26))
  "For each face of the window: its hue and how much of it, in percent.
The source line on top has the green of the goals after the tactic.
The hue is laid over the background of the theme at that strength, so the
colors follow a light theme as well as a dark one.  Lower the numbers for
a quieter window."
  :type '(repeat (list face string integer))
  :set (lambda (symbol value)
         (set-default symbol value)
         (when (fboundp 'tuned-lean-lens--paint)
           (tuned-lean-lens--paint)))
  :group 'tuned-lean)

(defconst tuned-lean-lens--script
  (expand-file-name
   "../scripts/tuned-lean-lens-export.lean"
   (file-name-directory (or load-file-name buffer-file-name
                            (locate-library "tuned-lean-lens"))))
  "The Lean program that writes the table.")

(defconst tuned-lean-lens--buffer "*lean-lens*"
  "The buffer of the window.")

;; ============================================================
;; The choices, all pure
;; ============================================================

;; A place is (LINE . COLUMN), lines from 1 and columns in characters.  A
;; span is a list that begins (LINE1 COL1 LINE2 COL2).

(defun tuned-lean-lens--span-start (span)
  "Return the start place of SPAN."
  (cons (car span) (cadr span)))

(defun tuned-lean-lens--span-stop (span)
  "Return the stop place of SPAN."
  (cons (caddr span) (cadddr span)))

(tel-declare tuned-lean-lens--span-start
  ((span (cons int (cons int (cons int (cons int (list int)))))))
  :returns (cons int int))

(tel-declare tuned-lean-lens--span-stop
  ((span (cons int (cons int (cons int (cons int (list int)))))))
  :returns (cons int int))

(defun tuned-lean-lens--le (a b)
  "Return non-nil when the place A is not after B."
  (or (< (car a) (car b))
      (and (= (car a) (car b)) (<= (cdr a) (cdr b)))))

(defun tuned-lean-lens--lt (a b)
  "Return non-nil when the place A is before B."
  (and (tuned-lean-lens--le a b) (not (equal a b))))

(tel-declare tuned-lean-lens--le
  ((a (cons int int)) (b (cons int int))) :returns bool)

(tel-declare tuned-lean-lens--lt
  ((a (cons int int)) (b (cons int int))) :returns bool)

(defun tuned-lean-lens--has (span place)
  "Return non-nil when SPAN contains PLACE."
  (and (tuned-lean-lens--le (tuned-lean-lens--span-start span) place)
       (tuned-lean-lens--lt place (tuned-lean-lens--span-stop span))))

(tel-declare tuned-lean-lens--has
  ((span (cons int (cons int (cons int (cons int (list int))))))
   (place (cons int int)))
  :returns bool)

(defun tuned-lean-lens--meets (a b)
  "Return non-nil when neither of the spans A and B ends before the other."
  (and (tuned-lean-lens--le (tuned-lean-lens--span-start a)
                            (tuned-lean-lens--span-stop b))
       (tuned-lean-lens--le (tuned-lean-lens--span-start b)
                            (tuned-lean-lens--span-stop a))))

(tel-declare tuned-lean-lens--meets
  ((a (cons int (cons int (cons int (cons int (list int)))))) (b (cons int (cons int (cons int (cons int (list int))))))) :returns bool)

(defun tuned-lean-lens--best (beats spans)
  "Return the first of SPANS that no later one BEATS, or nil."
  (let (found)
    (dolist (span spans found)
      (when (or (not found) (funcall beats span found))
        (setq found span)))))

(tel-declare tuned-lean-lens--best
  ((beats (function ((cons int (cons int (cons int (cons int (list int))))) (cons int (cons int (cons int (cons int (list int)))))) bool))
   (spans (list (cons int (cons int (cons int (cons int (list int))))))))
  :returns (or null (cons int (cons int (cons int (cons int (list int))))))
  :locals ((found (or null (cons int (cons int (cons int (cons int (list int)))))))))

(tel-theorem lens-best-loop-member
    ((beats (function ((cons int (cons int (cons int (cons int (list int))))) (cons int (cons int (cons int (cons int (list int)))))) bool))
     (all (list (cons int (cons int (cons int (cons int (list int)))))))
     (rest (list (cons int (cons int (cons int (cons int (list int)))))))
     (found (or null (cons int (cons int (cons int (cons int (list int)))))))
     (m (cons int (cons int (cons int (cons int (list int)))))))
  :prop (implies (forall ((x (cons int (cons int (cons int (cons int (list int)))))))
                   (implies (member x rest) :then (member x all)))
                 (forall ((x (cons int (cons int (cons int (cons int (list int)))))))
                   (implies (equal found x) :then (member x all)))
                 :then (implies (equal (tuned-lean-lens--best/dolist-span beats all rest found) m)
                                :then (member m all)))
  :by ((induction rest
         :generalizing (all found m)
         (nil (intro hrest hfound h)
              (rw (apply-fact "«tuned-lean-lens--best/dolist-span».eq_def") :at h)
              (simp :at h)
              (exact (apply-fact hfound m h)))
         ((cons span more ih)
          (intro hrest hfound h)
          (rw (apply-fact "«tuned-lean-lens--best/dolist-span».eq_def") :at h)
          (simp :at h)
          (by-cases hcond
              (or (not found) (funcall beats span found))
            (t (rw (if-pos hcond) :at h)
               (have hrestmore (forall ((x (cons int (cons int (cons int (cons int (list int)))))))
                                 (implies (member x more) :then (member x all)))
                 :by ((intro (x (cons int (cons int (cons int (cons int (list int)))))) hx)
                      (have hxr (member x (cons span more)) :by ((simp hx)))
                      (exact (apply-fact hrest x hxr))))
               (have hfoundnew (forall ((x (cons int (cons int (cons int (cons int (list int)))))))
                                 (implies (equal (the (or null (cons int (cons int (cons int (cons int (list int)))))) span) x)
                                          :then (member x all)))
                 :by ((intro (x (cons int (cons int (cons int (cons int (list int)))))) hx)
                      (inject hx with h)
                      (rw (<- h))
                      (have hmem (member span (cons span more)) :by (simp))
                      (exact (apply-fact hrest span hmem))))
               (exact (apply-fact ih all (the (or null (cons int (cons int (cons int (cons int (list int)))))) span) m
                                    hrestmore hfoundnew h)))
            (nil (rw (if-neg hcond) :at h)
                 (have hrestmore (forall ((x (cons int (cons int (cons int (cons int (list int)))))))
                                   (implies (member x more) :then (member x all)))
                   :by ((intro (x (cons int (cons int (cons int (cons int (list int)))))) hx)
                        (have hxr (member x (cons span more)) :by ((simp hx)))
                        (exact (apply-fact hrest x hxr))))
                 (exact (apply-fact ih all found m hrestmore hfound h))))))))

(tel-theorem lens-best-member
    ((beats (function ((cons int (cons int (cons int (cons int (list int))))) (cons int (cons int (cons int (cons int (list int)))))) bool))
     (spans (list (cons int (cons int (cons int (cons int (list int)))))))
     (m (cons int (cons int (cons int (cons int (list int)))))))
  :prop (implies (equal (tuned-lean-lens--best beats spans) m)
                 :then (member m spans))
  :by ((intro h)
       (unfold tuned-lean-lens--best :at h)
       (apply (lens-best-loop-member beats spans spans nil m))
       (goal
        (intro (x (cons int (cons int (cons int (cons int (list int)))))) hx)
        (exact hx))
       (goal
        (intro (x (cons int (cons int (cons int (cons int (list int)))))) hx)
        (cases hx))
       (goal
        (exact h))))

(defun tuned-lean-lens--pick (place blank floor tactics &optional ended)
  "Return (WHERE . TACTIC) of TACTICS to show at PLACE, or nil.
BLANK: the line of PLACE holds only blanks.  FLOOR: the line where the
declaration around it starts.  WHERE is `here' for a tactic of the line,
`above' for the one that ended last over a blank line, and `around' for the
innermost one containing PLACE.  ENDED, when non-nil, is a list to take
`above' from instead of TACTICS.  Modelled by `Tuned.LeanLens.pick'."
  (let* ((on-line (seq-filter (lambda (s) (= (nth 0 s) (car place))) tactics))
         (here
          (or (tuned-lean-lens--best
               (lambda (s best)
                 (tuned-lean-lens--lt (tuned-lean-lens--span-start best)
                                      (tuned-lean-lens--span-start s)))
               (seq-filter (lambda (s)
                             (tuned-lean-lens--le (tuned-lean-lens--span-start s)
                                                  place))
                           on-line))
              (tuned-lean-lens--best
               (lambda (s best)
                 (tuned-lean-lens--lt (tuned-lean-lens--span-start s)
                                      (tuned-lean-lens--span-start best)))
               on-line)))
         (above
          (and (not here) blank
               (tuned-lean-lens--best
                (lambda (s best)
                  (let ((a (tuned-lean-lens--span-stop best))
                        (b (tuned-lean-lens--span-stop s)))
                    (or (tuned-lean-lens--lt a b)
                        (and (equal a b)
                             (tuned-lean-lens--lt
                              (tuned-lean-lens--span-start best)
                              (tuned-lean-lens--span-start s))))))
                (seq-filter (lambda (s)
                              (and (tuned-lean-lens--le
                                    (tuned-lean-lens--span-stop s) place)
                                   (<= floor (nth 2 s))))
                            (if ended (car ended) tactics))))))
    (cond
     (here (cons 'here here))
     (above (cons 'above above))
     (t (when-let* ((around
                     (tuned-lean-lens--best
                      (lambda (s best)
                        (tuned-lean-lens--lt (tuned-lean-lens--span-start best)
                                             (tuned-lean-lens--span-start s)))
                      (seq-filter (lambda (s) (tuned-lean-lens--has s place))
                                  tactics))))
          (cons 'around around))))))

(defun tuned-lean-lens--clean (dirty place)
  "Return non-nil when no change since the snapshot precedes PLACE.
DIRTY is the place of the first change, or nil."
  (or (not dirty) (tuned-lean-lens--le place dirty)))

(defun tuned-lean-lens--past (dirty place)
  "Return non-nil when the first change, at DIRTY, is strictly after PLACE.
Ending there is not enough: text typed at its end extends a tactic."
  (or (not dirty) (tuned-lean-lens--lt place dirty)))

(tel-declare tuned-lean-lens--clean
  ((dirty (or null (cons int int))) (place (cons int int))) :returns bool)

(tel-declare tuned-lean-lens--past
  ((dirty (or null (cons int int))) (place (cons int int))) :returns bool)

(tel-type lean-lens-after (member goals stale failed unread))

(defun tuned-lean-lens--after (dirty errors tactic)
  "Return what of TACTIC may be shown, given DIRTY and the ERRORS spans.
`unread': nothing; `stale': the goals before it; `failed': those, and Lean
reported an error in it; `goals': those before and after."
  (cond
   ((not (tuned-lean-lens--clean dirty (tuned-lean-lens--span-start tactic)))
    'unread)
   ((not (tuned-lean-lens--past dirty (tuned-lean-lens--span-stop tactic)))
    'stale)
   ((seq-some (lambda (e) (tuned-lean-lens--meets e tactic)) errors)
    'failed)
   (t 'goals)))

(tel-declare tuned-lean-lens--after
  ((dirty (or null (cons int int)))
   (errors (list (cons int (cons int (cons int (cons int (list int)))))))
   (tactic (cons int (cons int (cons int (cons int (list int)))))))
  :returns lean-lens-after)

(tel-theorem lens-goals-are-current
    ((dirty (or null (cons int int)))
     (errors (list (cons int (cons int (cons int (cons int (list int)))))))
     (tactic (cons int (cons int (cons int (cons int (list int)))))))
  :prop (implies (equal (tuned-lean-lens--after dirty errors tactic) 'goals)
                 :then (and (tuned-lean-lens--past dirty (tuned-lean-lens--span-stop tactic))
                            (forall ((e (cons int (cons int (cons int (cons int (list int)))))))
                              (implies (member e errors)
                                       :then (not (tuned-lean-lens--meets e tactic))))))
  :by ((intro h) (unfold tuned-lean-lens--after :at h) (grind)))

(tel-theorem lens-before-is-current
    ((dirty (or null (cons int int)))
     (errors (list (cons int (cons int (cons int (cons int (list int)))))))
     (tactic (cons int (cons int (cons int (cons int (list int)))))))
  :prop (implies (not (equal (tuned-lean-lens--after dirty errors tactic) 'unread))
                 :then (tuned-lean-lens--clean dirty (tuned-lean-lens--span-start tactic)))
  :by ((intro h) (unfold tuned-lean-lens--after :at h) (grind)))

(defun tuned-lean-lens--internal-p (text)
  "Return non-nil when TEXT has a name of Lean's internals, as `binop%'."
  (and (string-match-p "[[:alpha:]_]%" text) t))

(tel-declare tuned-lean-lens--internal-p ((text string)) :returns bool)

(tel-theorem lens-internal-examples ()
  :prop (and (not (tuned-lean-lens--internal-p "a"))
             (not (tuned-lean-lens--internal-p "binop"))
             (tuned-lean-lens--internal-p "f%")
             (tuned-lean-lens--internal-p "binop%"))
  :by (decide))

(defun tuned-lean-lens--chain (from steps)
  "Return the texts reached from FROM by STEPS, a list of (INPUT . OUTPUT)."
  (let (found)
    (dolist (step steps (nreverse found))
      (when (equal (car step) from)
        (setq from (cdr step))
        (push from found)))))

(tel-declare tuned-lean-lens--chain
  ((from string) (steps (list (cons string string)))) :returns (list string)
  :locals ((found (list string))))

(tel-theorem lens-chain-ignore
    ((a (list (cons string string)))
     (b (list (cons string string)))
     (rest (list (cons string string)))
     (cur string)
     (found (list string)))
  :prop (equal (tuned-lean-lens--chain/dolist-step a rest cur found)
               (tuned-lean-lens--chain/dolist-step b rest cur found))
  :by ((induction rest
         :generalizing (cur found)
         (nil (simp tuned-lean-lens--chain/dolist-step))
         ((cons step more ih)
          (simp tuned-lean-lens--chain/dolist-step)
          (by-cases hc (equal (car step) cur)
            (t (simp hc)
               (exact (apply-fact ih (cdr step) (cons (cdr step) found))))
            (nil (simp hc)
                 (exact (apply-fact ih cur found))))))))

(tel-theorem lens-chain-append
    ((all (list (cons string string)))
     (rest (list (cons string string)))
     (cur string)
     (found (list string)))
  :prop (equal (tuned-lean-lens--chain/dolist-step all rest cur found)
               (append (reverse found)
                       (tuned-lean-lens--chain/dolist-step all rest cur nil)))
  :by ((induction rest
         :generalizing (cur found)
         (nil (simp tuned-lean-lens--chain/dolist-step))
         ((cons step more ih)
          (simp tuned-lean-lens--chain/dolist-step)
          (by-cases hstep (equal (car step) cur)
            (t (simp hstep)
               (rw (apply-fact ih (cdr step) (cons (cdr step) found)))
               (simp (apply-fact List.reverse_cons)
                     (apply-fact List.append_assoc)
                     (apply-fact List.cons_append)
                     (apply-fact List.nil_append))
               (rw (apply-fact ih (cdr step) (list (cdr step))))
               (simp))
            (nil (simp hstep)
                 (exact (apply-fact ih cur found))))))))

(tel-theorem lens-chain-nil ((from string))
  :prop (equal (tuned-lean-lens--chain from nil) nil)
  :by ((unfold tuned-lean-lens--chain)
       (simp tuned-lean-lens--chain/dolist-step)))

(tel-theorem lens-chain-step
    ((from string) (step (cons string string))
     (rest (list (cons string string))))
  :prop (equal (tuned-lean-lens--chain from (cons step rest))
               (if (equal (car step) from)
                   (cons (cdr step) (tuned-lean-lens--chain (cdr step) rest))
                 (tuned-lean-lens--chain from rest)))
  :by ((unfold tuned-lean-lens--chain)
       (by-cases hstep (equal (car step) from)
         (t (simp hstep tuned-lean-lens--chain/dolist-step)
            (rw (lens-chain-append (cons step rest) rest (cdr step) (list (cdr step))))
            (simp (apply-fact List.reverse_singleton)
                  (apply-fact List.singleton_append)
                  (apply-fact List.cons_append)
                  (apply-fact List.nil_append))
            (rw (lens-chain-ignore (cons step rest) rest rest (cdr step) nil)))
         (nil (simp hstep tuned-lean-lens--chain/dolist-step)
              (rw (lens-chain-ignore (cons step rest) rest rest from nil))))))

(defun tuned-lean-lens--shown (chain)
  "Return the texts of CHAIN to show.
Those up to the first internal one, with it; nothing when the first is
already internal, as for a plain operator."
  (if (or (not chain) (tuned-lean-lens--internal-p (car chain)))
      nil
    (let (found done)
      (while (and chain (not done))
        (let ((text (car chain)))
          (setq chain (cdr chain))
          (push text found)
          (when (tuned-lean-lens--internal-p text)
            (setq done t))))
      (nreverse found))))

(tel-declare tuned-lean-lens--shown
  ((chain (list string))) :returns (list string)
  :locals ((found (list string)) (done bool))
  :loops ((while :termination-by (length chain))))

(tel-theorem lens-operator-alone-hidden
    ((o string) (os (list string)))
  :prop (implies (tuned-lean-lens--internal-p o)
                 :then (equal (tuned-lean-lens--shown (cons o os)) nil))
  :by ((intro h) (unfold tuned-lean-lens--shown) (grind)))

(tel-theorem lens-shown-nil ()
  :prop (equal (tuned-lean-lens--shown nil) nil)
  :by ((unfold tuned-lean-lens--shown) (grind)))

(tel-theorem lens-shown-example ()
  :prop (and (equal (tuned-lean-lens--shown (list "a" "b")) (list "a" "b"))
             (equal (tuned-lean-lens--shown (list "a" "f%" "b")) (list "a" "f%"))
             (equal (tuned-lean-lens--shown (list "f%" "a")) nil))
  :by (decide))

(defun tuned-lean-lens--pick-now (place blank floor dirty tactics)
  "As `tuned-lean-lens--pick', for TACTICS of a buffer changed at DIRTY.
Only those starting before the first change have a place that still means
something, and above a blank line only one wholly unchanged is taken.
Modelled by `Tuned.LeanLens.pickNow'."
  (let* ((known (seq-filter (lambda (s)
                              (tuned-lean-lens--clean
                               dirty (tuned-lean-lens--span-start s)))
                            tactics))
         (whole (seq-filter (lambda (s)
                              (tuned-lean-lens--past
                               dirty (tuned-lean-lens--span-stop s)))
                            known)))
    ;; A list in a list, so that an empty one is not taken for none.
    (let ((picked (tuned-lean-lens--pick place blank floor known
                                         (list whole))))
      ;; Nothing around a cursor in text Lean has not read.
      (and (not (and (eq (car picked) 'around)
                     (not (tuned-lean-lens--clean dirty place))))
           picked))))

(defun tuned-lean-lens--pick-macro (place spans)
  "Return the span of SPANS whose expansion to show at PLACE, or nil.
The innermost containing PLACE."
  (tuned-lean-lens--best
   (lambda (s best)
     (let ((a (tuned-lean-lens--span-start best))
           (b (tuned-lean-lens--span-start s)))
       (or (tuned-lean-lens--lt a b)
           (and (equal a b)
                (tuned-lean-lens--lt (tuned-lean-lens--span-stop s)
                                     (tuned-lean-lens--span-stop best))))))
   (seq-filter (lambda (s) (tuned-lean-lens--has s place)) spans)))

(tel-declare tuned-lean-lens--pick-macro
  ((place (cons int int))
   (spans (list (cons int (cons int (cons int (cons int (list int))))))))
  :returns (or null (cons int (cons int (cons int (cons int (list int)))))))

(tel-theorem lens-pick-macro-sound
    ((place (cons int int))
     (spans (list (cons int (cons int (cons int (cons int (list int)))))))
     (m (cons int (cons int (cons int (cons int (list int)))))))
  :prop (implies (equal (tuned-lean-lens--pick-macro place spans) m)
                 :then (and (member m spans)
                            (tuned-lean-lens--has m place)))
  :by ((intro h)
       (unfold tuned-lean-lens--pick-macro :at h)
       (simp :at h)
       (have hm :from
         (lens-best-member
          (lambda (s best)
            (let ((a (tuned-lean-lens--span-start best))
                  (b (tuned-lean-lens--span-start s)))
              (or (tuned-lean-lens--lt a b)
                  (and (equal a b)
                       (tuned-lean-lens--lt (tuned-lean-lens--span-stop s)
                                            (tuned-lean-lens--span-stop best))))))
          (seq-filter (lambda (s) (tuned-lean-lens--has s place)) spans)
          m h))
       (simp (apply-fact List.mem_filter) :at hm)
       (exact hm)))

(defun tuned-lean-lens--block-p (tactic tactics)
  "Return non-nil when TACTIC holds others of TACTICS, as `by' does."
  (seq-some (lambda (s)
              (and (tuned-lean-lens--lt (tuned-lean-lens--span-start tactic)
                                        (tuned-lean-lens--span-start s))
                   (tuned-lean-lens--le (tuned-lean-lens--span-stop s)
                                        (tuned-lean-lens--span-stop tactic))))
            tactics))

(tel-declare tuned-lean-lens--block-p
  ((tactic (cons int (cons int (cons int (cons int (list int))))))
   (tactics (list (cons int (cons int (cons int (cons int (list int))))))))
  :returns bool)

(tel-type lean-lens-result (member hidden same changed))

(defun tuned-lean-lens--result (block before after)
  "Return what to say of the goal lines AFTER a tactic, given those BEFORE.
`hidden' for a BLOCK that leaves none, which says only that the proof is
finished; `same' when it changed nothing; else `changed'."
  (cond ((and block (equal after '("no goals"))) 'hidden)
        ((equal after before) 'same)
        (t 'changed)))

(tel-declare tuned-lean-lens--result
  ((block bool) (before (list string)) (after (list string))) :returns lean-lens-result)

(tel-theorem lens-hidden-iff ((block bool) (before (list string))
                             (after (list string)))
  :prop (iff (equal (tuned-lean-lens--result block before after) 'hidden)
             (and block (equal after (list "no goals"))))
  :by ((unfold tuned-lean-lens--result) (grind)))

(tel-theorem lens-changed-differs ((block bool) (before (list string))
                                  (after (list string)))
  :prop (implies (equal (tuned-lean-lens--result block before after) 'changed)
                 :then (not (equal after before)))
  :by ((intro h) (unfold tuned-lean-lens--result :at h) (grind)))

(tel-theorem lens-same-iff ((block bool) (before (list string))
                           (after (list string)))
  :prop (iff (equal (tuned-lean-lens--result block before after) 'same)
             (and (not (and block (equal after (list "no goals"))))
                  (equal after before)))
  :by ((unfold tuned-lean-lens--result) (grind)))

(defun tuned-lean-lens--verdict (dirty errors decl axioms)
  "Return whether the declaration of the span DECL is proved.
DIRTY and the ERRORS spans are as for `tuned-lean-lens--after', AXIOMS
those it rests on.  `unknown' after an edit, `failed' with an error,
`holed' when a `sorry' is anywhere below, else `proved', or
\(assumes OTHERS) for axioms of its own."
  (cond
   ((not (tuned-lean-lens--past dirty (tuned-lean-lens--span-stop decl)))
    'unknown)
   ((seq-some (lambda (e) (tuned-lean-lens--meets e decl)) errors) 'failed)
   ((member "sorryAx" axioms) 'holed)
   (t (let ((others (seq-remove
                     (lambda (a) (member a '("propext" "Classical.choice" "Quot.sound")))
                     axioms)))
        (if others (list 'assumes others) 'proved)))))

(tel-type lean-lens-verdict-result
  (or proved failed holed unknown (assumes (list string))))

(tel-declare tuned-lean-lens--verdict
  ((dirty (or null (cons int int)))
   (errors (list (cons int (cons int (cons int (cons int (list int)))))))
   (decl (cons int (cons int (cons int (cons int (list int))))))
   (axioms (list string)))
  :returns lean-lens-verdict-result)

(tel-theorem lens-proved-sound
    ((dirty (or null (cons int int)))
     (errors (list (cons int (cons int (cons int (cons int (list int)))))))
     (decl (cons int (cons int (cons int (cons int (list int))))))
     (axioms (list string)))
  :prop (implies (equal (tuned-lean-lens--verdict dirty errors decl axioms) 'proved)
                 :then (and (tuned-lean-lens--past dirty (tuned-lean-lens--span-stop decl))
                            (forall ((e (cons int (cons int (cons int (cons int (list int)))))))
                              (implies (member e errors)
                                       :then (not (tuned-lean-lens--meets e decl))))
                            (not (member "sorryAx" axioms))
                            (forall ((a string))
                              (implies (member a axioms)
                                       :then (member a (list "propext" "Classical.choice" "Quot.sound"))))))
  :by ((intro h) (unfold tuned-lean-lens--verdict :at h) (grind)))

(tel-theorem lens-sorry-never-proved
    ((dirty (or null (cons int int)))
     (errors (list (cons int (cons int (cons int (cons int (list int)))))))
     (decl (cons int (cons int (cons int (cons int (list int))))))
     (axioms (list string)))
  :prop (implies (member "sorryAx" axioms)
                 :then (not (equal (tuned-lean-lens--verdict dirty errors decl axioms)
                                   'proved)))
  :by ((intro h) (unfold tuned-lean-lens--verdict) (grind)))

(defun tuned-lean-lens--declaration (line decls)
  "Return the declaration of DECLS around LINE, or nil.
The widest one, with the axioms of all those around LINE, as a `where'
function lies inside the one it helps."
  (when-let* ((around (seq-filter (lambda (d) (<= (nth 0 d) line (nth 2 d)))
                                  decls)))
    ;; The widest; of those as wide, the one whose name is shortest, the
    ;; type itself and not what Lean makes of it, `casesOn' and its like.
    (let ((widest (tuned-lean-lens--best
                   (lambda (d best)
                     (let ((a (- (nth 2 d) (nth 0 d)))
                           (b (- (nth 2 best) (nth 0 best))))
                       (or (> a b)
                           (and (= a b)
                                (< (length (nth 4 d)) (length (nth 4 best)))))))
                   around)))
      (append (seq-take widest 6)
              (list (delete-dups
                     (mapcan (lambda (d) (copy-sequence (nth 6 d)))
                             around))
                    (nth 7 widest))))))

(defun tuned-lean-lens--statement-shown (has-tactic has-macro has-decl readable)
  "Return non-nil when the statement of the declaration is to be shown.
That is when there is a declaration, neither a tactic nor an expansion
claims the cursor, and the text is as Lean read it."
  (and (not has-tactic) (not has-macro) has-decl readable t))

(tel-declare tuned-lean-lens--statement-shown
  ((has-tactic bool) (has-macro bool) (has-decl bool) (readable bool)) :returns bool)

(tel-theorem lens-statement-only-when-nothing-else
    ((has-tactic bool) (has-macro bool) (has-decl bool) (readable bool))
  :prop (implies (tuned-lean-lens--statement-shown
                  has-tactic has-macro has-decl readable)
                 :then (and (not has-tactic) (not has-macro) has-decl readable))
  :by ((intro h) (unfold tuned-lean-lens--statement-shown :at h) (simp-all)))

(tel-theorem lens-statement-when-nothing-else
    ((has-decl bool) (readable bool))
  :prop (iff (tuned-lean-lens--statement-shown nil nil has-decl readable)
             (and has-decl readable))
  :by ((unfold tuned-lean-lens--statement-shown) (simp-all)))

(defun tuned-lean-lens--closes (verdict decl tactic tactics after)
  "Return non-nil when TACTIC of TACTICS ends the proof of DECL.
VERDICT is that of DECL and AFTER the goal lines it leaves: the declaration
is proved, no goal is left, TACTIC is a single step and not a `by' that
holds them, and no other tactic of it outlasts this one.
Modelled by `Tuned.LeanLens.closes'."
  (and (eq verdict 'proved)
       (equal after '("no goals"))
       (tuned-lean-lens--has decl (tuned-lean-lens--span-start tactic))
       (not (tuned-lean-lens--block-p tactic tactics))
       (not (seq-some
             (lambda (s)
               (and (tuned-lean-lens--has decl (tuned-lean-lens--span-start s))
                    (tuned-lean-lens--lt (tuned-lean-lens--span-stop tactic)
                                         (tuned-lean-lens--span-stop s))))
             tactics))))

(tel-type lean-lens-verdict (member proved failed holed unknown assumes))

(tel-declare tuned-lean-lens--closes
  ((verdict lean-lens-verdict)
   (decl (cons int (cons int (cons int (cons int (list int))))))
   (tactic (cons int (cons int (cons int (cons int (list int))))))
   (tactics (list (cons int (cons int (cons int (cons int (list int)))))))
   (after (list string)))
  :returns bool)
(tel-theorem lens-closes-sound
    ((v lean-lens-verdict)
     (decl (cons int (cons int (cons int (cons int (list int))))))
     (tactic (cons int (cons int (cons int (cons int (list int))))))
     (ts (list (cons int (cons int (cons int (cons int (list int)))))))
     (after (list string)))
  :prop (implies (tuned-lean-lens--closes v decl tactic ts after)
                 :then (and (equal v 'proved)
                            (equal after (list "no goals"))
                            (tuned-lean-lens--has decl (tuned-lean-lens--span-start tactic))
                            (not (tuned-lean-lens--block-p tactic ts))
                            (forall ((s (cons int (cons int (cons int (cons int (list int)))))))
                              (implies (member s ts)
                                       :then (implies (tuned-lean-lens--has decl (tuned-lean-lens--span-start s))
                                                      :then (not (tuned-lean-lens--lt (tuned-lean-lens--span-stop tactic)
                                                                                      (tuned-lean-lens--span-stop s))))))))
  :by ((intro h) (unfold tuned-lean-lens--closes :at h) (grind)))

(tel-theorem lens-place-antisym
    ((a (cons int int)) (b (cons int int)))
  :prop (implies (not (tuned-lean-lens--lt a b))
                 (not (tuned-lean-lens--lt b a))
                 :then (equal a b))
  :by ((intro h1 h2)
       (cases a
         ((cons al ac)
          (cases b
            ((cons bl bc)
             (unfold tuned-lean-lens--lt :at (h1 h2))
             (unfold tuned-lean-lens--le :at (h1 h2))
             (grind)))))))

(tel-theorem lens-one-end
    ((v lean-lens-verdict)
     (decl (cons int (cons int (cons int (cons int (list int))))))
     (tactic (cons int (cons int (cons int (cons int (list int))))))
     (other (cons int (cons int (cons int (cons int (list int))))))
     (ts (list (cons int (cons int (cons int (cons int (list int)))))))
     (a (list string)) (b (list string)))
  :prop (implies (and (tuned-lean-lens--closes v decl tactic ts a)
                      (tuned-lean-lens--closes v decl other ts b)
                      (member tactic ts)
                      (member other ts))
                 :then (equal (tuned-lean-lens--span-stop tactic)
                              (tuned-lean-lens--span-stop other)))
  :by ((intro h)
       (obtain (hc1 hc2 hm1 hm2) h)
       (have ht :from (lens-closes-sound v decl tactic ts a hc1))
       (obtain (ht1 ht2 ht3 ht4 ht5) ht)
       (have hu :from (lens-closes-sound v decl other ts b hc2))
       (obtain (hu1 hu2 hu3 hu4 hu5) hu)
       (have hnot1 :from (apply-fact ht5 other hm2 hu3))
       (have hnot2 :from (apply-fact hu5 tactic hm1 ht3))
       (exact (lens-place-antisym
               (tuned-lean-lens--span-stop tactic)
               (tuned-lean-lens--span-stop other)
               hnot1 hnot2))))
(tel-theorem lens-closes-complete
    ((v lean-lens-verdict)
     (decl (cons int (cons int (cons int (cons int (list int))))))
     (tactic (cons int (cons int (cons int (cons int (list int))))))
     (ts (list (cons int (cons int (cons int (cons int (list int)))))))
     (after (list string)))
  :prop (implies (and (equal v 'proved)
                      (equal after (list "no goals"))
                      (tuned-lean-lens--has decl (tuned-lean-lens--span-start tactic))
                      (not (tuned-lean-lens--block-p tactic ts))
                      (forall ((s (cons int (cons int (cons int (cons int (list int)))))))
                        (implies (member s ts)
                                 :then (not (and (tuned-lean-lens--has decl (tuned-lean-lens--span-start s))
                                                 (tuned-lean-lens--lt (tuned-lean-lens--span-stop tactic)
                                                                      (tuned-lean-lens--span-stop s)))))))
                 :then (tuned-lean-lens--closes v decl tactic ts after))
  :by ((intro h) (unfold tuned-lean-lens--closes) (grind)))

(defun tuned-lean-lens--mark (indent length tactic)
  "Return (FROM . TO), the columns of the line shown that TACTIC takes.
The line has LENGTH characters, INDENT of them cut off.  A tactic that goes
on below is marked to the end."
  (let* ((stop (if (= (nth 2 tactic) (nth 0 tactic)) (nth 3 tactic) length))
         (width (max 0 (- length indent)))
         (from (min (max 0 (- (nth 1 tactic) indent)) width)))
    (cons from (max from (min (max 0 (- stop indent)) width)))))

(tel-declare tuned-lean-lens--mark
  ((indent int) (length int) (tactic (list int)))
  :returns (cons int int)
  :requires (<= 4 (length tactic)))

(tel-theorem lens-mark-within ((indent int) (length int) (tactic (list int)))
  :prop (implies (<= 4 (length tactic))
                 :then (and (<= (car (tuned-lean-lens--mark indent length tactic))
                                (cdr (tuned-lean-lens--mark indent length tactic)))
                            (<= (cdr (tuned-lean-lens--mark indent length tactic))
                                (max 0 (- length indent)))))
  :by ((intro h) (unfold tuned-lean-lens--mark) (grind)))

(tel-theorem lens-mark-exact ((indent int) (length int) (tactic (list int)))
  :prop (implies (and (<= 4 (length tactic))
                      (equal (nth 2 tactic) (nth 0 tactic))
                      (<= indent (nth 1 tactic))
                      (<= (nth 1 tactic) (nth 3 tactic))
                      (<= (nth 3 tactic) length))
                 :then (equal (tuned-lean-lens--mark indent length tactic)
                              (cons (- (nth 1 tactic) indent)
                                    (- (nth 3 tactic) indent))))
  :by ((intro h) (unfold tuned-lean-lens--mark) (grind)))

(tel-theorem lens-mark-below ((indent int) (length int) (tactic (list int)))
  :prop (implies (and (<= 4 (length tactic))
                      (not (equal (nth 2 tactic) (nth 0 tactic))))
                 :then (= (cdr (tuned-lean-lens--mark indent length tactic))
                          (max 0 (- length indent))))
  :by ((intro h) (unfold tuned-lean-lens--mark) (grind)))

(defun tuned-lean-lens--suggestion (tactic suggestions)
  "Return the suggestion of Lean that begins where TACTIC does, or nil.
SUGGESTIONS are (LINE COLUMN TEXT)."
  (let ((found (seq-find (lambda (s)
                           (and (= (car s) (car tactic))
                                (= (cadr s) (cadr tactic))))
                         suggestions)))
    (if found (caddr found) nil)))

(tel-declare tuned-lean-lens--suggestion
  ((tactic (cons int (cons int (list int))))
   (suggestions (list (cons int (cons int (cons string (list string)))))))
  :returns (or null string))

(tel-theorem lens-no-suggestion-elsewhere
    ((tactic (cons int (cons int (list int))))
     (ss (list (cons int (cons int (cons string (list string)))))))
  :prop (implies (forall ((s (cons int (cons int (cons string (list string))))))
                   (implies (member s ss)
                            :then (not (and (= (car s) (car tactic))
                                            (= (cadr s) (cadr tactic))))))
                 :then (equal (tuned-lean-lens--suggestion tactic ss) nil))
  :by ((intro h) (unfold tuned-lean-lens--suggestion) (grind)))

(tel-theorem lens-suggestion-step
    ((s (cons int (cons int (cons string (list string)))))
     (rest (list (cons int (cons int (cons string (list string))))))
     (tactic (cons int (cons int (list int)))))
  :prop (equal (tuned-lean-lens--suggestion tactic (cons s rest))
               (if (and (= (car s) (car tactic)) (= (cadr s) (cadr tactic)))
                   (caddr s)
                 (tuned-lean-lens--suggestion tactic rest)))
  :by ((unfold tuned-lean-lens--suggestion) (grind)))

(tel-theorem lens-suggestion-nil
    ((tactic (cons int (cons int (list int)))))
  :prop (equal (tuned-lean-lens--suggestion tactic nil) nil)
  :by ((unfold tuned-lean-lens--suggestion) (grind)))

(defun tuned-lean-lens--steps (tactic steps)
  "Return the rewrite steps of STEPS that lie inside TACTIC, in order.
STEPS are (L1 C1 L2 C2 RULE GOALS), as `tuned-lean-lens--parse' keeps
them."
  (seq-filter (lambda (step)
                (and (tuned-lean-lens--le (tuned-lean-lens--span-start tactic)
                                         (tuned-lean-lens--span-start step))
                     (tuned-lean-lens--le (tuned-lean-lens--span-stop step)
                                          (tuned-lean-lens--span-stop tactic))))
              steps))

(tel-declare tuned-lean-lens--steps
  ((tactic (cons int (cons int (cons int (cons int (list int))))))
   (steps (list (cons int (cons int (cons int (cons int (list int))))))))
  :returns (list (cons int (cons int (cons int (cons int (list int)))))))

(tel-theorem lens-steps-sound
    ((tactic (cons int (cons int (cons int (cons int (list int))))))
     (ss (list (cons int (cons int (cons int (cons int (list int)))))))
     (s (cons int (cons int (cons int (cons int (list int)))))))
  :prop (implies (member s (tuned-lean-lens--steps tactic ss))
                 :then (and (member s ss)
                            (tuned-lean-lens--le (tuned-lean-lens--span-start tactic)
                                                 (tuned-lean-lens--span-start s))
                            (tuned-lean-lens--le (tuned-lean-lens--span-stop s)
                                                 (tuned-lean-lens--span-stop tactic))))
  :by ((intro h) (unfold tuned-lean-lens--steps :at h) (grind)))

(tel-theorem lens-steps-complete
    ((tactic (cons int (cons int (cons int (cons int (list int))))))
     (ss (list (cons int (cons int (cons int (cons int (list int)))))))
     (s (cons int (cons int (cons int (cons int (list int)))))))
  :prop (implies (and (member s ss)
                      (tuned-lean-lens--le (tuned-lean-lens--span-start tactic)
                                           (tuned-lean-lens--span-start s))
                      (tuned-lean-lens--le (tuned-lean-lens--span-stop s)
                                           (tuned-lean-lens--span-stop tactic)))
                 :then (member s (tuned-lean-lens--steps tactic ss)))
  :by ((intro h) (unfold tuned-lean-lens--steps) (grind)))

(defun tuned-lean-lens--hyp-for (name hypotheses)
  "Return the type of the first of HYPOTHESES that has NAME, or nil.
Each is (NAMES . TYPE)."
  (let ((hypothesis (seq-find (lambda (hypothesis) (member name (car hypothesis)))
                              hypotheses)))
    (and hypothesis (cdr hypothesis))))

(tel-declare tuned-lean-lens--hyp-for
  ((name string)
   (hypotheses (list (cons (list string) string))))
  :returns (or null string))

(tel-theorem lens-hyp-for-sound
    ((name string) (hs (list (cons (list string) string))) (ty string))
  :prop (implies (equal (tuned-lean-lens--hyp-for name hs) ty)
                 :then (exists ((e (cons (list string) string)))
                         (and (member e hs)
                              (member name (car e))
                              (equal (cdr e) ty))))
  :by ((intro h)
       (unfold tuned-lean-lens--hyp-for :at h)
       (cases (seq-find (lambda (p) (member name (car p))) hs) :as hf
         (nil (simp hf :at h))
         ((some e)
          (cases e
            ((cons names val)
             (simp hf :at h)
             (have hmem (member (cons names val) hs)
               :by (exact (apply-fact List.mem_of_find?_eq_some hf)))
             (have hpredraw :from (apply-fact List.find?_some hf))
             (have hpred (member name names)
               :by (exact (apply-fact of_decide_eq_true hpredraw)))
             (exists (cons names val))
             (constructor)
             (exact hmem)
             (constructor)
             (exact hpred)
             (exact h)))))))

(tel-theorem lens-hyp-for-none
    ((name string) (hs (list (cons (list string) string))))
  :prop (implies (forall ((e (cons (list string) string)))
                   (implies (member e hs) :then (not (member name (car e)))))
                 :then (equal (tuned-lean-lens--hyp-for name hs) nil))
  :by ((intro h) (unfold tuned-lean-lens--hyp-for) (grind)))

(defun tuned-lean-lens--local-type (name goals statement)
  "Return the type of NAME among the hypotheses GOALS, else those of STATEMENT.
What a proof introduced hides what the statement said."
  (or (tuned-lean-lens--hyp-for name goals)
      (tuned-lean-lens--hyp-for name statement)))

(tel-declare tuned-lean-lens--local-type
  ((name string)
   (goals (list (cons (list string) string)))
   (statement (list (cons (list string) string))))
  :returns (or null string))

(tel-theorem lens-goals-hide-the-statement
    ((name string) (goals (list (cons (list string) string)))
     (statement (list (cons (list string) string))) (ty string))
  :prop (implies (equal (tuned-lean-lens--hyp-for name goals) ty)
                 :then (equal (tuned-lean-lens--local-type name goals statement) ty))
  :by ((intro h) (unfold tuned-lean-lens--local-type) (simp-all)))

(tel-theorem lens-statement-when-goals-lack
    ((name string) (goals (list (cons (list string) string)))
     (statement (list (cons (list string) string))))
  :prop (implies (equal (tuned-lean-lens--hyp-for name goals) nil)
                 :then (equal (tuned-lean-lens--local-type name goals statement)
                              (tuned-lean-lens--hyp-for name statement)))
  :by ((intro h) (unfold tuned-lean-lens--local-type) (simp-all)))

(defun tuned-lean-lens--hypotheses (text)
  "Return the hypotheses in the goals TEXT, each (NAMES . TYPE).
A line `a b : type' begins one, and a line that begins with blanks goes on
with the one before.  A `case' line and the line of `⊢' are none."
  (let (found)
    (dolist (line (split-string text "\n"))
      (cond
       ((string-match "\\`\\([^ \t:⊢][^:]*?\\) : \\(.*\\)\\'" line)
        ;; Both matches first: `split-string' matches too.
        (let ((names (match-string 1 line))
              (type (match-string 2 line)))
          (unless (string-prefix-p "case " line)
            (push (cons (split-string names) type) found))))
       ((and found (string-match-p "\\`[ \t]+[^ \t⊢]" line))
        (setcdr (car found)
                (concat (cdr (car found)) " " (string-trim line))))))
    (nreverse found)))

(defun tuned-lean-lens--fresh (before after)
  "Return for each line of AFTER whether the lines BEFORE lack it."
  (mapcar (lambda (line) (not (member line before))) after))

(tel-declare tuned-lean-lens--fresh
  ((before (list string)) (after (list string))) :returns (list bool))

(tel-theorem lens-fresh-length ((before (list string)) (after (list string)))
  :prop (= (length (tuned-lean-lens--fresh before after)) (length after))
  :by ((unfold tuned-lean-lens--fresh) (grind)))

(tel-theorem lens-fresh-iff ((before (list string)) (after (list string))
                             (i nat))
  :prop (implies (and (< i (length after))
                      (< i (length (tuned-lean-lens--fresh before after))))
                 :then (iff (nth i (tuned-lean-lens--fresh before after))
                            (not (member (nth i after) before))))
  :by ((intro h) (unfold tuned-lean-lens--fresh) (grind)))

(defun tuned-lean-lens--lower (dirty offset)
  "Return the first change after one at OFFSET, given DIRTY so far."
  (if dirty (min dirty offset) offset))

(defun tuned-lean-lens--step (state event)
  "Return STATE after EVENT.
STATE is a plist: :table is (DATA . DIRTY) of the table shown, :run is
\(GEN . DIRTY) of the Lean run going on, :next the number of the next run,
DIRTY being the offset of the first change since that snapshot.  EVENT is
\(edit OFFSET), (start) or (done GEN DATA), DATA nil for a run that
failed.  Modelled by `Tuned.LeanLens.step'."
  (let ((table (plist-get state :table))
        (run (plist-get state :run))
        (next (or (plist-get state :next) 0)))
    (pcase event
      (`(edit ,offset)
       (list :table (and table (cons (car table) (tuned-lean-lens--lower
                                                  (cdr table) offset)))
             :run (and run (cons (car run) (tuned-lean-lens--lower
                                            (cdr run) offset)))
             :next next))
      (`(start)
       (list :table table :run (cons next nil) :next (1+ next)))
      (`(done ,gen ,data)
       (cond
        ((not (and run (eql (car run) gen))) state)
        (data (list :table (cons data (cdr run)) :run nil :next next))
        (t (list :table table :run nil :next next))))
      (_ state))))

(defun tuned-lean-lens--channels (color)
  "Return the red, green and blue of COLOR, each 0 to 255, or nil."
  (cond
   ((not (stringp color)) nil)
   ((string-match-p "\\`#[[:xdigit:]]\\{6\\}\\'" color)
    (mapcar (lambda (at)
              (string-to-number (substring color at (+ at 2)) 16))
            '(1 3 5)))
   (t (when-let* ((values (color-values color)))
        (mapcar (lambda (v) (/ v 257)) values)))))

(defun tuned-lean-lens--mix (background tint percent)
  "Return the channel TINT laid over BACKGROUND at PERCENT."
  (/ (+ (* background (- 100 percent)) (* tint percent)) 100))

(tel-declare tuned-lean-lens--mix
  ((background nat) (tint nat) (percent nat)) :returns nat
  :requires (<= percent 100))

(tel-theorem lens-mix-between ((background nat) (tint nat) (percent nat))
  :prop (implies (<= percent 100)
                 :then (and (<= (min background tint)
                                (tuned-lean-lens--mix background tint percent))
                            (<= (tuned-lean-lens--mix background tint percent)
                                (max background tint))))
  :by ((intro h)
       (have hsplit-min
           (= (+ (* (min background tint) (- 100 percent))
                 (* (min background tint) percent))
              (* (min background tint) 100))
         :by ((rw (<- (apply-fact Nat.mul_add)))
              (rw (apply-fact Nat.sub_add_cancel h))))
       (have hsplit-max
           (= (+ (* (max background tint) (- 100 percent))
                 (* (max background tint) percent))
              (* (max background tint) 100))
         :by ((rw (<- (apply-fact Nat.mul_add)))
              (rw (apply-fact Nat.sub_add_cancel h))))
       (unfold tuned-lean-lens--mix)
       (have hpos (> 100 0) :by (decide))
       (constructor)
       (goal
        (rw (apply-fact Nat.le_div_iff_mul_le hpos))
        (rw (<- hsplit-min))
        (exact (apply-fact Nat.add_le_add
                 (apply-fact Nat.mul_le_mul_right (- 100 percent)
                             (apply-fact Nat.min_le_left background tint))
                 (apply-fact Nat.mul_le_mul_right percent
                             (apply-fact Nat.min_le_right background tint)))))
       (goal
        (apply (apply-fact Nat.div_le_of_le_mul))
        (rw (apply-fact Nat.mul_comm 100) (<- hsplit-max))
        (exact (apply-fact Nat.add_le_add
                 (apply-fact Nat.mul_le_mul_right (- 100 percent)
                             (apply-fact Nat.le_max_left background tint))
                 (apply-fact Nat.mul_le_mul_right percent
                             (apply-fact Nat.le_max_right background tint)))))))

(defun tuned-lean-lens--paint ()
  "Give the faces of the goals backgrounds that suit the theme.
Without a background color to start from, as in some terminals, they keep
what they have."
  (when-let* ((base (tuned-lean-lens--channels
                     (face-background 'default nil t))))
    (pcase-dolist (`(,face ,hue ,percent) tuned-lean-lens-tints)
      (let ((color (apply #'format "#%02x%02x%02x"
                          (cl-mapcar (lambda (b tint)
                                       (tuned-lean-lens--mix b tint percent))
                                     base
                                     (tuned-lean-lens--channels hue)))))
        (unless (equal color (face-attribute face :background))
          (set-face-attribute face nil :background color))))))

;; ============================================================
;; The table
;; ============================================================

(defconst tuned-lean-lens--wrappers
  '("null" "Lean.Parser.Tactic.tacticSeq"
    "Lean.Parser.Tactic.tacticSeq1Indented"
    "Lean.Parser.Tactic.tacticSeqBracketed")
  "Syntax kinds that only group tactics.")

(defun tuned-lean-lens--goal-lines (text)
  "Return the lines of the goals TEXT."
  (split-string (string-trim text) "\n"))

(defun tuned-lean-lens--parse (text)
  "Return the table TEXT holds, or nil when it is not complete.
The plist: :suggestions, each (L1 C1 TEXT); :steps, each
\(L1 C1 L2 C2 RULE GOALS); :decls, each
\(L1 C1 L2 C2 NAME THEOREM AXIOMS STATEMENT); :tactics, each
\(L1 C1 L2 C2 BEFORE AFTER); :macros, each
\(L1 C1 L2 C2 SOURCE STEPS...) with the texts to show; :errors, each
\(L1 C1 L2 C2 MESSAGE)."
  (let (tactics macros errors decls suggestions steps complete)
    (dolist (line (split-string text "\n" t))
      (pcase (ignore-errors
               (json-parse-string line :array-type 'list))
        (`("t" ,kind ,l1 ,c1 ,l2 ,c2 ,before ,after)
         (unless (member kind tuned-lean-lens--wrappers)
           (push (list l1 c1 l2 c2 before after) tactics)))
        (`("m" ,written ,l1 ,c1 ,l2 ,c2 ,from ,to)
         (push (list written (list l1 c1 l2 c2) from to) macros))
        (`("e" ,l1 ,c1 ,l2 ,c2 ,message)
         (push (list l1 c1 l2 c2 message) errors))
        (`("d" ,name ,theorem ,l1 ,c1 ,l2 ,c2 ,axioms . ,statement)
         (push (list l1 c1 l2 c2 name (eql theorem 1) axioms
                     (or (car statement) ""))
               decls))
        (`("s" ,l1 ,c1 ,_ ,_ ,text)
         (push (list l1 c1 text) suggestions))
        (`("r" ,l1 ,c1 ,l2 ,c2 ,rule ,goals)
         (push (list l1 c1 l2 c2 rule goals) steps))
        (`("end") (setq complete t))))
    (when complete
      (list :tactics (nreverse tactics)
            :macros (tuned-lean-lens--chains (nreverse macros))
            :errors (nreverse errors)
            :decls (nreverse decls)
            :suggestions (nreverse suggestions)
            :steps (nreverse steps)))))

(defun tuned-lean-lens--chains (rows)
  "Return (L1 C1 L2 C2 SOURCE STEPS...) for the expansions of ROWS.
ROWS are (WRITTEN SPAN FROM TO) in Lean's order.  A chain starts at text
the user wrote, a quotation aside, once for each span, and follows the rows
of its span."
  (let ((of-span (make-hash-table :test #'equal))
        (seen (make-hash-table :test #'equal))
        found)
    (dolist (row (reverse rows))
      (pcase-let ((`(,_ ,span ,from ,to) row))
        (push (cons from to) (gethash span of-span))))
    (dolist (row rows (nreverse found))
      (pcase-let ((`(,written ,span ,from ,_) row))
        ;; A quotation only expands to the code that builds its syntax.
        (when (and (eql written 1) (not (gethash span seen))
                   (not (string-prefix-p "`(" from)))
          (when-let* ((shown (tuned-lean-lens--shown
                              (tuned-lean-lens--chain
                               from (gethash span of-span)))))
            (puthash span t seen)
            (push (append span (cons from shown)) found)))))))

;; ============================================================
;; The text of the window
;; ============================================================

(defun tuned-lean-lens--colored (lines)
  "Return LINES colored as Lean source."
  (if (not lines)
      nil
    (with-current-buffer (get-buffer-create " *lean-lens-colors*")
      (unless font-lock-defaults
        (tuned-lean--use-syntax)
        (tuned-lean--use-font-lock))
      (erase-buffer)
      (insert (string-join lines "\n"))
      (font-lock-ensure)
      (split-string (buffer-string) "\n"))))

(defun tuned-lean-lens--block (lines &optional fresh)
  "Return LINES indented, marking those FRESH says are new."
  (mapconcat (lambda (line)
               (let ((text (propertize (concat "  " line "\n")
                                       'wrap-prefix "      ")))
                 (when (pop fresh)
                   ;; Under the colors of the syntax, not over them.
                   (add-face-text-property
                    0 (length text) 'tuned-lean-lens-new t text))
                 text))
             lines ""))

(defconst tuned-lean-lens--roles
  '(prove before after next suggestion rewrite expansion)
  "What a section of the window says; each is its own kind, folded alone.
`prove' is what is to be proved, from the statement or from the `by'.
`next' is where to go on, the goals after the tactic above a blank line.
`rewrite' is what each rule of a `rw' did, with the goals after it.
Modelled by `Tuned.LeanLens.Role'.")

(defun tuned-lean-lens--role-kind (role)
  "Return the kind of the sections that say ROLE, which is ROLE itself.
Signal an error for what is no role, so that a kind cannot be misspelled."
  (unless (memq role tuned-lean-lens--roles)
    (error "Not a role of a section of the Lean lens: %S" role))
  role)

(defun tuned-lean-lens--kind (kind text)
  "Return TEXT as a section of KIND, which TAB folds."
  (let ((text (copy-sequence text)))
    (put-text-property 0 (length text) 'tuned-lean-lens-section
                       (tuned-lean-lens--role-kind kind) text)
    text))

(defun tuned-lean-lens--section (face text &optional kind)
  "Return TEXT on the background of FACE, to the edge of the window.
With KIND, the text is a section of that kind, which TAB folds."
  (let ((text (copy-sequence text))
        (at 0))
    (when kind
      (put-text-property 0 (length text) 'tuned-lean-lens-section
                         (tuned-lean-lens--role-kind kind) text))
    ;; Under the faces already there.
    (add-face-text-property 0 (length text) face t text)
    ;; A wrapped line keeps the background in its indentation too.
    (while (< at (length text))
      (let ((end (next-single-property-change at 'wrap-prefix text
                                              (length text))))
        (when (get-text-property at 'wrap-prefix text)
          (put-text-property at end 'wrap-prefix
                             (propertize "      " 'face face) text))
        (setq at end)))
    text))

(defun tuned-lean-lens--title (text)
  "Return TEXT as a heading."
  (concat (propertize text 'face 'bold) "\n"))

(defun tuned-lean-lens--note (text)
  "Return TEXT as a remark."
  (concat (propertize text 'face 'shadow) "\n"))

(defun tuned-lean-lens--short (name)
  "Return NAME without its namespaces, as the source most often writes it."
  (or (car (last (tuned-lean--name-parts name))) name))

(defun tuned-lean-lens--verdict-text (decl dirty errors)
  "Return the line that says what DECL lacks, given DIRTY and ERRORS.
Nothing for a proved one: the words where its proof ends say that."
  (if (not decl)
      ""
    (pcase-let* ((`(,_ ,_ ,_ ,_ ,full ,theorem ,axioms) decl)
                 (name (tuned-lean-lens--short full))
                 (`(,text . ,face)
                  (pcase (tuned-lean-lens--verdict dirty errors decl axioms)
                    ('unknown
                     (cons (format "Edited; save to check %s." name) 'shadow))
                    ('failed
                     (cons (format "✗ %s has errors." name) 'error))
                    ('holed
                     (cons (format "✗ %s is not %s: it rests on sorry."
                                   name (if theorem "proved" "complete"))
                           'error))
                    (`(assumes ,others)
                     (cons (format "! %s also rests on: %s" name
                                   (string-join others ", "))
                           'warning)))))
      (if text
          (concat (propertize text 'face face) "\n\n")
        ""))))

(defun tuned-lean-lens--end-text (picked dirty errors table)
  "Return the words for the tactic PICKED when it ends a theorem of TABLE."
  (let* ((tactic (cdr picked))
         (decl (and tactic (tuned-lean-lens--declaration
                            (nth 0 tactic) (plist-get table :decls)))))
    (if (and decl
             (nth 5 decl)             ; a theorem
             (eq (tuned-lean-lens--after dirty errors tactic) 'goals)
             (tuned-lean-lens--closes
              (tuned-lean-lens--verdict dirty errors decl (nth 6 decl))
              decl tactic (plist-get table :tactics)
              (tuned-lean-lens--goal-lines (nth 5 tactic))))
        (concat "\n" (tuned-lean-lens--section
                      'tuned-lean-lens-new
                      (propertize
                       (format "✓ Proof complete: %s\n"
                               (tuned-lean-lens--short (nth 4 decl)))
                       'face 'success)))
      "")))

(defun tuned-lean-lens--line-text (tactic text)
  "Return the source line TEXT of TACTIC, the tactic marked in it."
  (if (not text)
      ""
    (let* ((indent (or (string-match "[^ \t]" text) (length text)))
           (line (car (tuned-lean-lens--colored
                       (list (substring text indent)))))
           (mark (tuned-lean-lens--mark indent (length text) tactic))
           (number (propertize (format "%d  " (nth 0 tactic)) 'face 'shadow))
           (shown (concat number line
                          (and (/= (nth 0 tactic) (nth 2 tactic)) " …")
                          "\n")))
      (add-face-text-property (+ (length number) (car mark))
                              (+ (length number) (cdr mark))
                              'tuned-lean-lens-tactic nil shown)
      (put-text-property 0 (length shown) 'wrap-prefix "      " shown)
      (concat (tuned-lean-lens--section 'tuned-lean-lens-line shown) "\n"))))

(defun tuned-lean-lens--statement-text (decl line)
  "Return the section that says what DECL says, its hypotheses and claim.
LINE is where the cursor is.  A theorem says what is to be proved, as the
`by' of its proof does, and the title is the same; another declaration says
its signature."
  (let ((lines (tuned-lean-lens--goal-lines (or (nth 7 decl) ""))))
    (if (equal lines '(""))
        ""
      (tuned-lean-lens--section
       'tuned-lean-lens-before
       (concat (tuned-lean-lens--title
                (format "%s (line %d)" (if (nth 5 decl) "To prove" "Signature")
                        line))
               (tuned-lean-lens--block (tuned-lean-lens--colored lines)))
       'prove))))

;; The pieces below are modelled by `Tuned.LeanLensOmega' in lean/Tuned/LeanLensOmega.lean;
;; each says which function it is, and `tuned-check' runs the model against it.

(defun tuned-lean-lens--groups (cont lines)
  "Return LINES grouped, each with the lines after it that CONT says go on.
CONT is called with a line; the first line starts a group whatever it is.
Modelled by `Tuned.LeanLensOmega.groups'."
  (let (groups)
    (dolist (line lines)
      (if (and groups (funcall cont line))
          (setcar groups (append (car groups) (list line)))
        (push (list line) groups)))
    (nreverse groups)))

(defun tuned-lean-lens--split-top (text)
  "Return TEXT split at the commas that are not inside brackets, trimmed.
Nothing for a text that is blank.  Modelled by `Tuned.LeanLensOmega.splitTop'."
  (unless (string-empty-p (string-trim text))
    (let ((depth 0) (start 0) parts)
      (dotimes (i (length text))
        (pcase (aref text i)
          ((or ?\( ?\[ ?\{) (cl-incf depth))
          ((or ?\) ?\] ?\}) (cl-decf depth))
          (?, (when (zerop depth)
                (push (string-trim (substring text start i)) parts)
                (setq start (1+ i))))))
      (nreverse (cons (string-trim (substring text start)) parts)))))

(defun tuned-lean-lens--terms (coefficients atoms constant)
  "Return the terms of COEFFICIENTS times ATOMS and CONSTANT, as (COEF . ATOM).
The atoms with a coefficient that is not zero, then the constant when it is
not zero, whose atom is nil.  Modelled by `Tuned.LeanLensOmega.terms'."
  (let (terms)
    (cl-mapc (lambda (c atom)
               (unless (zerop c) (push (cons c atom) terms)))
             coefficients atoms)
    (when (and constant (not (zerop constant)))
      (push (cons constant nil) terms))
    (nreverse terms)))

(defun tuned-lean-lens--render (terms)
  "Return TERMS as text: the first sign before it, the others between.
Modelled by `Tuned.LeanLensOmega.render'."
  (if (null terms)
      "0"
    (let ((size (lambda (term)
                  (let ((magnitude (abs (car term))))
                    (cond ((null (cdr term)) (number-to-string magnitude))
                          ((= magnitude 1) (cdr term))
                          (t (format "%d·%s" magnitude (cdr term))))))))
      (concat (if (< (car (car terms)) 0) "-" "")
              (funcall size (car terms))
              (mapconcat (lambda (term)
                           (concat (if (< (car term) 0) " - " " + ")
                                   (funcall size term)))
                         (cdr terms) "")))))

(defun tuned-lean-lens--linear (coefficients atoms &optional constant)
  "Return the form COEFFICIENTS times ATOMS, and CONSTANT, as text.
Modelled by `Tuned.LeanLensOmega.linear'."
  (tuned-lean-lens--render
   (tuned-lean-lens--terms coefficients atoms constant)))

(defun tuned-lean-lens--omega-constraint (text atoms)
  "Return the constraint TEXT, as Lean writes it over x1, x2, ..., over ATOMS.
TEXT is like `5 + -1 * x1 + 1 * x2 ≥ 0'; nil for what is not one.
Modelled by `Tuned.LeanLensOmega.constraint'."
  (when (string-match "\\`\\(.*\\) \\([≥=]\\) 0\\'" text)
    (let* ((relation (match-string 2 text))
           (terms (split-string (match-string 1 text) " \\+ "))
           (coefficients (make-list (length atoms) 0))
           (constant 0))
      (dolist (term terms)
        (if (string-match "\\`\\(-?[0-9]+\\) \\* x\\([0-9]+\\)\\'" term)
            (let ((at (1- (string-to-number (match-string 2 term)))))
              (when (< -1 at (length atoms))
                (setf (nth at coefficients)
                      (string-to-number (match-string 1 term)))))
          (setq constant (string-to-number term))))
      (format "%s %s 0" (tuned-lean-lens--linear coefficients atoms constant)
              relation))))

(defun tuned-lean-lens--omega-vectors (line atoms)
  "Return LINE with each vector like [1, -1] written over ATOMS.
Modelled by `Tuned.LeanLensOmega.vectors'."
  (let ((start 0) (out ""))
    (while (string-match "\\[\\([-0-9, ]+\\)\\] ∈" line start)
      (let* ((before (substring line start (match-beginning 0)))
             (vector (match-string 1 line))
             (numbers (progn (setq start (match-end 0))
                             (mapcar #'string-to-number
                                     (split-string vector ", ")))))
        (setq out (concat out before
                          (tuned-lean-lens--linear numbers atoms) " ∈"))))
    (concat out (substring line start))))

(defun tuned-lean-lens--omega-facts (line)
  "Return LINE with each `assumption N' as `fact ❹', and the numbers it names.
Modelled by `Tuned.LeanLensOmega.factsOf'."
  (let ((start 0) (out "") used)
    (while (string-match "assumption \\([0-9]+\\)" line start)
      (let ((n (string-to-number (match-string 1 line)))
            (before (substring line start (match-beginning 0))))
        (setq start (match-end 0))
        (push n used)
        (setq out (concat out before "fact "
                          (tuned-lean-lens--number (1+ n))))))
    (cons (concat out (substring line start)) (nreverse used))))

(defun tuned-lean-lens--omega-gather (more)
  "Return the lines MORE that go on from a line, as one text after a space.
Modelled by `Tuned.LeanLensOmega.gather'."
  (let ((joined (string-join (mapcar #'string-trim more) " ")))
    (if (string-empty-p joined) "" (concat " " joined))))

(defun tuned-lean-lens--omega-atoms (more)
  "Return (ATOMS) for the first of the lines MORE that has them, or nil.
A list Lean broke over lines is read whole.  Modelled by
`Tuned.LeanLensOmega.atomsOf'."
  (let (found)
    (while (and more (not found))
      (let ((text (string-trim (pop more))))
        (when (string-prefix-p "Atoms: [" text)
          (while (and more (not (string-suffix-p "]" text)))
            (setq text (concat text " " (string-trim (pop more)))))
          (setq found
                (if (string-suffix-p "]" text)
                    (list (tuned-lean-lens--split-top
                           (substring text 8 (1- (length text)))))
                  'none)))))
    (and (consp found) found)))

(defun tuned-lean-lens--omega-plain-p (atoms)
  "Non-nil when ATOMS are short enough to write in every line.
Modelled by `Tuned.LeanLensOmega.plainAtoms'."
  (seq-every-p (lambda (atom)
                 (and (<= (length atom) 12) (not (string-match-p " " atom))))
               atoms))

(defun tuned-lean-lens--enter (column stack facts)
  "Return (STACK . FACTS) after a line at COLUMN.
STACK has the levels of the trace, the deepest first, each (COLUMN . LENGTH)
with the number of facts there were when it began.  The levels deeper than
COLUMN are left, forgetting the facts they added; a line deeper than the
level it is in begins a new one.  Modelled by `Tuned.LeanLensOmega.enter'."
  (while (and stack (< column (car (car stack))))
    (setq facts (seq-take facts (cdr (car stack)))
          stack (cdr stack)))
  (if (or (null stack) (< (car (car stack)) column))
      (cons (cons (cons column (length facts)) stack) facts)
    (cons stack facts)))

(tel-declare tuned-lean-lens--enter
  ((column nat) (stack (list (cons nat nat))) (facts (list string)))
  :returns (cons (list (cons nat nat)) (list string))
  :loops ((while :termination-by (length stack))))

(tel-theorem lens-enter-facts-prefix
  ((column nat) (stack (list (cons nat nat))) (facts (list string)))
  :prop (tel-prefix-p (cdr (tuned-lean-lens--enter column stack facts)) facts)
  :by ((simp tuned-lean-lens--enter)
       (fun-induction (tuned-lean-lens--enter/while column stack facts))
       (all-goals (grind tel-prefix-p))))

(tel-theorem lens-enter-sorted
  ((column nat) (stack (list (cons nat nat))) (facts (list string)))
  :prop (implies (tel-sorted-p (lambda (a b) (< (car b) (car a))) stack)
                 :then (tel-sorted-p (lambda (a b) (< (car b) (car a)))
                                 (car (tuned-lean-lens--enter column stack facts))))
  :by ((unfold tuned-lean-lens--enter)
       (induction stack
         :generalizing (facts)
         (nil (intro h)
              (rw (apply-fact "«tuned-lean-lens--enter/while».eq_def"))
              (simp))
         ((cons top rest ih)
          (intro h)
          (rw (apply-fact "«tuned-lean-lens--enter/while».eq_def"))
          (simp)
          (by-cases hstep (< column (car top))
            (t (simp hstep)
               (obtain (hhead htail) (apply-fact List.pairwise_cons.mp h))
               (exact (apply-fact ih (seq-take facts (cdr top)) htail)))
            (nil (by-cases hpush (< (car top) column)
                   (t (simp hstep hpush)
                      (simp :at h)
                      (obtain (htop hrest) h)
                      (grind))
                   (nil (simp hstep hpush)
                        (simpa :using h)))))))))

(tel-theorem lens-enter-case-forgotten
  ((c1 nat) (c2 nat) (l (cons nat nat)) (ls (list (cons nat nat)))
   (f (list string)) (g (list string)))
  :prop (implies (and (<= (car l) c1) (< c1 c2))
                 :then (equal (cdr (tuned-lean-lens--enter c1
                                    (car (tuned-lean-lens--enter c2 (cons l ls) f))
                                    (append (cdr (tuned-lean-lens--enter c2 (cons l ls) f)) g)))
                              f))
  :by ((intro h)
       (obtain (hl h12) h)
       (unfold tuned-lean-lens--enter)
       (have hlc (< (car l) c2) :by (omega))
       (have h2 (equal (tuned-lean-lens--enter/while c2 (cons l ls) f)
                       (cons (cons (cons c2 (length f)) (cons l ls)) f))
         :by ((rw (apply-fact "«tuned-lean-lens--enter/while».eq_def"))
              (have hnlt (not (< c2 (car l))) :by (omega))
              (simp hnlt hlc)))
       (rw h2)
       (rw (apply-fact "«tuned-lean-lens--enter/while».eq_def"))
       (simp (apply-fact List.cons_ne_nil)
             (apply-fact List.headD_cons)
             (apply-fact List.tail_cons))
       (rw (if-pos h12))
       (rw (apply-fact "«tuned-lean-lens--enter/while».eq_def"))
       (simp hl (apply-fact List.cons_ne_nil)
                (apply-fact List.headD_cons)
                (apply-fact List.tail_cons))
       (have hno1 (not (< c1 (car l))) :by (omega))
       (rw (if-neg hno1))
       (by-cases hlt (< (car l) c1)
         (t (rw (if-pos hlt)))
         (nil (rw (if-neg hlt))))))

(defun tuned-lean-lens--omega-text-of (trace)
  "Return the lines that say what `omega' did, from its TRACE, or nil.
Lean's trace lists the facts it added, the atoms, and the combination of
the facts that is impossible, for each goal and each case it split.  The
facts are numbered as the rewrite steps are, and each combination is
written over the atoms, with the facts it used above it.  Modelled by
`Tuned.LeanLensOmega.omegaText'."
  (let (facts atoms shown stack out)
    (dolist (record
             (tuned-lean-lens--groups
              (lambda (line)
                (not (string-prefix-p "[omega]" (string-trim line))))
              (split-string trace "\n")))
      (let* ((raw (car record))
             (more (cdr record))
             (text (string-trim raw))
             (column (- (length raw) (length (string-trim-left raw)))))
        (when (string-prefix-p "[omega]" text)
          (let ((entered (tuned-lean-lens--enter column stack facts)))
            (setq stack (car entered) facts (cdr entered))))
        (cond
         ((string-prefix-p "[omega] analyzing " text)
          (setq facts nil atoms nil shown nil
                stack (list (cons column 0)))
          (when out (setq out (append out (list "")))))
         ((string-prefix-p "[omega] Adding proof of " text)
          (setq facts (append facts (list (substring text 24)))))
         ((string-prefix-p "[omega] Case splitting on " text)
          nil)
         ((and (string-prefix-p "[omega] " text)
               (string-match-p "Assuming fact:" (substring text 8)))
          (setq out (append out (list (concat (make-string column ?\s) "case"
                                              (tuned-lean-lens--omega-gather
                                               more))))))
         ((string-prefix-p "[omega] Justification:" text)
          (let* ((plain (tuned-lean-lens--omega-plain-p atoms))
                 (names (if plain atoms
                          (let ((n 0))
                            (mapcar (lambda (_) (format "x%d" (cl-incf n)))
                                    atoms))))
                 (margin (apply #'min 99
                                (mapcar (lambda (line)
                                          (- (length line)
                                             (length (string-trim-left line))))
                                        more)))
                 (rows (mapcar
                        (lambda (line)
                          (tuned-lean-lens--omega-facts
                           (tuned-lean-lens--omega-vectors
                            (concat "  " (string-trim-right
                                          (substring line margin)))
                            names)))
                        more))
                 (used (sort (delete-dups (apply #'append (mapcar #'cdr rows)))
                             #'<))
                 (pad (make-string column ?\s)))
            (cond
             ((equal atoms shown) nil)
             (plain
              (setq out (append out (list (concat pad "Atoms  "
                                                  (string-join atoms ", "))))))
             (t
              ;; Names too long to write in every line stand for x1, x2, ...
              (setq out (append out (list (concat pad "Atoms"))))
              (cl-mapc (lambda (name atom)
                         (setq out (append out (list (format "%s  %s = %s"
                                                             pad name atom)))))
                       names atoms)))
            (setq shown atoms)
            (dolist (n used)
              (setq out
                    (append out
                            (list (format "%s%s %s" pad
                                          (tuned-lean-lens--number (1+ n))
                                          (or (and (< n (length facts))
                                                   (tuned-lean-lens--omega-constraint
                                                    (nth n facts) names))
                                              "?"))))))
            (setq out (append out (list (concat pad "Impossible:"))))
            (dolist (row rows)
              (setq out (append out (list (concat pad (car row)))))))))
        (let ((found (tuned-lean-lens--omega-atoms more)))
          (when found (setq atoms (car found))))))
    (and out (concat (string-join out "\n") "\n"))))

(defun tuned-lean-lens--suggestion-text (tactic suggestions)
  "Return the section of what Lean suggests for TACTIC, nil for nothing."
  (when-let* ((raw (tuned-lean-lens--suggestion tactic suggestions)))
    (let* ((omega (string-prefix-p "[omega]" raw))
           (text (if omega (tuned-lean-lens--omega-text-of raw) raw)))
      (when text
        (concat
         "\n"
         (tuned-lean-lens--section
          'tuned-lean-lens-after
          (concat (tuned-lean-lens--title
                   (cond (omega "Omega")
                         ((string-match-p "\\`\\(?:simp\\|dsimp\\|simpa\\)" text)
                          "Simp used")
                         (t "Suggestion")))
                  (tuned-lean-lens--block
                   (tuned-lean-lens--colored (split-string text "\n" t))))
          'suggestion))))))

(defun tuned-lean-lens--entries (lines)
  "Return LINES grouped, each line with the indented lines that go on from it.
Modelled by `Tuned.LeanLensOmega.groups'."
  (tuned-lean-lens--groups (lambda (line) (string-match-p "\\`[ \t]" line))
                           lines))

(defun tuned-lean-lens--differing (previous lines)
  "Return the entries of LINES that PREVIOUS lacks, as lines, whole.
All of LINES when PREVIOUS lacks none of them."
  (let* ((old (mapcar #'identity (tuned-lean-lens--entries previous)))
         (groups (tuned-lean-lens--entries lines))
         (new (seq-remove (lambda (group) (member group old)) groups)))
    (apply #'append (or new groups))))

(defconst tuned-lean-lens--digits "❶❷❸❹❺❻❼❽❾"
  "The characters that stand for the numbers 1 to 9, as in the mode line.")

(defun tuned-lean-lens--number (n)
  "Return N as a step number: ❶ when the display has it, else (N)."
  (let ((digit (and (< 0 n (1+ (length tuned-lean-lens--digits)))
                    (aref tuned-lean-lens--digits (1- n)))))
    (if (and digit (char-displayable-p digit))
        (string digit)
      (format "(%d)" n))))

(defun tuned-lean-lens--steps-text (tactic steps)
  "Return the section of the rewrite STEPS of TACTIC, nil for none.
Each step is numbered, shows its rule and what it changed in the goals, so a
hypothesis that did not change is not said again, nor is a goal broken
over several lines said by its first line only.  A blank line follows."
  (when-let* ((found (tuned-lean-lens--steps tactic steps)))
    (let ((previous (tuned-lean-lens--goal-lines (nth 4 tactic)))
          (number 0))
      (concat
       (tuned-lean-lens--section
        'tuned-lean-lens-after
        (concat
         (tuned-lean-lens--title "Rewrite steps")
         (mapconcat
          (lambda (step)
            (let* ((goals (tuned-lean-lens--goal-lines (nth 5 step)))
                   (shown (tuned-lean-lens--differing previous goals)))
              (prog1
                  (concat
                   (propertize (format "  rewrite %s %s\n"
                                       (tuned-lean-lens--number
                                        (cl-incf number))
                                       (nth 4 step))
                               'face 'bold 'wrap-prefix "      ")
                   (tuned-lean-lens--block
                    (tuned-lean-lens--colored shown)
                    (mapcar (lambda (_) t) shown)))
                (setq previous goals))))
          ;; A blank line between the steps, none after the last.
          found "\n"))
        'rewrite)
       "\n"))))

(defun tuned-lean-lens--errors-text (errors)
  "Return the section of ERRORS."
  (if (not errors)
      ""
    (concat (propertize "Error\n" 'face 'error)
            (mapconcat (lambda (e)
                         (tuned-lean-lens--block
                          (split-string (nth 4 e) "\n")))
                       errors "")
            "\n")))

(defun tuned-lean-lens--macro-text (macro)
  "Return the section of the expansion MACRO, nil for none."
  (if (not macro)
      ""
    (let ((steps (nthcdr 5 macro)))
      (tuned-lean-lens--kind
       'expansion
       (concat
       (tuned-lean-lens--title "Expansion")
       (tuned-lean-lens--block
        (tuned-lean-lens--colored (split-string (nth 4 macro) "\n" t)))
       (mapconcat (lambda (step)
                    (let ((lines (tuned-lean-lens--colored
                                  (split-string step "\n" t))))
                      (concat "→ " (car lines) "\n"
                              (tuned-lean-lens--block (cdr lines)))))
                  steps "")
       "\n")))))

(tel-type lean-lens-part (member prove before steps suggestion after next note failed))

(defun tuned-lean-lens--layout (above state result steps said)
  "Return the parts of the text of a tactic, in order.
ABOVE is non-nil for a tactic above the cursor, STATE what of it may be shown
\(`tuned-lean-lens--after'), RESULT what it says of the goals
\(`tuned-lean-lens--result'), STEPS and SAID whether there are steps of a `rw'
and words of Lean for it.  The parts are `prove', `before', `steps',
`suggestion', `after', `next', `note' and `failed'.  Modelled by
`Tuned.LeanLensOmega.layout'."
  (cond
   ((eq state 'unread) '(note))
   ((and above (eq state 'goals)) (cons 'next (and said '(suggestion))))
   (t
    (cons (if (and (eq state 'goals) (eq result 'hidden)) 'prove 'before)
          (pcase state
            ('stale '(note))
            ('failed '(failed))
            (_ (let ((sug (and said '(suggestion)))
                     (stp (and steps '(steps))))
                 (pcase result
                   ('hidden (append stp sug))
                   ('same (cons 'note sug))
                   (_ (append stp sug '(after)))))))))))

(tel-declare tuned-lean-lens--layout
  ((above bool) (state lean-lens-after) (result lean-lens-result)
   (steps bool) (said bool))
  :returns (list lean-lens-part))

(tel-theorem lens-layout-no-duplicate
  ((above bool) (state lean-lens-after) (result lean-lens-result)
   (steps bool) (said bool))
  :prop (tel-nodup-p (tuned-lean-lens--layout above state result steps said))
  :by ((unfold tuned-lean-lens--layout) (grind tel-nodup-p)))

(tel-theorem lens-layout-suggestion-needs-goals
  ((above bool) (state lean-lens-after) (result lean-lens-result)
   (steps bool) (said bool))
  :prop (implies (member 'suggestion
                         (tuned-lean-lens--layout above state result steps said))
                 :then (and (equal state 'goals) said))
  :by ((intro h)
       (unfold tuned-lean-lens--layout :at h)
       (cases state
         (goals (grind))
         (stale (grind))
         (failed (grind))
         (unread (grind)))))

(tel-theorem lens-layout-after-needs-change
  ((above bool) (state lean-lens-after) (result lean-lens-result)
   (steps bool) (said bool))
  :prop (implies (member 'after
                         (tuned-lean-lens--layout above state result steps said))
                 :then (and (equal state 'goals) (equal result 'changed)))
  :by ((intro h)
       (unfold tuned-lean-lens--layout :at h)
       (cases state
         (goals (cases result
                  (hidden (grind))
                  (same (grind))
                  (changed (grind))))
         (stale (grind))
         (failed (grind))
         (unread (grind)))))

(tel-theorem lens-layout-unread-stale-failed
  ((above bool) (result lean-lens-result) (steps bool) (said bool))
  :prop (and (equal (tuned-lean-lens--layout above 'unread result steps said)
                    (list 'note))
             (equal (tuned-lean-lens--layout above 'stale result steps said)
                    (list 'before 'note))
             (equal (tuned-lean-lens--layout above 'failed result steps said)
                    (list 'before 'failed)))
  :by ((unfold tuned-lean-lens--layout) (grind)))

(tel-theorem lens-layout-next-above
  ((above bool) (state lean-lens-after) (result lean-lens-result)
   (steps bool) (said bool))
  :prop (implies (and above (equal state 'goals))
                 :then (member 'next
                               (tuned-lean-lens--layout above state result steps said)))
  :by ((intro h) (unfold tuned-lean-lens--layout) (grind)))

(tel-theorem lens-layout-steps-shown
  ((above bool) (state lean-lens-after) (result lean-lens-result)
   (steps bool) (said bool))
  :prop (implies (and (not above) (equal state 'goals)
                      (equal result 'changed) steps)
                 :then (member 'steps
                               (tuned-lean-lens--layout above state result steps said)))
  :by ((intro h) (unfold tuned-lean-lens--layout) (grind)))

(tel-theorem lens-layout-suggestion-shown
  ((above bool) (state lean-lens-after) (result lean-lens-result)
   (steps bool) (said bool))
  :prop (implies (and (equal state 'goals) (equal result 'changed) said)
                 :then (member 'suggestion
                               (tuned-lean-lens--layout above state result steps said)))
  :by ((intro h) (unfold tuned-lean-lens--layout) (grind)))

(tel-theorem lens-layout-changed-order ()
  :prop (and (equal (tuned-lean-lens--layout nil 'goals 'changed nil nil)
                    (list 'before 'after))
             (equal (tuned-lean-lens--layout nil 'goals 'changed t nil)
                    (list 'before 'steps 'after))
             (equal (tuned-lean-lens--layout nil 'goals 'changed nil t)
                    (list 'before 'suggestion 'after))
             (equal (tuned-lean-lens--layout nil 'goals 'changed t t)
                    (list 'before 'steps 'suggestion 'after)))
  :by ((unfold tuned-lean-lens--layout) (simp)))

(defun tuned-lean-lens--tactic-text (picked dirty errors tactics
                                     &optional steps suggestions)
  "Return the section of the tactic PICKED of TACTICS, given DIRTY and ERRORS.
STEPS are the rewrite steps of the table, to show what a `rw' did, and
SUGGESTIONS those of Lean, such as what `simp' used.  Both come between
the goals before and the goals after, when the goals are known; which
parts there are, and in what order, is `tuned-lean-lens--layout'."
  (if (not picked)
      ""
    (pcase-let* ((`(,where . ,tactic) picked)
                 (`(,line ,_ ,_ ,_ ,before ,after) tactic)
                 (state (tuned-lean-lens--after dirty errors tactic))
                 (old (tuned-lean-lens--goal-lines before))
                 (new (tuned-lean-lens--goal-lines after))
                 (result (tuned-lean-lens--result
                          (tuned-lean-lens--block-p tactic tactics) old new))
                 (label (pcase where
                          ('here (format "line %d" line))
                          ('above (format "after line %d" (nth 2 tactic)))
                          (_ (format "inside the tactic of line %d" line))))
                 (steps-text (and (eq state 'goals)
                                  (tuned-lean-lens--steps-text tactic steps)))
                 (said (and (eq state 'goals)
                            (tuned-lean-lens--suggestion-text
                             tactic suggestions))))
      (mapconcat
       (lambda (part)
         (pcase part
           ('note
            (tuned-lean-lens--note
             (cond ((eq state 'unread)
                    "Changed since Lean read the file; save to see its goals.")
                   ((eq state 'stale)
                    "The tactic has changed; save to see what it does.")
                   (t "The goals are unchanged."))))
           ('failed (propertize "The tactic failed.\n" 'face 'error))
           ;; Over a blank line the next tactic starts from the goals after.
           ('next
            (tuned-lean-lens--section
             'tuned-lean-lens-after
             (concat (tuned-lean-lens--title (concat "Goals " label))
                     (tuned-lean-lens--block (tuned-lean-lens--colored new)))
             'next))
           ((or 'prove 'before)
            (concat
             (tuned-lean-lens--section
              'tuned-lean-lens-before
              (concat
               (tuned-lean-lens--title
                (concat (if (eq part 'prove) "To prove" "Goals before")
                        (and label (format " (%s)" label))))
               (tuned-lean-lens--block (tuned-lean-lens--colored old)))
              ;; What is to be proved is one thing, from the statement or
              ;; from the `by'; the goals before a step are another.
              part)
             (if (eq part 'prove) "" "\n")))
           ('steps
            ;; After what is to be proved there is no blank line yet.
            (if (eq result 'hidden)
                (concat "\n" (string-trim-right steps-text "\n"))
              steps-text))
           ('suggestion
            ;; Lean's words come before the goals they led to, as the steps
            ;; do; a blank line ends them.
            (if (eq result 'changed)
                (concat (string-trim-left said "\n") "\n")
              said))
           ('after
            (tuned-lean-lens--section
             'tuned-lean-lens-after
             (concat (tuned-lean-lens--title "Goals after")
                     (tuned-lean-lens--block
                      (tuned-lean-lens--colored new)
                      (tuned-lean-lens--fresh old new)))
             'after))))
       (tuned-lean-lens--layout (eq where 'above) state result
                                (and steps-text t) (and said t))
       ""))))

(defun tuned-lean-lens--text (table dirty place blank floor &optional source)
  "Return what the window says of TABLE at PLACE.
DIRTY, BLANK and FLOOR are as `tuned-lean-lens--after' and
`tuned-lean-lens--pick' take them.  SOURCE, a function of a line number,
gives the text of that line, to show the one spoken about."
  (let* ((errors (plist-get table :errors))
         (here (seq-filter (lambda (e)
                             (and (<= (nth 0 e) (car place) (nth 2 e))
                                  (tuned-lean-lens--clean
                                   dirty (tuned-lean-lens--span-start e))))
                           errors))
         (macro (tuned-lean-lens--pick-macro
                 place
                 (seq-filter (lambda (m)
                               (tuned-lean-lens--past
                                dirty (tuned-lean-lens--span-stop m)))
                             (plist-get table :macros))))
         (picked (tuned-lean-lens--pick-now place blank floor dirty
                                            (plist-get table :tactics)))
         (end (tuned-lean-lens--end-text picked dirty errors table))
         (decl (tuned-lean-lens--declaration (car place)
                                             (plist-get table :decls)))
         (statement
          (if (tuned-lean-lens--statement-shown
               (and picked t) (and macro t) (and decl t)
               ;; It depends on the whole head of the declaration, so on any
               ;; change inside it.
               (and decl (tuned-lean-lens--past
                          dirty (tuned-lean-lens--span-stop decl))))
              (tuned-lean-lens--statement-text decl (car place))
            ""))
         (body (concat (tuned-lean-lens--errors-text here)
                       (tuned-lean-lens--macro-text macro)
                       (tuned-lean-lens--tactic-text
                        picked dirty errors (plist-get table :tactics)
                        (plist-get table :steps)
                        (plist-get table :suggestions))
                       statement)))
    (concat
     ;; A tactic not yet read by Lean has no line to name.
     (cond
      ((and picked source
            (not (eq (tuned-lean-lens--after dirty errors (cdr picked))
                     'unread)))
       (tuned-lean-lens--line-text
        (cdr picked) (funcall source (nth 0 (cdr picked)))))
      ;; The statement is of the line the cursor is on, no tactic marked.
      ((and source (not (equal statement "")))
       (tuned-lean-lens--line-text
        (list (car place) 0 (car place) 0) (funcall source (car place))))
      (t ""))
     (tuned-lean-lens--verdict-text
      (tuned-lean-lens--declaration (car place) (plist-get table :decls))
      dirty errors)
     (if (and errors (not here))
         (concat (propertize
                  (format "%d error%s in the file, the first on line %d\n\n"
                          (length errors) (if (cdr errors) "s" "")
                          (car (car errors)))
                  'face 'error))
       "")
     (if (equal body "")
         (tuned-lean-lens--note
          (if (tuned-lean-lens--clean dirty place)
              "No tactic or macro here."
            "Changed since Lean read the file; save to see its goals."))
       (concat body end)))))

;; ============================================================
;; The buffers and the window
;; ============================================================

(defvar-local tuned-lean-lens--state nil
  "The state of this source buffer, nil until F8 was pressed in it.
See `tuned-lean-lens--step'.")

(defvar-local tuned-lean-lens--failure nil
  "Why the last run of this buffer failed, or nil.")

(defvar tuned-lean-lens--source nil
  "The source buffer the window last showed.")

(defvar tuned-lean-lens--key nil
  "What the window was last drawn from.")

(defvar-keymap tuned-lean-lens-mode-map
  :doc "Keys of the window."
  "q" #'tuned-lean-lens-close
  "<f8>" #'tuned-lean-lens-close
  "TAB" #'tuned-lean-lens-toggle
  "<tab>" #'tuned-lean-lens-toggle
  "<backtab>" #'tuned-lean-lens-toggle-all
  "K" #'tuned-lean-lens-lookup)

(defvar-local tuned-lean-lens--folds nil
  "The kinds of section that are folded, in the window's buffer.
They are kept apart from the text, which is drawn again at every move of the
cursor in the source.")

(defvar-local tuned-lean-lens--fold-overlays nil
  "The overlays that hide the folded sections and mark their headings.")

(defvar-local tuned-lean-lens--highlights nil
  "The overlays that draw the section of the cursor brighter.")

(defvar-local tuned-lean-lens--highlighted nil
  "What `tuned-lean-lens--highlights' cover: (START STOP TICK), or nil.")

(define-derived-mode tuned-lean-lens-mode special-mode "Lean-Lens"
  "Mode of the window that shows what Lean sees.
TAB folds or unfolds the section at point, S-TAB every section, and K
shows the Lean documentation of the word at point."
  :group 'tuned-lean
  (setq-local truncate-lines nil
              truncate-partial-width-windows nil
              word-wrap t)
  (setq-local evil-lookup-func #'tuned-lean-lens-lookup)
  (add-hook 'post-command-hook #'tuned-lean-lens--highlight nil t))

(tuned-help-bind tuned-lean-lens-mode-map)

(with-eval-after-load 'evil
  (evil-set-initial-state 'tuned-lean-lens-mode 'motion)
  ;; Evil's motion state would otherwise take TAB first.
  (evil-define-key* 'motion tuned-lean-lens-mode-map
    "q" #'tuned-lean-lens-close
    (kbd "TAB") #'tuned-lean-lens-toggle
    (kbd "<tab>") #'tuned-lean-lens-toggle
    (kbd "<backtab>") #'tuned-lean-lens-toggle-all
    "K" #'tuned-lean-lens-lookup))

(defun tuned-lean-lens--window ()
  "Return the window that is open, or nil."
  (when-let* ((buffer (get-buffer tuned-lean-lens--buffer)))
    (get-buffer-window buffer 'visible)))

(defun tuned-lean-lens--dispatch (event)
  "Step the state of the current buffer by EVENT."
  (setq tuned-lean-lens--state
        (tuned-lean-lens--step tuned-lean-lens--state event)))

(defun tuned-lean-lens--place (offset)
  "Return the place of the first change, at OFFSET of the buffer.
A change that begins with a new line leaves the line before it whole, so it
counts as one column further on."
  (save-excursion
    (save-restriction
      (widen)
      (goto-char (min (1+ offset) (point-max)))
      (cons (line-number-at-pos)
            (+ (- (point) (line-beginning-position))
               (if (memq (char-after) '(?\n nil)) 1 0))))))

(defun tuned-lean-lens--here (dirty)
  "Return (PLACE BLANK FLOOR) of point.
BLANK also when the line has been written since Lean read the file, the
first change being at the place DIRTY."
  (save-excursion
    (save-restriction
      (widen)
      (let ((place (cons (line-number-at-pos)
                         (- (point) (line-beginning-position))))
            (blank (progn
                     (back-to-indentation)
                     (or (eolp)
                         (not (tuned-lean-lens--clean
                               dirty (cons (line-number-at-pos)
                                           (current-column))))))))
        (end-of-line)
        (list place blank
              ;; A line starting at the left margin starts a declaration;
              ;; comments and the arms of a match do not.
              (if (re-search-backward "^[^ \t\n|/-]" nil t)
                  (line-number-at-pos)
                1))))))

(defun tuned-lean-lens--source-line (number)
  "Return the text of line NUMBER of the current buffer."
  (save-excursion
    (save-restriction
      (widen)
      (goto-char (point-min))
      (forward-line (1- number))
      (buffer-substring-no-properties (point) (line-end-position)))))

(defun tuned-lean-lens--content ()
  "Return the text of the window for the current source buffer."
  (let* ((table (plist-get tuned-lean-lens--state :table))
         (dirty (and table (cdr table)
                     (tuned-lean-lens--place (cdr table))))
         (header
          (cond
           ((plist-get tuned-lean-lens--state :run)
            (tuned-lean-lens--note "Lean is reading the file..."))
           (tuned-lean-lens--failure
            (concat (propertize "Lean could not read the file\n" 'face 'error)
                    tuned-lean-lens--failure "\n"))
           (dirty
            (tuned-lean-lens--note
             (format "Edited since line %d; save to refresh." (car dirty))))
           (t ""))))
    (concat header
            (if (string-empty-p header) "" "\n")
            (if table
                (apply #'tuned-lean-lens--text (car table) dirty
                       (append (tuned-lean-lens--here dirty)
                               (list #'tuned-lean-lens--source-line)))
              ""))))

(defun tuned-lean-lens--draw (text)
  "Show TEXT in the window, keeping its scroll when nothing changed."
  (tuned-lean-lens--paint)
  (with-current-buffer (get-buffer-create tuned-lean-lens--buffer)
    (unless (derived-mode-p 'tuned-lean-lens-mode)
      (tuned-lean-lens-mode))
    ;; Again each time: showing a buffer can set these to cut long lines.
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

(defun tuned-lean-lens--refresh ()
  "Draw the window for the current buffer, if it is open."
  (cond
   ((not (tuned-lean-lens--window))
    (remove-hook 'post-command-hook #'tuned-lean-lens--follow))
   ((derived-mode-p 'tuned-lean-mode)
    (setq tuned-lean-lens--source (current-buffer))
    (let ((key (list (current-buffer) (point) (buffer-chars-modified-tick)
                     tuned-lean-lens--state tuned-lean-lens--failure)))
      (unless (equal key tuned-lean-lens--key)
        (setq tuned-lean-lens--key key)
        (tuned-lean-lens--draw
         (if tuned-lean-lens--state
             (tuned-lean-lens--content)
           (tuned-lean-lens--note
            "Press F8 to let Lean read this file.  Reading it runs it."))))))
   ((and tuned-lean-lens--source
         (not (buffer-live-p tuned-lean-lens--source)))
    (tuned-lean-lens-close))))

(defun tuned-lean-lens--follow ()
  "Keep the window with the cursor."
  ;; An error here would take the function off the hook.
  (with-demoted-errors "Lean lens: %S"
    (tuned-lean-lens--refresh)))

(defun tuned-lean-lens-local-at-point ()
  "Return (SPAN NAME INFO) for the hypothesis named at point, or nil.
The form is that of `tuned-lean--definition-at-point', for the note under
the cursor.  The type is read from the table of Lean: from the goals before
the tactic at point, else from the statement of the declaration."
  (when-let* ((table (car (plist-get tuned-lean-lens--state :table)))
              (bounds (tuned-lean--name-bounds))
              ((< (point) (cdr bounds)))
              ((let ((state (save-excursion (syntax-ppss))))
                 (not (or (nth 3 state) (nth 4 state))))))
    (let* ((dirty (let ((d (cdr (plist-get tuned-lean-lens--state :table))))
                    (and d (tuned-lean-lens--place d))))
           (name (car (tuned-lean--name-parts
                       (buffer-substring-no-properties (car bounds)
                                                       (cdr bounds)))))
           (here (tuned-lean-lens--here dirty))
           (picked (tuned-lean-lens--pick-now
                    (nth 0 here) (nth 1 here) (nth 2 here) dirty
                    (plist-get table :tactics)))
           (decl (tuned-lean-lens--declaration (car (nth 0 here))
                                               (plist-get table :decls)))
           (goals (pcase (car picked)
                    ('here (tuned-lean-lens--hypotheses (nth 4 (cdr picked))))
                    ('above (tuned-lean-lens--hypotheses (nth 5 (cdr picked))))))
           (statement (and decl
                           (tuned-lean-lens--past
                            dirty (tuned-lean-lens--span-stop decl))
                           (tuned-lean-lens--hypotheses (or (nth 7 decl) "")))))
      (when-let* ((type (tuned-lean-lens--local-type name goals statement)))
        (list bounds name
              (list :signature (concat name " : " type) :doc nil :more 0
                    :local t))))))

(defun tuned-lean-lens--redraw (buffer)
  "Draw again after something happened to BUFFER."
  (when (eq buffer (window-buffer (selected-window)))
    (with-current-buffer buffer
      (tuned-lean-lens--refresh)))
  (when (and (tuned-lean-lens--window)
             (eq buffer tuned-lean-lens--source)
             (not (eq buffer (window-buffer (selected-window)))))
    (with-current-buffer buffer
      (setq tuned-lean-lens--key nil)
      (tuned-lean-lens--draw (tuned-lean-lens--content)))))

(defun tuned-lean-lens--changed (beg _end _length)
  "Note a change at BEG."
  (when tuned-lean-lens--state
    (tuned-lean-lens--dispatch
     (list 'edit (1- (save-restriction (widen) beg))))))

;; ============================================================
;; Folding and the section at point
;; ============================================================

;; Like the Git status, TAB folds the section at point and S-TAB all of them,
;; and the section the cursor is in is drawn brighter.  A section is a run of
;; text with the property `tuned-lean-lens-section', its kind.  What is
;; folded is kept by kind, and so stays folded as the window is drawn again.
;; lean/Tuned/LeanLens.lean models the folds and the section at a place.

(tel-type lens-kind (member prove before after next suggestion rewrite expansion))

(defun tuned-lean-lens--toggle-fold (folds kind)
  "Return FOLDS with KIND folded if it was open, open if it was folded."
  (if (memq kind folds) (remq kind folds) (cons kind folds)))

(tel-declare tuned-lean-lens--toggle-fold
  ((folds (list lens-kind)) (kind lens-kind)) :returns (list lens-kind))

(tel-theorem lens-toggle-flips ((folds (list lens-kind)) (kind lens-kind))
  :prop (iff (member kind (tuned-lean-lens--toggle-fold folds kind))
             (not (member kind folds)))
  :by ((unfold tuned-lean-lens--toggle-fold) (grind)))

(tel-theorem lens-toggle-other ((folds (list lens-kind)) (kind lens-kind)
                               (other lens-kind))
  :prop (implies (not (equal other kind))
                 :then (iff (member other (tuned-lean-lens--toggle-fold folds kind))
                            (member other folds)))
  :by ((intro h) (unfold tuned-lean-lens--toggle-fold) (grind)))

(tel-theorem lens-toggle-twice ((folds (list lens-kind)) (kind lens-kind)
                               (other lens-kind))
  :prop (iff (member other
                     (tuned-lean-lens--toggle-fold
                      (tuned-lean-lens--toggle-fold folds kind) kind))
             (member other folds))
  :by ((unfold tuned-lean-lens--toggle-fold) (grind)))

(defun tuned-lean-lens--toggle-all-folds (folds present)
  "Return FOLDS with every kind of PRESENT open if any is folded, else folded."
  (if (seq-some (lambda (kind) (memq kind folds)) present)
      (seq-remove (lambda (kind) (memq kind present)) folds)
    (append present folds)))

(tel-declare tuned-lean-lens--toggle-all-folds
  ((folds (list lens-kind)) (present (list lens-kind))) :returns (list lens-kind))

(tel-theorem lens-all-open ((folds (list lens-kind)) (present (list lens-kind))
                            (kind lens-kind))
  :prop (implies (and (exists ((k lens-kind)) (and (member k present) (member k folds)))
                      (member kind present))
                 :then (not (member kind (tuned-lean-lens--toggle-all-folds folds present))))
  :by ((intro h) (unfold tuned-lean-lens--toggle-all-folds) (grind)))

(tel-theorem lens-all-shut ((folds (list lens-kind)) (present (list lens-kind))
                            (kind lens-kind))
  :prop (implies (and (forall ((k lens-kind)) (implies (member k present) :then (not (member k folds))))
                      (member kind present))
                 :then (member kind (tuned-lean-lens--toggle-all-folds folds present)))
  :by ((intro h) (unfold tuned-lean-lens--toggle-all-folds) (grind)))

(tel-theorem lens-all-other ((folds (list lens-kind)) (present (list lens-kind))
                             (kind lens-kind))
  :prop (implies (not (member kind present))
                 :then (iff (member kind (tuned-lean-lens--toggle-all-folds folds present))
                            (member kind folds)))
  :by ((intro h) (unfold tuned-lean-lens--toggle-all-folds) (grind)))

(defun tuned-lean-lens--section-at (sections position)
  "Return the first of SECTIONS, (START STOP KIND), that holds POSITION."
  (seq-find (lambda (section)
              (and (<= (car section) position) (< position (cadr section))))
            sections))

(tel-declare tuned-lean-lens--section-at
  ((sections (list (cons int (cons int (list int))))) (position int))
  :returns (or null (cons int (cons int (list int)))))

(tel-theorem lens-section-at-contains
    ((ss (list (cons int (cons int (list int))))) (p int)
     (s (cons int (cons int (list int)))))
  :prop (implies (equal (tuned-lean-lens--section-at ss p) s)
                 :then (and (member s ss)
                            (<= (car s) p)
                            (< p (cadr s))))
  :by ((intro h) (unfold tuned-lean-lens--section-at :at h) (grind)))

(tel-theorem lens-section-at-none
    ((ss (list (cons int (cons int (list int))))) (p int))
  :prop (implies (forall ((s (cons int (cons int (list int)))))
                   (implies (member s ss)
                            :then (not (and (<= (car s) p) (< p (cadr s))))))
                 :then (equal (tuned-lean-lens--section-at ss p) nil))
  :by ((intro h) (unfold tuned-lean-lens--section-at) (grind)))

(tel-theorem lens-section-at-step
    ((s (cons int (cons int (list int))))
     (rest (list (cons int (cons int (list int))))) (p int))
  :prop (equal (tuned-lean-lens--section-at (cons s rest) p)
               (if (and (<= (car s) p) (< p (cadr s)))
                   s
                 (tuned-lean-lens--section-at rest p)))
  :by ((unfold tuned-lean-lens--section-at) (grind)))

(tel-theorem lens-section-at-nil ((p int))
  :prop (equal (tuned-lean-lens--section-at nil p) nil)
  :by ((unfold tuned-lean-lens--section-at) (grind)))

(defun tuned-lean-lens--sections ()
  "Return the sections of this buffer, each (START STOP KIND), in order."
  (let ((position (point-min))
        sections)
    (while (< position (point-max))
      (let ((next (next-single-property-change
                   position 'tuned-lean-lens-section nil (point-max)))
            (kind (get-text-property position 'tuned-lean-lens-section)))
        (when kind (push (list position next kind) sections))
        (setq position next)))
    (nreverse sections)))

(defun tuned-lean-lens--apply-folds ()
  "Hide the content of the sections that are folded; mark their headings."
  (mapc #'delete-overlay tuned-lean-lens--fold-overlays)
  (setq tuned-lean-lens--fold-overlays nil)
  (dolist (section (tuned-lean-lens--sections))
    (when (memq (nth 2 section) tuned-lean-lens--folds)
      (save-excursion
        (goto-char (nth 0 section))
        (let ((heading-end (line-end-position)))
          (when (< (1+ heading-end) (nth 1 section))
            (let ((hidden (make-overlay (1+ heading-end) (nth 1 section)))
                  (mark (make-overlay heading-end heading-end)))
              (overlay-put hidden 'invisible t)
              (overlay-put mark 'after-string
                           (propertize " ..." 'face 'shadow))
              (push hidden tuned-lean-lens--fold-overlays)
              (push mark tuned-lean-lens--fold-overlays))))))))

(declare-function tuned-lean-doc "tuned-lean-doc")
(defvar evil-lookup-func)

(defun tuned-lean-lens-lookup ()
  "Show the Lean documentation of the word at point, as K does in a Lean file.
The toolchain is that of the file the window speaks of, not of this buffer."
  (interactive)
  (require 'tuned-lean-doc)
  (let ((default-directory
         (if (buffer-live-p tuned-lean-lens--source)
             (buffer-local-value 'default-directory tuned-lean-lens--source)
           default-directory)))
    (tuned-lean-doc)))

(defun tuned-lean-lens-toggle ()
  "Fold or unfold the section at point."
  (interactive)
  (let ((section (tuned-lean-lens--section-at (tuned-lean-lens--sections)
                                              (point))))
    (unless section
      (user-error "Nothing to fold here"))
    (setq tuned-lean-lens--folds
          (tuned-lean-lens--toggle-fold tuned-lean-lens--folds (nth 2 section)))
    (tuned-lean-lens--apply-folds)
    (setq tuned-lean-lens--highlighted nil)
    ;; A folded section leaves point on its heading.
    (when (memq (nth 2 section) tuned-lean-lens--folds)
      (goto-char (nth 0 section)))
    (tuned-lean-lens--highlight)))

(defun tuned-lean-lens-toggle-all ()
  "Fold every section, or unfold them all when any is folded."
  (interactive)
  (let ((kinds (delete-dups (mapcar (lambda (section) (nth 2 section))
                                    (tuned-lean-lens--sections)))))
    (unless kinds
      (user-error "Nothing to fold here"))
    (setq tuned-lean-lens--folds
          (tuned-lean-lens--toggle-all-folds tuned-lean-lens--folds kinds))
    (tuned-lean-lens--apply-folds)
    (setq tuned-lean-lens--highlighted nil)
    (when (invisible-p (point))
      (goto-char (point-min)))
    (tuned-lean-lens--highlight)))

(defun tuned-lean-lens--highlight-face (kind face)
  "Return the brighter face for text of FACE in a section of KIND."
  (let ((faces (ensure-list face)))
    (cond ((memq 'tuned-lean-lens-new faces) 'tuned-lean-lens-new-current)
          ((memq kind '(prove before)) 'tuned-lean-lens-before-current)
          ((memq kind '(after next suggestion)) 'tuned-lean-lens-after-current)
          (t 'tuned-lean-lens-current))))

(defun tuned-lean-lens--highlight ()
  "Draw the section at point brighter, if it is not so already."
  (let* ((section (tuned-lean-lens--section-at (tuned-lean-lens--sections)
                                               (point)))
         (state (and section (list (nth 0 section) (nth 1 section)
                                   (buffer-chars-modified-tick)))))
    (unless (equal state tuned-lean-lens--highlighted)
      (mapc #'delete-overlay tuned-lean-lens--highlights)
      (setq tuned-lean-lens--highlights nil
            tuned-lean-lens--highlighted state)
      (when section
        (let ((position (nth 0 section)))
          (while (< position (nth 1 section))
            (let* ((next (min (nth 1 section)
                              (next-single-property-change
                               position 'face nil (nth 1 section))))
                   (overlay (make-overlay position next)))
              (overlay-put overlay 'face
                           (tuned-lean-lens--highlight-face
                            (nth 2 section)
                            (get-text-property position 'face)))
              ;; Under the region and isearch, as in the Git status.
              (overlay-put overlay 'priority -50)
              (push overlay tuned-lean-lens--highlights)
              (setq position next))))))))

;; ============================================================
;; The Lean run
;; ============================================================

(defun tuned-lean-lens--program (name)
  "Return the program NAME of elan, or signal a `user-error'."
  (or (executable-find name)
      (executable-find (expand-file-name (concat "~/.elan/bin/" name)))
      (user-error "No `%s' program found" name)))

(defun tuned-lean-lens--command (input output)
  "Return (DIRECTORY . COMMAND) to write the table of INPUT to OUTPUT.
In a Lake project Lean runs through `lake env', which finds its imports."
  (let ((root (or (locate-dominating-file default-directory "lakefile.toml")
                  (locate-dominating-file default-directory "lakefile.lean")))
        (arguments (list "--run" tuned-lean-lens--script input output)))
    (cons (expand-file-name (or root default-directory))
          (if root
              (append (list (tuned-lean-lens--program "lake") "env" "lean")
                      arguments)
            (cons (tuned-lean-lens--program "lean") arguments)))))

(defun tuned-lean-lens--read (file)
  "Return the table of FILE, or nil."
  (with-temp-buffer
    (let ((coding-system-for-read 'utf-8-unix))
      (insert-file-contents file))
    (tuned-lean-lens--parse (buffer-string))))

(defun tuned-lean-lens--finish (gen output code file)
  "Take the result of run GEN: its OUTPUT, exit CODE and table FILE."
  (let ((data (and (eql code 0) (tuned-lean-lens--read file)))
        (current (eql gen (car (plist-get tuned-lean-lens--state :run)))))
    (when current
      (tuned-lean--job-end (current-buffer) 'read)
      (setq tuned-lean-lens--failure
            (cond (data nil)
                  ((eql code tuned-async-timeout-code)
                   (format "Stopped after %s seconds." tuned-lean-lens-timeout))
                  (t (string-trim output))))
      (tuned-lean-lens--dispatch (list 'done gen data)))))

(defvar-local tuned-lean-lens--frame nil
  "In the window's buffer: the overlay that draws the loader on its first line.")

(defun tuned-lean-lens--reading-p (state)
  "Return non-nil while STATE has a read going on.
The loader is drawn in the window exactly then.  Modelled by
`Tuned.LeanLens.reading'."
  (and (plist-get state :run) t))

(defun tuned-lean-lens--animate (frame)
  "Draw the loader FRAME in the window, in place of the words on its top line.
The loader of the source buffer, the current one, calls this with each frame
and with nil when it ends.  Only the first line is touched, so the goals
shown are not drawn again at every frame."
  (let ((source (current-buffer))
        (lens (get-buffer tuned-lean-lens--buffer)))
    (when lens
      (with-current-buffer lens
        (when (overlayp tuned-lean-lens--frame)
          (delete-overlay tuned-lean-lens--frame)
          (setq tuned-lean-lens--frame nil))
        (when (and frame
                   (eq tuned-lean-lens--source source)
                   (tuned-lean-lens--reading-p
                    (buffer-local-value 'tuned-lean-lens--state source))
                   (save-excursion
                     (goto-char (point-min))
                     (looking-at-p "Lean is reading the file")))
          (setq tuned-lean-lens--frame
                (make-overlay (point-min)
                              (save-excursion (goto-char (point-min))
                                              (line-end-position))))
          ;; The green of the goals, on the whole line: the frame stands out
          ;; in it, and the words are plain.
          (let ((hue (or (nth 1 (assq 'tuned-lean-lens-line
                                      tuned-lean-lens-tints))
                         "#2ac3a0")))
            (overlay-put tuned-lean-lens--frame 'face 'tuned-lean-lens-line)
            (overlay-put
             tuned-lean-lens--frame 'display
             (concat (propertize frame 'face
                                 (list (list :foreground hue :weight 'bold)
                                       'tuned-lean-lens-line))
                     (propertize " Lean is reading the file..."
                                 'face 'tuned-lean-lens-line)))))))))

(defun tuned-lean-lens--start ()
  "Have Lean read the current buffer."
  (let* ((input (make-temp-file "lean-lens" nil ".lean"))
         (output (make-temp-file "lean-lens" nil ".jsonl"))
         (buffer (current-buffer))
         (gen (or (plist-get tuned-lean-lens--state :next) 0))
         started)
    (unwind-protect
        (let ((command (tuned-lean-lens--command input output))
              (coding-system-for-write 'utf-8-unix))
          (save-restriction
            (widen)
            (write-region (point-min) (point-max) input nil 'silent))
          (let ((process
                 (tuned-async-run
                  :name "tuned-lean-lens"
                  :command (cdr command)
                  :directory (car command)
                  :slot 'tuned-lean-lens
                  :timeout tuned-lean-lens-timeout
                  :on-done
                  (lambda (text code)
                    (tuned-lean-lens--finish gen text code output)
                    (tuned-lean-lens--redraw buffer)))))
            (setq started t)
            (tuned-lean--job-begin buffer 'read "Lean reading"
                                   #'tuned-lean-lens--animate)
            (tuned-async-finally
             process (lambda (_)
                       (ignore-errors (delete-file input))
                       (ignore-errors (delete-file output))))
            (setq tuned-lean-lens--failure nil)
            (tuned-lean-lens--dispatch '(start))))
      (unless started
        (delete-file input)
        (delete-file output)))))

(defun tuned-lean-lens--starts-on-visit (auto state)
  "Return non-nil when visiting a file has Lean read it on its own.
AUTO is the option, STATE whether the buffer was read once already."
  (and auto (not state)))

(tel-declare tuned-lean-lens--starts-on-visit
  ((auto bool) (state bool)) :returns bool)

(tel-theorem lens-visit-reads-once ((auto bool) (state bool))
  :prop (implies (tuned-lean-lens--starts-on-visit auto state)
                 :then (and auto (not state)))
  :by ((intro h) (unfold tuned-lean-lens--starts-on-visit :at h) (simp-all)))

(tel-theorem lens-visit-then-no-more ((auto bool))
  :prop (not (tuned-lean-lens--starts-on-visit auto t))
  :by ((unfold tuned-lean-lens--starts-on-visit) (simp-all)))

(tel-theorem lens-visit-iff ((auto bool) (state bool))
  :prop (iff (tuned-lean-lens--starts-on-visit auto state)
             (and auto (not state)))
  :by ((unfold tuned-lean-lens--starts-on-visit) (simp-all)))

(defun tuned-lean-lens--reruns-on-save (auto window state)
  "Return non-nil when a save has Lean read the buffer again.
Only one that was read before, while the WINDOW is open or AUTO is on."
  (and state (or auto window) t))

(tel-declare tuned-lean-lens--reruns-on-save
  ((auto bool) (window bool) (state bool)) :returns bool)

(tel-theorem lens-save-rereads-only-what-was-read
    ((auto bool) (window bool) (state bool))
  :prop (implies (tuned-lean-lens--reruns-on-save auto window state)
                 :then (and state (or auto window)))
  :by ((intro h) (unfold tuned-lean-lens--reruns-on-save :at h) (simp-all)))

(tel-theorem lens-save-quiet-when-off-and-closed ((state bool))
  :prop (not (tuned-lean-lens--reruns-on-save nil nil state))
  :by ((unfold tuned-lean-lens--reruns-on-save) (simp-all)))

(tel-theorem lens-save-iff ((auto bool) (window bool) (state bool))
  :prop (iff (tuned-lean-lens--reruns-on-save auto window state)
             (and state (or auto window)))
  :by ((unfold tuned-lean-lens--reruns-on-save) (simp-all)))

(defun tuned-lean-lens--watch ()
  "Keep track of the edits and the saves of the current buffer."
  (add-hook 'after-change-functions #'tuned-lean-lens--changed nil t)
  (add-hook 'after-save-hook #'tuned-lean-lens--saved nil t))

(defun tuned-lean-lens--saved ()
  "Read the buffer again after a save, if `tuned-lean-lens--reruns-on-save'."
  (when (tuned-lean-lens--reruns-on-save
         tuned-lean-lens-auto
         (and (tuned-lean-lens--window) t)
         (and tuned-lean-lens--state t))
    (tuned-lean-lens--start)
    (tuned-lean-lens--redraw (current-buffer))))

;;;###autoload
(defun tuned-lean-lens-auto-read (buffer)
  "Have Lean read BUFFER in the background, once, when the option is on.
Nothing is shown; F8 finds the table ready."
  (when (buffer-live-p buffer)
    (with-current-buffer buffer
      (when (and (derived-mode-p 'tuned-lean-mode)
                 buffer-file-name
                 (tuned-lean-lens--starts-on-visit
                  tuned-lean-lens-auto (and tuned-lean-lens--state t)))
        ;; No Lean program, no project: nothing to say about it.
        (ignore-errors
          (tuned-lean-lens--watch)
          (tuned-lean-lens--start))))))

;; ============================================================
;; Commands
;; ============================================================

(defun tuned-lean-lens-close ()
  "Close the window that shows what Lean sees."
  (interactive)
  (remove-hook 'post-command-hook #'tuned-lean-lens--follow)
  (setq tuned-lean-lens--key nil
        tuned-lean-lens--source nil)
  (when-let* ((buffer (get-buffer tuned-lean-lens--buffer)))
    (dolist (window (get-buffer-window-list buffer nil t))
      (ignore-errors (delete-window window)))
    (kill-buffer buffer)))

(defun tuned-lean-lens--open ()
  "Open the window to the right of the selected one."
  (let ((buffer (get-buffer-create tuned-lean-lens--buffer)))
    (with-current-buffer buffer
      (tuned-lean-lens-mode))
    (let ((window (or (ignore-errors (split-window nil nil 'right))
                      (ignore-errors (split-window nil nil 'below)))))
      (if (not window)
          (display-buffer buffer)
        (set-window-buffer window buffer)
        ;; No other buffer takes its place, and it goes with its buffer.
        (set-window-dedicated-p window t)))))

;;;###autoload
(defun tuned-lean-lens ()
  "Show or hide what Lean sees at the cursor.
The first use in a buffer has Lean elaborate it, which runs its code."
  (interactive)
  (unless (derived-mode-p 'tuned-lean-mode)
    (user-error "Not a Lean buffer"))
  (if (and tuned-lean-lens--state (tuned-lean-lens--window))
      (progn
        ;; A read the option asked for goes on; one F8 asked for stops.
        (unless tuned-lean-lens-auto
          (tuned-async-cancel 'tuned-lean-lens)
          (tuned-lean--job-end (current-buffer) 'read)
          (setq tuned-lean-lens--state
                (plist-put tuned-lean-lens--state :run nil)))
        (tuned-lean-lens-close))
    (tuned-lean-lens--watch)
    (unless (tuned-lean-lens--window)
      (tuned-lean-lens--open))
    (when (and (not (plist-get tuned-lean-lens--state :run))
               (or (not (plist-get tuned-lean-lens--state :table))
                   (cdr (plist-get tuned-lean-lens--state :table))))
      (tuned-lean-lens--start))
    (add-hook 'post-command-hook #'tuned-lean-lens--follow)
    (setq tuned-lean-lens--key nil)
    (tuned-lean-lens--refresh)))

(provide 'tuned-lean-lens)
;;; tuned-lean-lens.el ends here
