;;; tuned-ivy.el --- the minibuffer: ivy lists, counsel commands, swiper search -*- lexical-binding: t; -*-

;; Author: Xueliang Zhong
;; Version: 0.1.0
;; Package-Requires: ((emacs "30.1") (ivy "0.15") (counsel "0.15")
;;                    (swiper "0.15") (orderless "1.0"))
;; Keywords: convenience, completion

;;; Commentary:
;; The minibuffer's completion lists are ivy's.  `ivy-mode' takes over
;; `completing-read'; `counsel-mode' gives the commands M-x, find-file and the
;; rest their counsel versions; swiper is the search (C-s and the leader keys
;; that used to be consult-line).  Matching is orderless's, through its Ivy
;; adapter: the words typed match in any order, each as a literal or a regexp.
;; On a graphical display the list floats in a posframe child frame at the
;; centre of the frame, as the completion menu does (see `tuned-completion'),
;; so the text under the minibuffer stays put.  A terminal keeps the list in
;; the minibuffer: a child frame needs a window system.
;;
;; Replaces Crafted's vertico, consult, marginalia and embark minibuffer
;; setup: tuned-crafted no longer loads them.  orderless stays, but only as
;; ivy's matcher, through the adapter below; it is not a completion style
;; here, and completion-styles keeps `basic' for the in-buffer sources.  cape
;; stays too, for the completion-at-point sources in buffers.

;;; Code:

(require 'ivy)
(require 'counsel)
(require 'swiper)
(require 'orderless)

;; ivy-posframe loads only on a graphical display: declare its names here so
;; the byte compiler knows them.
(declare-function ivy-posframe-mode "ivy-posframe" (&optional arg))
(defvar ivy-posframe-display-functions-alist)
(defvar ivy-posframe-width)
(defvar ivy-posframe-min-width)
(defvar ivy-posframe-height)
(defvar ivy-posframe-min-height)
(defvar ivy-posframe-border-width)

(setq ivy-use-virtual-buffers t          ; recent files appear in switch-buffer
      ivy-count-format "(%d/%d) "
      ivy-wrap t
      ivy-height 12
      ;; orderless does the matching: "fo ba" finds "bar-foo".  ivy's own
      ;; builders match the words in the order typed (`ivy--regex-plus') or as
      ;; a fuzzy subsequence (`ivy--regex-fuzzy').  orderless compiles the
      ;; input into one regexp per word, which ivy and swiper both understand.
      ivy-re-builders-alist '((t . tuned-ivy-orderless-re-builder)))

(defun tuned-ivy-orderless-re-builder (str)
  "Compile STR with orderless into the matchers ivy filters candidates with.
`orderless-ivy-re-builder' keeps only the regexps of a compiled pattern and
drops the predicates.  orderless's default `!' dispatcher returns a predicate
(`orderless-not'), which ivy cannot take, and dropping it would make
\"foo !bar\" match everything.  Here a word with a `!' at either end is
compiled without it and marked with ivy's negative matcher, `(RE . nil)',
which `ivy--re-filter' applies to whole candidates and `swiper-isearch'
applies to one line at a time.  `orderless-without-literal' would instead
build a regexp anchored to the whole string, which a swiper line cannot
satisfy.  The other affix dispatchers (`^', `$', `=', `~', `,' and `%')
return regexps and keep their meaning; `&' (annotation) needs completion
metadata that ivy does not pass, so it does nothing."
  (let* ((sep orderless-component-separator)
         (words (cond ((functionp sep) (funcall sep str))
                      ((consp sep) (apply (car sep) str (cdr sep)))
                      (t (split-string str sep))))
         (words (if (equal (car (last words)) "") (butlast words) words))
         ;; `orderless-compile' splits its argument again, which would divide a
         ;; word that held an escaped space; keep each word one component.
         (orderless-component-separator (lambda (word) (list word)))
         matchers)
    (dolist (word words)
      (let* ((len (length word))
             (bang (and (> len 1)
                        (cond ((eq (aref word 0) ?!) 'prefix)
                              ((eq (aref word (1- len)) ?!) 'suffix))))
             (core (cond ((eq bang 'prefix) (substring word 1))
                         ((eq bang 'suffix) (substring word 0 -1))
                         (t word))))
        (dolist (re (cdr (orderless-compile core)))
          (push (cons re (not bang)) matchers))))
    (or (nreverse matchers) "")))

(add-to-list 'ivy-highlight-functions-alist
             '(tuned-ivy-orderless-re-builder . orderless-ivy-highlight))

(defun tuned-ivy--reset-state-predicate (orig state)
  "Call ORIG on STATE with a predicate that Emacs 31's `cl-remove-if-not' takes.
Ivy 0.15 filters an alist collection with (cl-remove-if-not predicate ...)
even when the predicate is nil, and since Emacs 31 that signals void-function
nil: counsel-esh-history and the other history browsers, whose collection is an
alist, failed before showing their list.  For the call the nil predicate is
`always', which keeps every entry, as the nil predicate did before."
  (if (and (null (ivy-state-predicate state))
           (not (ivy-state-dynamic-collection state))
           (consp (car-safe (ivy-state-collection state))))
      (progn
        (setf (ivy-state-predicate state) #'always)
        (unwind-protect (funcall orig state)
          (when (eq (ivy-state-predicate state) #'always)
            (setf (ivy-state-predicate state) nil))))
    (funcall orig state)))

(advice-add 'ivy--reset-state :around #'tuned-ivy--reset-state-predicate)

;; crafted-defaults-config turns on `fido-vertical-mode'; crafted-completion-
;; config used to turn it off again, and is no longer loaded.  Left on, its
;; keymap sits in the minibuffer over ivy's, so <down> and <up> ran
;; `icomplete-forward-completions' and the ivy list never moved.
(dolist (mode '(fido-vertical-mode fido-mode icomplete-vertical-mode icomplete-mode))
  (when (and (boundp mode) (symbol-value mode))
    (funcall mode -1)))

;; M-x starts empty: counsel gives it the initial input "^", which anchors the
;; match at the start of the command name, so "buffer" would not find
;; `project-switch-to-buffer'.
(setq ivy-initial-inputs-alist
      (assq-delete-all 'counsel-M-x ivy-initial-inputs-alist))

(ivy-mode 1)
(counsel-mode 1)

;; ivy-rich adds columns to the lists: a command's docstring in M-x, a buffer's
;; size, mode, project and file in switch-buffer.  Only the candidates shown
;; are transformed, the ivy-height of them, never the whole list.
(when (require 'ivy-rich nil t)
  (ivy-rich-mode 1))

(defface tuned-ivy-posframe-input
  '((t (:height 1.2)))
  "Face for the input line of the ivy posframe: the prompt and what is typed."
  :group 'ivy-posframe)

(defvar ivy-posframe-buffer)

(defun tuned-ivy--enlarge-input-line (&rest _)
  "Add `tuned-ivy-posframe-input' to the whole input line of the ivy posframe.
The line is the minibuffer's text, copied with its properties: the prompt
keeps the `field' property it has in the minibuffer, and `line-end-position'
stops at a field boundary, so it ended the line after the prompt and the
typed text stayed small.  `pos-eol' ignores fields.  The face goes in front
of the faces already there, so its height wins and the prompt keeps its
colour."
  (when (buffer-live-p (get-buffer ivy-posframe-buffer))
    (with-current-buffer ivy-posframe-buffer
      (save-excursion
        (goto-char (point-min))
        (add-face-text-property (point-min) (pos-eol)
                                'tuned-ivy-posframe-input)))))

;; On a graphical display the lists float in a child frame at the centre of
;; the frame.  Only the display function changes: the matching, the candidates
;; and the keys stay ivy's.  A terminal has no child frames, so ivy keeps
;; drawing the list in the minibuffer there.
;; The child frame has a fixed size and a visible border.  The size is in
;; characters and lines: 100 columns and 16 lines.  `ivy-height' is 15 here,
;; so the prompt line and the candidates fill the 16 lines: ivy draws one
;; candidate line fewer than `ivy-height' in the posframe.  The minimum is set
;; to the same size, so the frame does not shrink to fit a short list.  The
;; border is 2 pixels, in gray50 set in the user theme so it outlives theme
;; switches.
(when (and (display-graphic-p) (require 'ivy-posframe nil t))
  (setq ivy-posframe-display-functions-alist
        '((t . ivy-posframe-display-at-frame-center))
        ivy-posframe-width 100
        ivy-posframe-min-width 100
        ivy-posframe-height 16
        ivy-posframe-min-height 16
        ivy-posframe-border-width 2
        ivy-height 15)
  (custom-theme-set-faces
   'user
   '(ivy-posframe-border ((t (:background "gray50")))))
  (ivy-posframe-mode 1)
  ;; The input line (the prompt and what is typed) is one size larger than the
  ;; candidates.  `ivy-posframe--add-prompt' redraws that line on every
  ;; update, so the face is added again after each redraw.
  (advice-add 'ivy-posframe--add-prompt :after #'tuned-ivy--enlarge-input-line))

;; swiper's line in the buffer looks like ivy's current line in the list: the
;; region's background under the normal text, and only the matches in colour.
;; doom themes paint the whole line in a bright accent with dark text, which
;; drowns the matches.  Set in the user theme, so it outlives theme switches.
;; Emacs merges the specs of every enabled theme, so the colours a theme gives
;; this face are cleared explicitly.
(custom-theme-set-faces
 'user
 '(swiper-line-face ((t :inherit ivy-current-match :foreground unspecified
                        :background unspecified :weight unspecified))))

;; C-s searches the buffer with swiper, as C-s did with consult-line.
(keymap-global-set "C-s" #'swiper-isearch)
;; C-r in the minibuffer lists the minibuffer history, as it did with consult.
(keymap-set minibuffer-local-map "C-r" #'counsel-minibuffer-history)

(provide 'tuned-ivy)
;;; tuned-ivy.el ends here
