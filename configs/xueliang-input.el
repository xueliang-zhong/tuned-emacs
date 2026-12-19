;;; xueliang-input.el --- Chinese input: pyim, Evil and the macOS input source -*- lexical-binding: t; -*-

;;; Commentary:

;; Two input methods can read a key: pyim, per buffer, behind F2; and the
;; macOS input source, one for the whole application.  lean/Tuned/InputMethod.lean
;; proves what these functions promise, with Evil's and pyim's code as they are:
;;
;; * pyim reads a key only in a buffer where F2 (or C-\) turned it on, and
;;   there only in insert and replace state, outside the minibuffer and
;;   isearch;
;; * F2 says what it chose, also in normal state;
;; * Emacs only ever selects the British layout; leaving insert or replace
;;   state, by a key or by selecting another window, selects it, so a CJK
;;   source in normal state is one the user picked there.
;;
;; tests/tuned-input-method-tests.el runs the model and real Evil and pyim on
;; the same sequences.  Loaded by xueliang-config.el, in a window and in a
;; terminal: the terminal uses only `xueliang-ime-english'.

;;; Code:

(require 'subr-x)                       ; string-trim
(defvar xueliang-macism)                ; xueliang-config.el finds it
(defvar evil-input-method)
(defvar evil-state)
(declare-function evil-insert-state-p "evil")
(declare-function evil-replace-state-p "evil")
(declare-function evil-state-property "evil")

(defconst xueliang-ime-english-source "com.apple.keylayout.British"
  "The macOS input source Emacs selects; it never selects another one.")

(defun xueliang-ime-needs-switch-p (current)
  "Non-nil when CURRENT, the source `macism' printed, is not the English one.
macOS shows its input-source bubble (the blue \"A\") at the cursor for each
selection, so selecting British over British only adds a bubble."
  (not (equal (string-trim current) xueliang-ime-english-source)))

(defun xueliang-ime-english ()
  "Switch the macOS input source to the British layout, without waiting.
`macism' needs about 75 ms (it starts a process and asks the system to
switch), and `call-process' put that time between ESC and normal state:
every insert-state exit froze for that long after typing CJK text.  Nothing
depends on the result, so start the process and return.  It asks for the
current source first and selects only when that is not British, which it
usually is already: pyim needs it (lean/Tuned/InputMethod.lean, S4)."
  (when xueliang-macism
    (let ((output ""))
      (make-process
       :name "xueliang-macism" :noquery t :buffer nil
       :command (list xueliang-macism)
       :filter (lambda (_process text) (setq output (concat output text)))
       :sentinel
       (lambda (process _event)
         (when (and (memq (process-status process) '(exit signal))
                    (xueliang-ime-needs-switch-p output))
           (make-process :name "xueliang-macism" :noquery t :buffer nil
                         :command (list xueliang-macism
                                        xueliang-ime-english-source))))))))

(defun xueliang-text-state-p (&optional buffer)
  "Non-nil when BUFFER (default: the current one) is in insert or replace state."
  (and (boundp 'evil-state)
       (memq (buffer-local-value 'evil-state (or buffer (current-buffer)))
             '(insert replace))))

(defun xueliang-ime-english-on-window-change (_frame)
  "Select British when the selected window goes from a text state to none.
Leaving insert or replace state by a key runs the state's exit hook;
selecting another window runs none, and the macOS source belongs to the
application, not to the buffer: Pinyin picked in insert state went on
reading the keys of a window in normal state.  The minibuffer is left out:
Chinese is typed there with the system's input method."
  (let ((old (old-selected-window))
        (new (selected-window)))
    (when (and (window-live-p old)
               (not (eq old new))
               (not (window-minibuffer-p old))
               (not (window-minibuffer-p new))
               (xueliang-text-state-p (window-buffer old))
               (not (xueliang-text-state-p (window-buffer new))))
      (xueliang-ime-english))))

(defun xueliang-pyim-english-p ()
  "Non-nil when pyim should pass keys through as English.
CJK input is for typing text: pyim stays out of the minibuffer, out of
isearch, and out of every Evil state except insert and replace."
  (or (minibufferp)
      (bound-and-true-p isearch-mode)
      (and (bound-and-true-p evil-mode)
           (not (or (evil-insert-state-p) (evil-replace-state-p))))))

(defun xueliang-chinese-input-p ()
  "Non-nil when F2 chose pyim for this buffer.
In a state without an input method (normal, visual, ...) Evil keeps pyim off
and remembers it in `evil-input-method'; it comes back at the next `i'."
  (equal (if (and (bound-and-true-p evil-local-mode) evil-state
                  (not (evil-state-property evil-state :input-method)))
             evil-input-method
           current-input-method)
         "pyim"))

(defun xueliang-toggle-chinese-input ()
  "Turn pyim on or off and say which one is chosen (F2).
Turning it on also switches the macOS input source to English: a system
IME left active would consume the keys before pyim sees them."
  (interactive)
  (toggle-input-method)
  (if (xueliang-chinese-input-p)
      (progn (xueliang-ime-english)
             (message (if current-input-method
                          "中文输入 (pyim)"
                        "中文输入 (pyim)：进入插入状态后生效")))
    (message "English")))

(defun xueliang-pyim-preload ()
  "Read pyim's dictionary while idle, so that the first F2 is quick.
In a temporary buffer: activating it in the user's buffer told Evil, in
normal state, that pyim was chosen there, and the next `i' turned it on
\(lean/FINDINGS.md, section 21).  Not while the minibuffer is selected: pyim
then hooks the minibuffer's exit."
  (when (and (not (window-minibuffer-p (selected-window)))
             (require 'pyim nil t))
    (with-temp-buffer
      (activate-input-method "pyim")
      (deactivate-input-method))))

(defun xueliang-chinese-input-title ()
  "Frame-title prefix while pyim is the buffer's input method.
The mode line's \"PYIM\" is easy to miss, the frame title is not."
  (if (equal current-input-method "pyim") "(中文拼音) " ""))

(defun xueliang-refresh-frame-title (&rest _)
  "Recompute the frame title, which shows the pyim state.
Runs from `input-method-activate-hook' and `input-method-deactivate-hook';
the title is evaluated at the next redisplay, after the state changed."
  (force-mode-line-update t))

(provide 'xueliang-input)
;;; xueliang-input.el ends here
