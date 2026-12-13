;;; tuned-quickfix-tests.el --- tests for the one quickfix list and window -*- lexical-binding: t; -*-

;; Run: emacs -Q --batch -L tuned-emacs/lisp -L tuned-emacs/tests \
;;        -l tuned-emacs/tests/tuned-quickfix-tests.el -f ert-run-tests-batch-and-exit

;; The list, its window and the step through it need neither ivy nor Evil:
;; a list here is filled with plain text and a stand-in `next-error-function'.

(require 'ert)
(require 'seq)
(require 'tuned-quickfix)

(defvar tuned-quickfix-tests--stale nil
  "A buffer variable the last list set, which a new list must not keep.")

(defmacro tuned-quickfix-tests--clean (&rest body)
  "Run BODY with no quickfix buffer before or after, in a single window."
  (declare (indent 0))
  `(save-window-excursion
     (delete-other-windows)
     (let ((next-error-last-buffer nil)
           (tuned-quickfix--current nil))
       (unwind-protect (progn ,@body)
         (when-let* ((buffer (tuned-quickfix--buffer)))
           (kill-buffer buffer))))))

(defun tuned-quickfix-tests--fill (text &optional search)
  "Fill the quickfix list with TEXT for SEARCH, read-only as an occur list is."
  (tuned-quickfix--fill (lambda () (insert text) (setq buffer-read-only t))
                        search))

(ert-deftest tuned-quickfix-reuses-one-buffer-for-every-list ()
  "A new list replaces the last one in the same buffer, read-only or not."
  (tuned-quickfix-tests--clean
    (let ((first (tuned-quickfix-tests--fill "first list\n"))
          (second (tuned-quickfix-tests--fill "second list\n")))
      (should (eq first second))
      (should (equal "*quickfix*" (buffer-name second)))
      (should (equal "second list\n"
                     (with-current-buffer second (buffer-string)))))))

(ert-deftest tuned-quickfix-names-the-buffer-after-the-search ()
  "The search is quoted in the name, as swiper and counsel read it back.
A new search renames the same buffer: there is never a second one."
  (tuned-quickfix-tests--clean
    (let ((first (tuned-quickfix-tests--fill "a\n" "defun"))
          (count (length (buffer-list))))
      (should (equal "*quickfix \"defun\"*" (buffer-name first)))
      (let ((second (tuned-quickfix-tests--fill "b\n" "setq x")))
        (should (eq first second))
        (should (equal "*quickfix \"setq x\"*" (buffer-name second)))
        (should (= count (length (buffer-list))))))))

(ert-deftest tuned-quickfix-forgets-the-last-lists-mode-and-variables ()
  "Each list starts from a fresh buffer state: the occur functions set the
directory and similar variables only when they turn their mode on."
  (tuned-quickfix-tests--clean
    (tuned-quickfix--fill (lambda ()
                            (emacs-lisp-mode)
                            (setq-local tuned-quickfix-tests--stale t)))
    (let ((buffer (tuned-quickfix-tests--fill "b\n")))
      (with-current-buffer buffer
        (should (eq 'fundamental-mode major-mode))
        (should-not (local-variable-p 'tuned-quickfix-tests--stale))))))

(ert-deftest tuned-quickfix-opens-one-window-at-the-bottom ()
  "The list opens in a bottom side window, selected; opening again reuses it."
  (tuned-quickfix-tests--clean
    (tuned-quickfix-tests--fill "item\n")
    (let ((source (selected-window)))
      (tuned-quickfix-open)
      (let ((window (selected-window)))
        (should-not (eq window source))
        (should (eq (tuned-quickfix--buffer) (window-buffer window)))
        (should (eq 'bottom (window-parameter window 'window-side)))
        (select-window source)
        (tuned-quickfix-open)
        (should (eq window (selected-window)))
        (should (= 2 (length (window-list))))))))

(ert-deftest tuned-quickfix-close-keeps-the-list ()
  "Closing removes the window but keeps the list; toggle opens it again."
  (tuned-quickfix-tests--clean
    (tuned-quickfix-tests--fill "item\n")
    (tuned-quickfix-open)
    (tuned-quickfix-close)
    (should-not (tuned-quickfix--window))
    (should (tuned-quickfix--buffer))
    (tuned-quickfix-toggle)
    (should (tuned-quickfix--window))
    (tuned-quickfix-toggle)
    (should-not (tuned-quickfix--window))))

(ert-deftest tuned-quickfix-without-a-list-says-so ()
  "Opening or stepping with no list yet is a user error, not a new buffer."
  (tuned-quickfix-tests--clean
    (should-error (tuned-quickfix-open) :type 'user-error)
    (should-error (tuned-quickfix-next) :type 'user-error)
    (should-not (tuned-quickfix--buffer))
    (should-not (get-buffer "*quickfix*"))))

(ert-deftest tuned-quickfix-steps-through-the-list-from-any-buffer ()
  "]q and [q step the quickfix list's `next-error-function' from another buffer."
  (tuned-quickfix-tests--clean
    (let* ((steps nil)
           (buffer (tuned-quickfix--fill
                    (lambda ()
                      (insert "item\n")
                      (setq-local next-error-function
                                  (lambda (n &optional _reset) (push n steps)))))))
      (tuned-quickfix-take buffer)
      (should (eq buffer next-error-last-buffer))
      (with-temp-buffer
        (tuned-quickfix-next 2)
        (tuned-quickfix-previous))
      (should (equal '(-1 2) steps)))))

;;; The cases lean/Tuned/Quickfix.lean found: close and open everywhere

(defun tuned-quickfix-tests--shown ()
  "How many windows of the frame show the list."
  (length (get-buffer-window-list (tuned-quickfix--buffer) 'nomini)))

(ert-deftest tuned-quickfix-close-when-the-list-is-the-only-window ()
  "No error: the window goes back to another buffer."
  (tuned-quickfix-tests--clean
    (switch-to-buffer (tuned-quickfix-tests--fill "item\n"))
    (tuned-quickfix-close)
    (should (= 0 (tuned-quickfix-tests--shown)))
    (should (one-window-p))))

(ert-deftest tuned-quickfix-close-removes-every-view ()
  "In an editing window and at the bottom: both go, the list is off screen."
  (tuned-quickfix-tests--clean
    (let ((list (tuned-quickfix-tests--fill "item\n")))
      (split-window)
      (switch-to-buffer list)
      (display-buffer-in-side-window list '((side . bottom) (slot . 0)))
      (tuned-quickfix-close)
      (should (= 0 (tuned-quickfix-tests--shown)))
      (should-not (seq-some (lambda (window)
                              (window-parameter window 'window-side))
                            (window-list))))))

(ert-deftest tuned-quickfix-open-goes-to-the-window-already-showing-it ()
  "No second window of the list."
  (tuned-quickfix-tests--clean
    (let ((list (tuned-quickfix-tests--fill "item\n"))
          (other (split-window)))
      (set-window-buffer other list)
      (tuned-quickfix-open)
      (should (eq (selected-window) other))
      (should (= 1 (tuned-quickfix-tests--shown))))))

(defvar tuned-panel-mode)
(declare-function tuned-panel-mode "tuned-panel")
(declare-function tuned-panel-maximize "tuned-panel")
(declare-function tuned-panel--maximized-p "tuned-panel")

(ert-deftest tuned-quickfix-close-on-a-maximized-panel-restores-it ()
  "After SPC w m on the list, :cclose gives the editing window back."
  (require 'tuned-panel)
  (let ((was-on tuned-panel-mode)
        (source (get-buffer-create "quickfix-source.el")))
    (unwind-protect
        (tuned-quickfix-tests--clean
          (tuned-panel-mode 1)
          (switch-to-buffer source)
          (tuned-quickfix-tests--fill "item\n")
          (tuned-quickfix-open)
          (tuned-panel-maximize)
          (should (tuned-panel--maximized-p))
          (tuned-quickfix-close)
          (should-not (tuned-panel--maximized-p))
          (should (= 0 (tuned-quickfix-tests--shown)))
          (should (eq (window-buffer (selected-window)) source)))
      (unless was-on (tuned-panel-mode -1))
      (kill-buffer source))))

(provide 'tuned-quickfix-tests)
;;; tuned-quickfix-tests.el ends here
