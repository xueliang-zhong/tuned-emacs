;;; tuned-spinner-tests.el --- Tests for tuned-spinner -*- lexical-binding: t; -*-
;; Run: emacs --batch -Q -L tuned-emacs/lisp -l tuned-emacs/tests/tuned-spinner-tests.el \
;;        -f ert-run-tests-batch-and-exit

(require 'ert)
(require 'cl-lib)
(require 'tuned-spinner)

(defun tuned-test--wait-for-slot (buffer)
  "Wait until BUFFER's mode-line loader has gone, minimum time included."
  (let ((end (+ (float-time) 10)))
    (while (and (tuned-spinner-mode-line-busy-p buffer)
                (< (float-time) end))
      (accept-process-output nil 0.05)))
  (should-not (tuned-spinner-mode-line-busy-p buffer)))

(ert-deftest tuned-spinner-frames-ticks-and-stops ()
  "The shared loader draws a frame at once, advances, limits and clears."
  (with-temp-buffer
    (let ((tuned-spinner-style 'ascii)
          drawn)
      (tuned-spinner-start (lambda (text) (push text drawn)) :limit 1)
      ;; The first frame is on screen before the caller gets control back.
      (should (tuned-spinner-running-p))
      (should (equal (car tuned-spinner-frames) (car drawn)))
      (tuned-spinner-tick (current-buffer))
      (should (equal (cadr tuned-spinner-frames) (car drawn)))
      ;; The limit stops the loader on the next tick and clears it.
      (tuned-spinner-tick (current-buffer))
      (should-not (tuned-spinner-running-p))
      (should (equal '(nil "[/]" "[|]") drawn)))
    ;; Starting again resets the frames; stopping clears the drawing.
    (let ((tuned-spinner-style 'ascii)
          drawn)
      (tuned-spinner-start (lambda (text) (push text drawn)))
      (should (tuned-spinner-running-p))
      (tuned-spinner-stop)
      (should-not (tuned-spinner-running-p))
      (should (equal '(nil "[|]") drawn)))))

;;; ============================================================
;;; tuned-spinner: frames per display and the mode-line slot
;;; ============================================================

(ert-deftest tuned-spinner-frames-fall-back-to-ascii ()
  "Dots only when every dot glyph keeps the mode line's size, else ASCII."
  (let ((tuned-spinner-style 'auto))
    (cl-letf (((symbol-function 'tuned-spinner--glyph-safe-p) #'always))
      (should (equal (tuned-spinner-default-frames) tuned-spinner-dot-frames)))
    ;; One glyph from a fallback font (taller mode line) means ASCII.
    (cl-letf (((symbol-function 'tuned-spinner--glyph-safe-p)
               (lambda (char) (/= char ?●))))
      (should (equal (tuned-spinner-default-frames) tuned-spinner-frames))))
  (let ((tuned-spinner-style 'ascii))
    (should (equal (tuned-spinner-default-frames) tuned-spinner-frames)))
  (let ((tuned-spinner-style 'dots))
    (should (equal (tuned-spinner-default-frames) tuned-spinner-dot-frames)))
  ;; A terminal without UTF-8 (e.g. LANG=C over ssh) gets ASCII.
  (cl-letf (((symbol-function 'display-graphic-p) #'ignore)
            ((symbol-function 'terminal-coding-system)
             (lambda (&rest _) 'us-ascii)))
    (should-not (tuned-spinner--glyph-safe-p ?●))))

(ert-deftest tuned-spinner-slot-never-flashes-a-fast-operation ()
  "Work that ends before the delay leaves the mode line untouched."
  (with-temp-buffer
    (tuned-spinner-mode-line-install)
    (tuned-spinner-mode-line-start "Staging")
    (should (tuned-spinner-mode-line-busy-p))
    (should-not (tuned-spinner-running-p))
    (should-not tuned-spinner-mode-line)
    (tuned-spinner-mode-line-stop)
    (should-not (tuned-spinner-mode-line-busy-p))
    (should-not tuned-spinner-mode-line)))

(defun tuned-spinner-test--text ()
  "The slot text with its no-break blanks read as spaces."
  (string-replace "\u00a0" " " tuned-spinner-mode-line))

(ert-deftest tuned-spinner-slot-lingers-and-keeps-its-width ()
  "A shown loader stays its minimum time, a restart keeps it, it never narrows."
  (with-temp-buffer
    (let ((tuned-spinner-show-delay 0)
          (tuned-spinner-min-duration 0.2)
          (tuned-spinner-style 'ascii))
      (tuned-spinner-mode-line-install)
      (tuned-spinner-mode-line-start "Pushing main to origin")
      (should (equal " [|] Pushing main to origin " tuned-spinner-mode-line))
      ;; A shorter label keeps the width, so nothing after the slot moves.
      (tuned-spinner-mode-line-label "Refreshing")
      (should (equal (string-width " [|] Pushing main to origin ")
                     (string-width tuned-spinner-mode-line)))
      (should (string-prefix-p " [|] Refreshing " (tuned-spinner-test--text)))
      ;; Stopping right away lingers instead of flashing off.
      (tuned-spinner-mode-line-stop)
      (should (tuned-spinner-running-p))
      ;; New work during the linger takes the same loader over.
      (tuned-spinner-mode-line-start "Staging")
      (should (string-prefix-p " [|] Staging " (tuned-spinner-test--text)))
      (tuned-spinner-mode-line-stop)
      (tuned-test--wait-for-slot (current-buffer))
      (should-not (tuned-spinner-running-p))
      (should-not tuned-spinner-mode-line))))

(ert-deftest tuned-spinner-slot-also-draws-each-frame ()
  "`:also' gets every frame the slot draws, and nil when the slot empties."
  (dolist (stop '(plain with-text))
    (with-temp-buffer
      (let ((tuned-spinner-show-delay 0)
            (tuned-spinner-min-duration 0)
            (tuned-spinner-style 'ascii)
            drawn)
        (tuned-spinner-mode-line-install)
        (tuned-spinner-mode-line-start "work" :also (lambda (frame) (push frame drawn)))
        (tuned-spinner-tick (current-buffer))
        (should (equal '("[/]" "[|]") (mapcar #'substring-no-properties drawn)))
        (if (eq stop 'plain)
            (tuned-spinner-mode-line-stop)
          (tuned-spinner-mode-line-stop "failed"))
        ;; The last call is the nil that clears it, made once.
        (should (null (car drawn)))
        (should (= 1 (cl-count nil drawn)))))))

(ert-deftest tuned-spinner-slot-shows-text-after-stop ()
  "A stop with text (an error) replaces the loader at once and stays."
  (with-temp-buffer
    (let ((tuned-spinner-show-delay 0))
      (tuned-spinner-mode-line-install)
      (tuned-spinner-mode-line-start "git blame")
      (tuned-spinner-mode-line-stop "git blame failed: 100% broken")
      (should-not (tuned-spinner-running-p))
      (should-not (tuned-spinner-mode-line-busy-p))
      ;; `%' is escaped, because the slot is a mode line construct.
      (should (equal " git blame failed: 100%% broken " tuned-spinner-mode-line))
      ;; The next start clears it.
      (tuned-spinner-mode-line-start "git blame")
      (should-not (string-match-p "failed" (or tuned-spinner-mode-line ""))))))

(ert-deftest tuned-spinner-tint-blends-toward-the-loader-colour ()
  "The tint moves the background by `tuned-spinner-tint' toward the accent."
  (cl-letf (((symbol-function 'display-color-cells) (lambda (&rest _) 16777216))
            ((symbol-function 'face-background) (lambda (&rest _) "#000000"))
            ((symbol-function 'face-foreground) (lambda (&rest _) "#ffffff")))
    (let ((tuned-spinner-tint 0.2))
      (should (equal "#333333" (tuned-spinner--tint-color 'mode-line-active))))
    (let ((tuned-spinner-tint nil))
      (should-not (tuned-spinner--tint-color 'mode-line-active)))))

;;; Selectable styles

(ert-deftest tuned-spinner-style-picks-its-frames-and-interval ()
  "Each style gives its own frames, and Pac-Man and the bounce have their own pace."
  (let ((tuned-spinner-style 'pacman))
    (should (equal (tuned-spinner-default-frames) tuned-spinner-pacman-frames))
    (should (= tuned-spinner-pacman-interval (tuned-spinner-default-interval))))
  (let ((tuned-spinner-style 'bounce))
    (should (equal (tuned-spinner-default-frames) tuned-spinner-bounce-frames))
    (should (= tuned-spinner-bounce-interval (tuned-spinner-default-interval))))
  (let ((tuned-spinner-style 'dots))
    (should (equal (tuned-spinner-default-frames) tuned-spinner-dot-frames))
    (should (= tuned-spinner-interval (tuned-spinner-default-interval)))))

(ert-deftest tuned-spinner-styles-keep-a-fixed-width ()
  "Every frame of every style is the same width, at most five cells."
  (dolist (frames (list tuned-spinner-pacman-frames tuned-spinner-bounce-frames
                        tuned-spinner-dot-frames tuned-spinner-frames))
    (let ((width (string-width (car frames))))
      (should (<= width 5))
      (dolist (frame frames)
        (should (= width (string-width frame)))))))

(ert-deftest tuned-spinner-bounce-is-plain-ascii ()
  "The bouncing bar is ASCII, so it draws the same on every display."
  (should (seq-every-p (lambda (c) (< c 128))
                       (apply #'concat tuned-spinner-bounce-frames))))

(ert-deftest tuned-spinner-pacman-frames-have-their-colours ()
  "Pac-Man is yellow, the power pellet blue, and a loader keeps those faces."
  (let ((frame (nth 0 tuned-spinner-pacman-frames)))
    (should (eq 'tuned-spinner-pacman (get-text-property 0 'face frame)))
    (should (eq 'tuned-spinner-power (get-text-property 4 'face frame))))
  (let ((tuned-spinner-style 'pacman) seen)
    (tuned-spinner-start (lambda (text) (push text seen)) :limit 1)
    (should (eq 'tuned-spinner-pacman (get-text-property 0 'face (car (last seen)))))
    (tuned-spinner-stop)))

(ert-deftest tuned-spinner-spin-turns-a-rotor ()
  "The spin style is a three-cell rotor turning - \\ | /, in that order."
  (let ((tuned-spinner-style 'spin))
    (should (equal (tuned-spinner-default-frames) '("[-]" "[\\]" "[|]" "[/]")))
    (should (= tuned-spinner-interval (tuned-spinner-default-interval))))
  (dolist (frame (mapcar (lambda (f) (apply #'string (seq-subseq (string-to-list f) 1 2)))
                         tuned-spinner-spin-frames))
    (should (= 1 (length frame))))
  (should (seq-every-p (lambda (f) (= 3 (string-width f))) tuned-spinner-spin-frames)))

(ert-deftest tuned-spinner-random-picks-from-its-pool ()
  "Random chooses a style from `tuned-spinner-random-styles', and sometimes differs."
  (let ((tuned-spinner-style 'random)
        (tuned-spinner-random-styles '(pacman bounce spin))
        seen)
    (dotimes (_ 60)
      (push (tuned-spinner--resolve-style) seen))
    (should (seq-every-p (lambda (style) (memq style '(pacman bounce spin))) seen))
    (should (> (length (delete-dups seen)) 1))))

(ert-deftest tuned-spinner-random-keeps-dots-out-when-they-cannot-draw ()
  "On a display without the dots, random does not choose the dot wave."
  (let ((tuned-spinner-style 'random)
        (tuned-spinner-random-styles '(dots spin)))
    (cl-letf (((symbol-function 'tuned-spinner--auto-dots-p) (lambda () nil)))
      (dotimes (_ 30)
        (should (eq 'spin (tuned-spinner--resolve-style)))))))

(ert-deftest tuned-spinner-random-frames-and-interval-agree ()
  "A loader that starts with random uses one style's frames and interval together."
  (let ((tuned-spinner-style 'random)
        (tuned-spinner-random-styles '(pacman bounce)))
    (dotimes (_ 20)
      (let ((state (tuned-spinner-start (lambda (_text) nil) :limit 1)))
        (unwind-protect
            (should (or (and (equal (plist-get state :frames) tuned-spinner-pacman-frames)
                             (= (plist-get state :interval) tuned-spinner-pacman-interval))
                        (and (equal (plist-get state :frames) tuned-spinner-bounce-frames)
                             (= (plist-get state :interval) tuned-spinner-bounce-interval))))
          (tuned-spinner-stop))))))

(ert-deftest tuned-spinner-frames-pad-to-the-same-pixel-width ()
  "On a graphical display every frame is padded to the widest frame's pixel width."
  (skip-unless (display-graphic-p))
  (dolist (frame (append tuned-spinner-bounce-frames tuned-spinner-spin-frames))
    (should (= (tuned-spinner--slot-pixel-width)
               (string-pixel-width (tuned-spinner--pad-frame frame))))))

(ert-deftest tuned-spinner-slot-blanks-survive-mode-line-compaction ()
  "The blanks of a frame are no-break spaces: `mode-line-compact' never merges them."
  (with-temp-buffer
    (let ((tuned-spinner-show-delay 0)
          (tuned-spinner-min-duration 0)
          (tuned-spinner-style 'bounce))
      (tuned-spinner-mode-line-install)
      (tuned-spinner-mode-line-start "work")
      (should tuned-spinner-mode-line)
      ;; No run of two plain spaces anywhere: compaction has nothing to merge.
      (should-not (string-search "  " tuned-spinner-mode-line))
      (dolist (frame tuned-spinner-bounce-frames)
        (should (= (string-width frame)
                   (string-width (tuned-spinner--hard-blanks frame)))))
      (tuned-spinner-mode-line-stop))))

(ert-deftest tuned-spinner-mode-line-frame-keeps-every-cell ()
  "A frame put in a mode line by hand has no run of plain spaces to compact."
  (dolist (frame (append tuned-spinner-bounce-frames tuned-spinner-spin-frames))
    (let ((ready (tuned-spinner-mode-line-frame frame)))
      (should-not (string-search "  " ready))
      (should (<= (string-width frame) (string-width ready))))))

;; ============================================================
;; tuned-ivy-spinner: counsel's asynchronous search
;; ============================================================

(require 'tuned-ivy-spinner)

(defmacro tuned-test--with-fake-search (live &rest body)
  "Run BODY with `process-live-p' and `process-status' seeing LIVE processes.
LIVE is a list of the fake processes that still run; others have exited."
  (declare (indent 1))
  `(let ((tuned-ivy-spinner--process nil)
         (minibuffer-setup-hook nil))
     (cl-letf (((symbol-function 'process-live-p)
                (lambda (p) (memq p ,live)))
               ((symbol-function 'process-status)
                (lambda (p) (if (memq p ,live) 'run 'exit))))
       ,@body)))

(ert-deftest tuned-ivy-spinner-starts-when-the-minibuffer-shows ()
  "A search started before the minibuffer gets its frame once it shows."
  (let ((live (list 'search)))
    (tuned-test--with-fake-search live
      (with-temp-buffer
        (should (eq (tuned-ivy-spinner--start 'search) 'search))
        (should-not (tuned-spinner-running-p))
        (should (memq #'tuned-ivy-spinner--start-when-shown minibuffer-setup-hook))
        (unwind-protect
            (progn
              (tuned-ivy-spinner--start-when-shown)
              (should (tuned-spinner-running-p))
              (should (overlayp tuned-ivy-spinner--overlay))
              (should-not (memq #'tuned-ivy-spinner--start-when-shown
                                minibuffer-setup-hook)))
          (tuned-ivy-spinner--stop-in (current-buffer)))
        (should-not (tuned-spinner-running-p))
        (should-not (overlay-buffer tuned-ivy-spinner--overlay))))))

(ert-deftest tuned-ivy-spinner-does-not-start-for-a-finished-search ()
  "A search that ended before the minibuffer showed starts no frame."
  (tuned-test--with-fake-search nil
    (with-temp-buffer
      (tuned-ivy-spinner--start 'search)
      (tuned-ivy-spinner--start-when-shown)
      (should-not (tuned-spinner-running-p)))))

(ert-deftest tuned-ivy-spinner-only-the-newest-search-stops-it ()
  "The late sentinel of a killed search leaves the newest search's frame."
  (let ((live (list 'new)))
    (tuned-test--with-fake-search live
      (with-temp-buffer
        (cl-letf (((symbol-function 'active-minibuffer-window)
                   (lambda () (selected-window)))
                  ((symbol-function 'window-buffer)
                   (let ((buffer (current-buffer))) (lambda (&rest _) buffer))))
          (unwind-protect
              (progn
                (setq tuned-ivy-spinner--process 'new)
                (tuned-ivy-spinner--start-here)
                (tuned-ivy-spinner--stop 'old "killed\n")
                (should (tuned-spinner-running-p))
                (setq live nil)
                (tuned-ivy-spinner--stop 'new "finished\n")
                (should-not (tuned-spinner-running-p))
                (should-not tuned-ivy-spinner--process))
            (tuned-ivy-spinner--stop-in (current-buffer))))))))

(ert-deftest tuned-ivy-spinner-clears-when-the-minibuffer-exits ()
  "Leaving the minibuffer mid-search stops its frame and the queued start."
  (let ((live (list 'search)))
    (tuned-test--with-fake-search live
      (with-temp-buffer
        (tuned-ivy-spinner--start-here)
        (add-hook 'minibuffer-setup-hook #'tuned-ivy-spinner--start-when-shown)
        (tuned-ivy-spinner--exit)
        (should-not (tuned-spinner-running-p))
        (should-not minibuffer-setup-hook)))))
(ert-deftest tuned-spinner-loaders-of-one-buffer-are-independent ()
  "Starting or stopping one feature's loader leaves the others running."
  (with-temp-buffer
    (let (first second)
      (cl-flet ((one (frame) (setq first frame))
                (two (frame) (setq second frame)))
        (let ((one #'one) (two #'two))
          (unwind-protect
              (progn
                (tuned-spinner-start one)
                (tuned-spinner-start two)
                (tuned-spinner-stop nil two)
                (should (tuned-spinner-running-p nil one))
                (should-not (tuned-spinner-running-p nil two))
                (should first)
                (should-not second))
            (tuned-spinner-stop)))))))

(ert-deftest tuned-spinner-slot-survives-another-loader ()
  "Another loader of the buffer neither blanks nor stops the slot."
  (with-temp-buffer
    (let ((tuned-spinner-show-delay 0)
          (tuned-spinner-min-duration 0))
      (unwind-protect
          (progn
            (tuned-spinner-mode-line-start "git")
            (tuned-spinner-start #'ignore)
            (tuned-spinner-stop nil #'ignore)
            (should tuned-spinner-mode-line)
            (should (tuned-spinner-running-p)))
        (tuned-spinner-mode-line-stop)))))

(ert-deftest tuned-spinner-slot-ends-at-its-limit ()
  "A slot past its frame limit is not left busy and blank."
  (with-temp-buffer
    (let ((tuned-spinner-show-delay 0))
      (unwind-protect
          (progn
            (tuned-spinner-mode-line-start "work" :limit 1)
            (tuned-spinner-tick)
            (tuned-spinner-tick)
            (should-not (tuned-spinner-mode-line-busy-p))
            (should-not tuned-spinner-mode-line))
        (tuned-spinner-stop)))))

(ert-deftest tuned-spinner-draw-center-keeps-the-text ()
  "The centred loader adds no text, moves with the window and goes away."
  (save-window-excursion
    (with-temp-buffer
      (set-window-buffer (selected-window) (current-buffer))
      (let ((overlay (tuned-spinner-draw-center nil "load")))
        (should (string-match-p "\\`\n+ +load\\'"
                                (overlay-get overlay 'before-string)))
        (should (equal (buffer-string) ""))
        (should (eq overlay (tuned-spinner-draw-center overlay "again")))
        (should-not (tuned-spinner-draw-center overlay nil))
        (should-not (overlay-buffer overlay)))
      ;; On placeholder lines it takes the middle one and adds none.
      (insert (make-string 200 ?\n))
      (set-window-start (selected-window) (point-min))
      (let ((overlay (tuned-spinner-draw-center nil "load" 'in-place)))
        (should (string-match-p "\\` +load\\'"
                                (overlay-get overlay 'before-string)))
        (should (= (line-number-at-pos (overlay-start overlay))
                   (1+ (/ (window-body-height) 2))))))))

(ert-deftest tuned-spinner-mode-line-fail-shows-the-first-line ()
  "A failure shows the first line of the output, or says it is unknown."
  (with-temp-buffer
    (tuned-spinner-mode-line-fail "git blame" "\nfatal: no such path\nmore\n")
    (should (string-match-p "git blame failed: fatal: no such path "
                            tuned-spinner-mode-line))
    (tuned-spinner-mode-line-fail "dired" " \n")
    (should (string-match-p "dired failed: unknown error"
                            tuned-spinner-mode-line))))
