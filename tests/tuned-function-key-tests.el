;;; tuned-function-key-tests.el --- F5-F9 against the Lean model -*- lexical-binding: t; -*-

;; lean/Tuned/FunctionKeys.lean says what F5 to F8 do to a frame.  Here real
;; presses and the model are run over the same frames, made by random walks of
;; presses and other window commands; any difference fails.  Needs `lake'.

;;; Code:

(require 'ert)
(require 'cl-lib)
(require 'seq)
(require 'tuned-windows)
(require 'tuned-panel)
(require 'tuned-tagbar)
(require 'tuned-dired)
(require 'tuned-eshell)
(require 'tuned-async-eshell)
(require 'tuned-git-status)
;; tuned-home turns recentf on, which writes its file at exit.
(defvar recentf-save-file)
(defvar recentf-auto-cleanup)
(let ((file (make-temp-file "tuned-fkey-recentf-" nil ".eld")))
  (setq recentf-save-file file recentf-auto-cleanup 'never)
  (add-hook 'kill-emacs-hook (lambda () (ignore-errors (delete-file file)))))
(require 'tuned-home)

(defconst tuned-fkey-test--root
  (file-name-as-directory
   (expand-file-name ".." (file-name-directory
                           (or load-file-name buffer-file-name))))
  "The tuned-emacs checkout, captured while this file is loaded.")

(defvar eshell-mode-hook nil)

(defconst tuned-fkey-test--tools
  ;; The author's shell is the async one, a new user's is eshell.
  '((?s eshell-mode tuned-async-eshell-mode) (?f . tuned-dired-mode)
    (?t . tuned-tagbar-mode) (?g . tuned-git-status-mode)))

(defconst tuned-fkey-test--keys
  '((author (?s . xueliang-eshell-popup) (?f . xueliang-dired-sidebar)
            (?t . xueliang-tagbar) (?g . xueliang-git-status-toggle))
    (user (?s . my-toggle-shell) (?f . my-toggle-files)
          (?t . my-toggle-tags) (?g . my-toggle-git-status))))

(defun tuned-fkey-test--tool (buffer)
  "The model's letter for the tool BUFFER is, or ?-."
  (with-current-buffer buffer
    (or (car (seq-find (lambda (entry)
                         (apply #'derived-mode-p (ensure-list (cdr entry))))
                       tuned-fkey-test--tools))
        ?-)))

(defun tuned-fkey-test--window (window)
  "WINDOW as the four characters of the model."
  (string (tuned-fkey-test--tool (window-buffer window))
          ;; A panel filling the frame has no `window-side' left.
          (pcase (or (window-parameter window 'window-side)
                     (and (tuned-panel--maximized-p)
                          (eq window tuned-panel--maximized)
                          (tuned-panel--window-side window)))
            ('left ?l) ('bottom ?b) ('right ?r) (_ ?-))
          (if (window-parameter window 'tuned-panel) ?1 ?0)
          (if (and (tuned-panel--maximized-p)
                   (eq window tuned-panel--maximized))
              ?1 ?0)))

(defun tuned-fkey-test--frame ()
  (mapcar #'tuned-fkey-test--window (window-list nil 'nomini)))

(defun tuned-fkey-test--crowded-p (key)
  "Non-nil when the panel KEY's tool goes to does not fit beside the others."
  (when-let* ((side (pcase key ((or ?f ?t) 'left) (?g 'right))))
    (let ((columns (round (* (tuned-panel--own-size side) (frame-width)))))
      (and (window-with-parameter 'window-side) ; else the root is the main one
           (> columns (- (window-sizable (window-main-window) (- columns)
                                         'horizontal)))))))

(defun tuned-fkey-test--relevant (windows)
  "WINDOWS that show a tool or are panels, sorted: all the model speaks of."
  (sort (seq-remove (lambda (w) (and (eq (aref w 0) ?-) (eq (aref w 2) ?0)))
                    windows)
        #'string<))

(defun tuned-fkey-test--tidy-p (windows)
  "The model's `Tidy'."
  (seq-every-p (lambda (w)
                 (and (eq (aref w 3) ?0)
                      (or (eq (aref w 0) ?-)
                          (and (eq (aref w 2) ?1)
                               (eq (aref w 1) (pcase (aref w 0)
                                                ((or ?f ?t) ?l) (?s ?b) (?g ?r)))))))
               windows))

(defvar tuned-fkey-test--width 240
  "Columns of the walk's frame: 80 has no room for two panels and splits.")

(defun tuned-fkey-test--room ()
  (set-frame-size nil tuned-fkey-test--width 70))

(defun tuned-fkey-test--setup ()
  "Load both sets of keys and turn the panels on."
  ;; The author's commands call some Evil functions.
  (dolist (function '(evil-append-line evil-insert-state))
    (unless (fboundp function) (defalias function #'ignore)))
  (let ((eshell-mode-hook eshell-mode-hook)
        (inhibit-message t))
    (load (expand-file-name "configs/xueliang-commands.el" tuned-fkey-test--root)
          nil t t)
    (load (expand-file-name "configs/config.el" tuned-fkey-test--root) nil t t))
  (xueliang-panel-layout-setup)
  (tuned-windows-mode 1)
  (tuned-panel-mode 1))

(defvar tuned-fkey-test--log nil
  "What this walk did, newest first, to replay a failure.")

(defun tuned-fkey-test--disturb (random)
  "Do one of the things a user does between two presses; RANDOM picks it."
  (let* ((windows (window-list nil 'nomini))
         (window (nth (funcall random (length windows)) windows))
         (tools (seq-filter (lambda (b) (/= (tuned-fkey-test--tool b) ?-))
                            (buffer-list))))
    (ignore-errors
      (push (list 'disturb (buffer-name (window-buffer window))) tuned-fkey-test--log)
      (pcase (let ((what (funcall random 6)))
               (setcar (car tuned-fkey-test--log)
                       (nth what '(select show-tool split delete maximize hide-panels)))
               what)
        ;; The cursor anywhere.
        (0 (select-window window))
        ;; A tool in an editing window, as `C-x b' gets it there.
        (1 (when (and tools (not (window-parameter window 'window-side)))
             (set-window-buffer window (nth (funcall random (length tools)) tools))))
        (2 (unless (window-parameter window 'window-side)
             (split-window window nil (if (= 0 (funcall random 2)) 'right 'below))))
        (3 (delete-window window))
        (4 (when (window-parameter window 'tuned-panel)
             (select-window window)
             (tuned-panel-maximize)))
        (5 (tuned-panel-toggle))))))

(defun tuned-fkey-test--settle ()
  "What the command loop does between two commands; batch Emacs does not."
  (ignore-errors (run-hooks 'post-command-hook))
  (sit-for 0.01))                       ; the panel tidies up in a timer

(defun tuned-fkey-test--walk (impl seed steps)
  "Walk STEPS with IMPL's keys from SEED.
Return a list of (CASE BEFORE AFTER TOOL ERROR), one for each press."
  (let* ((state seed)
         (random (lambda (n)
                   (setq state (logand (+ (* state 1103515245) 12345) #x7fffffff))
                   (mod (ash state -8) n)))
         (default-directory tuned-fkey-test--root)
         records)
    (setq tuned-fkey-test--log nil)
    (delete-other-windows)
    (switch-to-buffer (find-file-noselect
                       (expand-file-name "configs/config.el" tuned-fkey-test--root)))
    (dotimes (_ steps)
      (tuned-fkey-test--settle)
      (if (< (funcall random 10) 4)
          (tuned-fkey-test--disturb random)
        (let* ((key (nth (funcall random 4) '(?s ?f ?t ?g)))
               (before (tuned-fkey-test--frame))
               (case (format "%c\t%c\t%s"
                             (if (tuned-fkey-test--crowded-p key) ?1 ?0)
                             key (string-join before ",")))
               (command (alist-get key (alist-get impl tuned-fkey-test--keys)))
               (failure (condition-case err
                            (progn (let ((inhibit-message t))
                                     (call-interactively command))
                                   nil)
                          (error (error-message-string err)))))
          (tuned-fkey-test--settle)
          (push (list (if (eq impl 'author) 'a 'u) key) tuned-fkey-test--log)
          (push (list case before (tuned-fkey-test--frame) key failure
                      (reverse tuned-fkey-test--log))
                records))))
    (nreverse records)))

(defun tuned-fkey-test--model (cases)
  "What the Lean model says of CASES."
  (let ((file (make-temp-file "tuned-fkeys-" nil ".txt"
                              (concat (string-join cases "\n") "\n")))
        (default-directory (expand-file-name "lean" tuned-fkey-test--root)))
    (unwind-protect
        (with-temp-buffer
          (should (zerop (call-process "lake" nil (list t nil) nil
                                       "-q"
                                       "exe" "tuned-check" "fkeys" file)))
          ;; A press may leave nothing the model speaks of: keep the empty lines.
          (butlast (split-string (buffer-string) "\n")))
      (delete-file file))))

(defun tuned-fkey-test--shows (key windows)
  (seq-some (lambda (w) (eq (aref w 0) key)) windows))

(defun tuned-fkey-test--clean ()
  "Back to one editing window with no panel state left over."
  (ignore-errors (tuned-tagbar-close))
  (dolist (window (window-list nil 'nomini))
    (set-window-parameter window 'tuned-panel nil)
    (set-window-parameter window 'window-side nil)
    (set-window-dedicated-p window nil))
  (delete-other-windows)
  (tuned-fkey-test--room)
  (switch-to-buffer (get-buffer-create "*fkey-start*") nil t)
  (dolist (buffer (buffer-list))
    (when (and (buffer-live-p buffer)
               (or (/= (tuned-fkey-test--tool buffer) ?-)
                   (string-prefix-p "*tuned-panel" (buffer-name buffer))))
      (let (kill-buffer-query-functions) (kill-buffer buffer))))
  (setq tuned-panel--last nil tuned-panel--last-side nil tuned-panel--moved nil
        tuned-panel--hidden nil tuned-panel--pins nil tuned-panel--reopen nil
        tuned-panel--maximized nil tuned-panel--maximized-previous nil
        tuned-panel--maximized-others nil tuned-panel--maximized-side nil))

(ert-deftest tuned-fkeys-agree-with-the-model ()
  "Real presses of F5-F8 change the frame as the Lean model says.
Every press must also flip whether the tool shows, from whatever frame:
the model's theorem `press_toggles', checked here on the running code."
  (skip-unless (executable-find "lake"))
  (skip-unless (executable-find "git"))
  (tuned-fkey-test--setup)
  ;; Only windows are compared: no shell needs its child Emacs.
  (cl-letf (((symbol-function 'tuned-async-eshell--start-worker) #'ignore))
  (let (records problems (presses 0) (tidy 0) (crowded 0) (full 0))
    (dolist (width '(240 100 80))
      (let ((tuned-fkey-test--width width))
        (dolist (impl '(author user))
          (dotimes (seed 16)
            (tuned-fkey-test--clean)
            (setq records
                  (append records
                          (tuned-fkey-test--walk impl (+ width seed) 60)))))))
    (tuned-fkey-test--clean)
    (cl-loop
     for (case before after key failure nil) in records
     for said in (tuned-fkey-test--model (mapcar #'car records))
     do (let ((model (split-string said "," t)))
          (cond
           ;; Too narrow for the panel even alone: it says so and does nothing.
           ((and failure (string-match-p "No room for the" failure))
            (cl-incf full)
            (unless (equal before after)
              (push (list 'changed-on-error case after) problems)))
           (t
            (cl-incf presses)
            (when (eq (aref case 0) ?1) (cl-incf crowded))
            (when failure
              (push (list 'error case failure) problems))
            (when (eq (not (tuned-fkey-test--shows key before))
                      (not (tuned-fkey-test--shows key after)))
              (push (list 'not-toggled case 'real after) problems))
            ;; A quit window brings back a buffer the model cannot know, so
            ;; whole frames are compared from tidy ones only.
            (when (and (tuned-fkey-test--tidy-p before)
                       (eq (aref case 0) ?0))
              (cl-incf tidy)
              (unless (equal (tuned-fkey-test--relevant model)
                             (tuned-fkey-test--relevant after))
                (push (list 'differs case 'model said 'real after)
                      problems)))))))
    (message "fkeys: %d presses, %d tidy, %d crowded, %d no room, %d problems"
             presses tidy crowded full (length problems))
    (should (> presses 1500))
    (should (> tidy 500))
    (should (> crowded 20))
    (should-not (seq-take (nreverse problems) 8)))))

;; F9 is not a toggle, so it is not in the model: from every window of the
;; same random frames it must select the home screen.
(ert-deftest tuned-fkeys-f9-shows-home-from-any-window ()
  (skip-unless (executable-find "git"))
  (tuned-fkey-test--setup)
  (let ((checked 0) problems)
    (dotimes (seed 10)
      (tuned-fkey-test--clean)
      (tuned-fkey-test--walk 'user (1+ seed) 30)
      (dolist (window (window-list nil 'nomini))
        (when (window-live-p window)
          (select-window window)
          (let ((from (buffer-name)))
            (condition-case err
                (let ((inhibit-message t))
                  (call-interactively #'tuned-home)
                  (tuned-fkey-test--settle)
                  (unless (equal (buffer-name (window-buffer))
                                 tuned-home-buffer-name)
                    (push (list from 'shows (buffer-name (window-buffer)))
                          problems)))
              (error (push (list from (error-message-string err)) problems))))
          (cl-incf checked))))
    (tuned-fkey-test--clean)
    (should (> checked 10))
    (should-not problems)))

;; The premise of `lookup_reaches_global': no keymap above the global one
;; binds F5 to F9, in any Evil state, in any kind of buffer.
(ert-deftest tuned-fkeys-reach-their-commands-in-every-state ()
  (skip-unless (require 'evil nil t))
  (declare-function evil-change-state "evil-core")
  (let ((map (make-sparse-keymap)) (keys '("<f5>" "<f6>" "<f7>" "<f8>" "<f9>"))
        (checked 0) problems)
    (dolist (key keys)
      (keymap-set map key #'ignore))
    (let ((global (current-global-map)))
      (unwind-protect
          (progn
            (use-global-map (make-composed-keymap map global))
            (dolist (mode '(fundamental-mode text-mode emacs-lisp-mode org-mode
                            dired-mode tuned-dired-mode eshell-mode help-mode
                            Info-mode compilation-mode grep-mode ibuffer-mode
                            diff-mode magit-status-mode messages-buffer-mode
                            special-mode tuned-tagbar-mode tuned-git-status-mode
                            tuned-jobs-mode tuned-home-mode
                            tuned-panel-launcher-mode minibuffer-mode))
              (when (fboundp mode)
                (with-temp-buffer
                  (ignore-errors (funcall mode))
                  (save-window-excursion
                    (switch-to-buffer (current-buffer) nil t)
                    (dolist (state '(normal insert visual motion emacs replace
                                     operator))
                      (ignore-errors (evil-change-state state))
                      (dolist (key keys)
                        (cl-incf checked)
                        (unless (eq (key-binding (kbd key)) #'ignore)
                          (push (list mode state key (key-binding (kbd key)))
                                problems)))))))))
        (use-global-map global)))
    (should (> checked 500))
    (should-not problems)))

(provide 'tuned-function-key-tests)
;;; tuned-function-key-tests.el ends here
