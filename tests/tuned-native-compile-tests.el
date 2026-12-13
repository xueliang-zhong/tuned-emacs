;;; tuned-native-compile-tests.el --- tests for native and byte compile queue -*- lexical-binding: t; -*-

;; Run: emacs --batch -Q -L tuned-emacs/lisp -L tuned-emacs/tests \
;;        -l tuned-emacs/tests/tuned-native-compile-tests.el \
;;        -f ert-run-tests-batch-and-exit

(require 'ert)
(require 'tuned-core)
(require 'cl-lib)
(require 'tuned-native-compile)

(ert-deftest tuned-native-compile-label-names-the-kind ()
  "The spinner says what is running: native or byte."
  (should (equal "native-compiling x" (tuned-native-compile--label "x" 'native)))
  (should (equal "byte-compiling x" (tuned-native-compile--label "x" 'byte))))

(ert-deftest tuned-native-compile-request-passes-the-kind-to-the-child ()
  "A byte request starts its child as a byte compile, not a native one."
  (let ((tuned-native-compile--pending nil)
        (tuned-native-compile--tasks nil)
        (kinds nil)
        (proc nil))
    (unwind-protect
        (cl-letf (((symbol-function 'tuned-native-compile--start-process)
                   (lambda (_file _args kind _callback)
                     (push kind kinds)
                     (setq proc (start-process "tuned-nc-kind-test" nil "sleep" "100"))))
                  ((symbol-function 'tuned-native-compile--buffer)
                   (lambda () (get-buffer-create " *tuned-nc-kind-test*"))))
          (tuned-native-compile-request "/fake/bytes.el" nil 'byte)
          (should (equal '(byte) kinds)))
      (ignore-errors (tuned-async-queue-clear 'tuned-native-compile))
      (when (processp proc) (ignore-errors (delete-process proc)))
      (kill-buffer " *tuned-nc-kind-test*"))))

(ert-deftest tuned-async-byte-compile-refuses-what-is-not-an-el-source ()
  "A compressed Emacs library cannot be byte-compiled in place."
  (should-error (tuned-async-byte-compile "/fake/org.el.gz") :type 'user-error))

(ert-deftest tuned-async-byte-compile-refuses-a-read-only-folder ()
  "A source whose .elc folder is not writable is refused before queueing."
  (cl-letf (((symbol-function 'file-writable-p) (lambda (_) nil)))
    (should-error (tuned-async-byte-compile "/fake/read-only.el") :type 'user-error)))

(ert-deftest tuned-async-byte-compile-real-child-writes-the-elc ()
  "A child Emacs byte-compiles a real file and reports the .elc path."
  (let* ((dir (make-temp-file "tuned-bc-test-" t))
         (source (expand-file-name "bytes-probe.el" dir))
         (done nil))
    (unwind-protect
        (progn
          (with-temp-file source
            (insert ";;; bytes-probe.el --- probe -*- lexical-binding: t; -*-\n"
                    "(defun tuned-bc-probe-fn () 42)\n"
                    "(provide 'bytes-probe)\n"))
          (tuned-async-byte-compile
           source
           (lambda (proc) (setq done proc)))
          (with-timeout (60 (error "The child did not finish"))
            (while (not done) (accept-process-output nil 0.1)))
          (let ((result (tuned-async-evaluate-result done)))
            (should (eq :ok (car-safe result)))
            (should (equal (concat source "c") (cadr result)))
            (should (file-exists-p (concat source "c")))))
      (delete-directory dir t))))

(ert-deftest tuned-native-compile-reload-replaces-a-loaded-source-with-its-elc ()
  "A byte compile of a source loaded here is loaded again, so the session runs the new code."
  (require 'bytecomp)
  (let* ((dir (make-temp-file "tuned-reload-test-" t))
         (source (expand-file-name "reload-probe.el" dir))
         (elc (concat source "c")))
    (unwind-protect
        (progn
          (with-temp-file source
            (insert ";;; reload-probe.el --- probe -*- lexical-binding: t; -*-\n"
                    "(defun tuned-nc-reload-probe () 1)\n"
                    "(provide 'reload-probe)\n"))
          (load source nil 'nomessage)
          (should (tuned-native-compile--loaded-p source))
          (should (= 1 (tuned-nc-reload-probe)))
          (with-temp-file source
            (insert ";;; reload-probe.el --- probe -*- lexical-binding: t; -*-\n"
                    "(defun tuned-nc-reload-probe () 2)\n"
                    "(provide 'reload-probe)\n"))
          (byte-compile-file source)
          (should (tuned-native-compile--reload elc))
          (should (= 2 (tuned-nc-reload-probe))))
      (delete-directory dir t))))

(ert-deftest tuned-native-compile-reload-leaves-an-unloaded-source-alone ()
  "A source this session never loaded is not loaded by a byte compile."
  (let* ((dir (make-temp-file "tuned-reload-test-" t))
         (source (expand-file-name "never-loaded-probe.el" dir))
         (elc (concat source "c")))
    (unwind-protect
        (progn
          (with-temp-file source
            (insert ";;; never-loaded-probe.el --- probe -*- lexical-binding: t; -*-\n"
                    "(defun tuned-nc-never-loaded-probe () 3)\n"))
          (require 'bytecomp)
          (byte-compile-file source)
          (should-not (tuned-native-compile--loaded-p source))
          (should-not (tuned-native-compile--reload elc))
          (should-not (fboundp 'tuned-nc-never-loaded-probe)))
      (delete-directory dir t))))

(defun tuned-native-compile-tests--switching-source (folder value)
  "Write a source file in FOLDER that switches buffers when it loads.
It defines a function returning VALUE.  Return its path."
  (let ((file (expand-file-name "switching-probe.el" folder)))
    (with-temp-file file
      (insert ";;; switching-probe.el --- probe -*- lexical-binding: t; -*-\n"
              (format "(defun tuned-nc-switching-probe () %d)\n" value)
              "(set-buffer (get-buffer-create \" tuned-nc-probe-elsewhere\"))\n"
              "(provide 'switching-probe)\n"))
    file))

(ert-deftest tuned-native-compile-reload-keeps-the-current-buffer ()
  "Loading the new .elc may switch buffers; the caller's buffer is kept."
  (require 'bytecomp)
  (let* ((dir (make-temp-file "tuned-reload-buffer-" t))
         (source (tuned-native-compile-tests--switching-source dir 1))
         (elc (concat source "c"))
         (here (generate-new-buffer " tuned-nc-probe-here")))
    (unwind-protect
        (with-current-buffer here
          (load source nil 'nomessage)
          (tuned-native-compile-tests--switching-source dir 2)
          (byte-compile-file source)
          (with-current-buffer here
            (tuned-native-compile--reload elc)
            (should (eq here (current-buffer)))))
      (kill-buffer here)
      (when-let* ((other (get-buffer " tuned-nc-probe-elsewhere")))
        (kill-buffer other))
      (delete-directory dir t))))

(ert-deftest tuned-native-compile-finish-writes-the-monitor-not-the-current-buffer ()
  "The report of a finished byte compile goes to the monitor, even if the load switched buffers."
  (require 'bytecomp)
  (let* ((dir (make-temp-file "tuned-finish-buffer-" t))
         (source (tuned-native-compile-tests--switching-source dir 1))
         (elc (concat source "c"))
         (monitor (get-buffer-create " tuned-nc-monitor-probe"))
         (home (generate-new-buffer " tuned-nc-home-probe")))
    (unwind-protect
        (progn
          (load source nil 'nomessage)
          (tuned-native-compile-tests--switching-source dir 2)
          (byte-compile-file source)
          (with-current-buffer monitor (erase-buffer))
          (with-current-buffer home
            (cl-letf (((symbol-function 'tuned-async-evaluate-result)
                       (lambda (_proc) (list :ok elc)))
                      ((symbol-function 'tuned-spinner-mode-line-stop) (lambda (&rest _) nil))
                      ((symbol-function 'tuned-native-compile--show) (lambda () nil)))
              (tuned-native-compile--finish monitor "probe" nil 1 'byte))
            (should (string-match-p "Loaded it in this Emacs"
                                    (with-current-buffer monitor (buffer-string))))
            (should-not (string-match-p "Compiled probe"
                                        (buffer-string)))))
      (kill-buffer home)
      (kill-buffer monitor)
      (when-let* ((other (get-buffer " tuned-nc-probe-elsewhere")))
        (kill-buffer other))
      (delete-directory dir t))))

(ert-deftest tuned-native-compile-buffer-is-not-shown-by-a-job ()
  "Getting the monitor buffer for a job does not display it: a closed monitor stays closed."
  (let ((shown 0))
    (cl-letf (((symbol-function 'tuned-windows-display-buffer)
               (lambda (&rest _) (cl-incf shown))))
      (let ((buffer (tuned-native-compile--buffer)))
        (should (buffer-live-p buffer))
        (should (= 0 shown))
        (kill-buffer buffer)))))

(ert-deftest tuned-native-compile-show-displays-once-when-not-visible ()
  "On a failure the monitor is shown, but not again while it is already visible."
  (let ((shown 0))
    (cl-letf (((symbol-function 'tuned-windows-display-buffer)
               (lambda (&rest _) (cl-incf shown)))
              ((symbol-function 'get-buffer-window) (lambda (&rest _) nil)))
      (tuned-native-compile--show)
      (should (= 1 shown)))
    (cl-letf (((symbol-function 'tuned-windows-display-buffer)
               (lambda (&rest _) (cl-incf shown)))
              ((symbol-function 'get-buffer-window) (lambda (&rest _) 'window)))
      (tuned-native-compile--show)
      (should (= 1 shown)))
    (kill-buffer (tuned-native-compile--buffer))))

(ert-deftest tuned-native-compile-monitor-is-a-panel-tab ()
  "With the panel on, the compile monitor *tuned-async-compile* is a panel tab."
  (require 'tuned-panel)
  (let ((tuned-panel--pins nil)
        (tuned-panel--last nil))
    (save-window-excursion
      (delete-other-windows)
      (let ((tuned-panel-mode t))
        (unwind-protect
            (progn
              (tuned-native-compile--show)
              (let ((buffer (get-buffer "*tuned-async-compile*")))
                (should (eq buffer (window-buffer (tuned-panel-window))))
                (should (equal " Compile " (tuned-panel--tab-name buffer)))))
          (when-let* ((window (tuned-panel-window)))
            (delete-window window))
          (when-let* ((buffer (get-buffer "*tuned-async-compile*")))
            (kill-buffer buffer)))))))

(defvar package-native-compile)
(defvar native-comp-jit-compilation)
(defvar native-comp-enable-subr-trampolines)

(ert-deftest tuned-native-compile-off-says-so-and-compiles-nothing ()
  "With native compilation off, the commands only write that it is."
  (let ((native-comp-jit-compilation t)
        (native-comp-enable-subr-trampolines t)
        (package-native-compile t))
    (unwind-protect
        (save-window-excursion
          (tuned-disable-native-compilation)
          (should-not native-comp-jit-compilation)
          (should-not native-comp-enable-subr-trampolines)
          (should-not package-native-compile)
          (with-temp-buffer
            (emacs-lisp-mode)
            (insert "(defun f ())")
            (emacs-lisp-native-compile)
            (should (equal (buffer-string) "(defun f ())")))
          (with-current-buffer "*Native Compile*"
            (should (string-match-p "turned off for now" (buffer-string))))
          (should-not (native-compile 'car))
          (should-not (native-compile-async "no-such-file.el")))
      (dolist (command tuned-native-compile-commands)
        (advice-remove command #'tuned-native-compile-disabled))
      (dolist (function '(native-compile native-compile-async))
        (advice-remove function #'ignore))
      (when (get-buffer "*Native Compile*")
        (kill-buffer "*Native Compile*")))))

(provide 'tuned-native-compile-tests)
;;; tuned-native-compile-tests.el ends here

(ert-deftest tuned-native-compile-shows-the-monitor-once-per-batch ()
  "A batch shows the monitor when it starts, not for each file queued behind it."
  (let ((tuned-native-compile--pending nil)
        (tuned-native-compile--tasks nil)
        (shown 0)
        (proc nil))
    (unwind-protect
        (cl-letf (((symbol-function 'tuned-native-compile--start-process)
                   (lambda (&rest _)
                     (setq proc (start-process "tuned-batch-test" nil "sleep" "100"))))
                  ((symbol-function 'tuned-native-compile--buffer)
                   (lambda () (get-buffer-create " *tuned-batch-test*")))
                  ((symbol-function 'tuned-native-compile--show)
                   (lambda () (cl-incf shown))))
          (tuned-native-compile-request "/fake/one.el" nil 'byte)
          (tuned-native-compile-request "/fake/two.el" nil 'byte)
          (tuned-native-compile-request "/fake/three.el" nil 'native)
          (should (= 1 shown)))
      (ignore-errors (tuned-async-queue-clear 'tuned-native-compile))
      (when (processp proc) (ignore-errors (delete-process proc)))
      (kill-buffer " *tuned-batch-test*"))))
