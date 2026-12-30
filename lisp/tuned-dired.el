;;; tuned-dired.el --- Async dired-style browser with async previews -*- lexical-binding: t; -*-

;; Author: Xueliang Zhong
;; Version: 0.1.0
;; Package-Requires: ((emacs "30.1") (tuned-async "0.1.0") (tuned-windows "0.1.0"))
;; Keywords: files, convenience

;;; Commentary:
;; `tuned-dired' keeps the look and keys of Dired.  The first listing of a
;; session is always asynchronous, on every platform: it pays for Dired's
;; font-lock, the first rendering and the window, and doing that inside the
;; first command would only move the wait into the window that is opening.
;; Once that listing has warmed Emacs, a small local folder on macOS or Linux
;; is probed and listed at once inside Emacs, with no process, loader or job:
;; the predicted cost is lower than starting anything.  A bigger, remote or
;; unreadable folder, and every folder on Windows, shows an empty window with
;; the same animated loader as GBlame in the middle of the window and in the
;; mode-line slot; a refresh
;; keeps the old listing on screen until the new one arrives, with only the
;; mode-line loader.  Nothing about listing a big directory blocks Emacs.
;;
;; The buffer is a derived `dired-mode', so all of Dired's file operations,
;; marks, sorting and font-lock still work.  Only the reading of a directory
;; is replaced: `revert-buffer-function' points at the async loader, so `g'
;; and Dired's own refresh paths are asynchronous too.
;;
;; Navigation follows the old configuration:
;;   h           up a directory, in this window
;;   l / RET     open the file in a source window, or cd here for a directory
;;   TAB         preview the entry at point in a source window
;;
;; Pointing at a file for `tuned-dired-preview-idle' seconds (0.3 s by default)
;; starts the same preview.  File previews run `file' and then `head' in the
;; background, so they are bounded work even for a huge file.  Folders, `.'
;; and `..' have no preview: there is nothing to show, and entering them is
;; what RET and `l' do.  The preview buffer carries the GBlame spinner while a
;; file loads.  A byte-compiled
;; `.elc' file is shown as text, because its comments and docstrings are still
;; readable.  A binary file or a special file says "No preview available"
;; instead of dumping bytes into the buffer.  The preview is a view, never a
;; place to edit: selecting its window replaces it with the entry's own buffer,
;; so point and typing land in the file.  If the entry has disappeared, the
;; preview is emptied rather than left with stale text that could be mistaken
;; for the file.

;;; Code:

(eval-when-compile (require 'tuned-tel))

(require 'tuned-help) ; the ? key
(require 'cl-lib)        ; cl-letf around `insert-directory'
(require 'dired)
(require 'seq)           ; seq-find, seq-take
(require 'subr-x)        ; string-trim, string-empty-p
(require 'tuned-async)   ; owned processes
(require 'tuned-spinner) ; the loader
(require 'tuned-windows) ; source and special windows do not mix
(require 'evil nil t)    ; optional: the normal-state bindings below

;; `tuned-jobs' loads on the first task, not at startup.
(autoload 'tuned-jobs-register "tuned-jobs" nil nil)
;; `ls-lisp' is loaded only when a small folder is listed in process.
(defvar ls-lisp-use-insert-directory-program)

(defgroup tuned-dired nil
  "Asynchronous Dired-style file browser."
  :group 'dired
  :group 'convenience)

(defcustom tuned-dired-listing-switches "-alh"
  "Switches passed to `ls' when `tuned-dired' lists a directory.
Human-readable sizes and hidden files are on by default."
  :type 'string
  :group 'tuned-dired)

(defcustom tuned-dired-in-process-max-entries 200
  "Largest folder `tuned-dired' lists inside Emacs, without an async job.
Once the first listing of a session has warmed Emacs, `tuned-dired--probe'
reads at most one name past this limit; a folder within it is listed at
once with Emacs's own Lisp implementation of `ls', so no process, loader
or job is started.  The first listing is always asynchronous, and bigger,
remote and unreadable folders keep the asynchronous listing, as do all
folders on Windows.  Set this to nil or 0 to always list asynchronously."
  :type '(choice (const :tag "Always asynchronous" nil) natnum)
  :group 'tuned-dired)

(defcustom tuned-dired-icons 'auto
  "Whether file names have an icon before them.
`auto' draws them when the Nerd Font family `tuned-dired-icon-font' is
installed and the frame can show it; t draws them always, nil never.  A
listing longer than `tuned-dired-icons-max-entries' gets no icons."
  :type '(choice (const :tag "When the Nerd Font is installed" auto)
                 (const :tag "Always" t)
                 (const :tag "Never" nil))
  :group 'tuned-dired)

(defcustom tuned-dired-icon-font "Symbols Nerd Font Mono"
  "Font family of the file icons, a Nerd Font, as the tagbar uses."
  :type 'string
  :group 'tuned-dired)

(defcustom tuned-dired-icons-max-entries 2000
  "A listing with more entries than this gets no icons, to stay quick.
The icons cost about 6 ms per thousand entries on top of drawing the
listing (21 ms for /usr/bin's thousand), so the limit keeps them under
about 12 ms."
  :type 'integer
  :group 'tuned-dired)

(defcustom tuned-dired-preview-lines 400
  "Number of lines shown in an `tuned-dired' preview."
  :type 'natnum
  :group 'tuned-dired)

(defcustom tuned-dired-preview-bytes 262144
  "Maximum number of bytes read for one preview.
`head' stops after this many bytes, so a very long single line cannot
make Emacs wait for the whole file."
  :type 'natnum
  :group 'tuned-dired)

(defcustom tuned-dired-preview-idle 60
  "Seconds point must rest on an entry before its preview starts."
  :type 'number
  :group 'tuned-dired)

(defcustom tuned-dired-hex-bytes 512
  "Bytes shown, as a hex dump, when a preview is of a binary file.
The dump is bounded like the text preview, so a huge binary costs the same."
  :type 'natnum
  :group 'tuned-dired)

(defcustom tuned-dired-preview-timeout 5
  "Seconds a preview process may run before `tuned-async' stops it."
  :type 'number
  :group 'tuned-dired)

(defcustom tuned-dired-preview-buffer-name "*tuned-dired-preview*"
  "Name of the buffer `tuned-dired' previews files in."
  :type 'string
  :group 'tuned-dired)

(defface tuned-dired-preview-note
  '((t :inherit font-lock-comment-face))
  "Face for messages such as \"No preview available\"."
  :group 'tuned-dired)

;;; ============================================================
;;; Dired buffer: async listing, same look
;;; ============================================================

(defvar-local tuned-dired--blank nil
  "Non-nil while this Dired buffer is still waiting for its first listing.")

(defvar tuned-dired--warmed-up nil
  "Non-nil after one listing has been rendered in this Emacs session.
The first listing is always asynchronous, even for a small folder: it
warms Dired's font-lock and the display code that later in-process
listings reuse.  Once it has finished, small folders on macOS and Linux
can be listed in process.")

(defvar-local tuned-dired--center nil
  "Overlay drawing the loader in the middle of a blank Dired window.")

(defvar-local tuned-dired--hover-timer nil
  "Idle timer that starts the preview at point, or nil.")

(defvar-local tuned-dired--preview-file nil
  "Entry whose preview this Dired buffer last requested.")

(defvar-local tuned-dired--focus nil
  "File to put point on when the next new listing arrives, or nil.
It is the folder just left, after going up.")

(defvar-local tuned-dired--focus-center nil
  "Non-nil means center the line of `tuned-dired--focus' once it arrives.")

(defun tuned-dired--directory ()
  "Return this buffer's directory as a directory name."
  (file-name-as-directory (expand-file-name default-directory)))

(defun tuned-dired--draw-center (frame)
  "Draw FRAME in the middle of this Dired window while it is blank.
nil, or a buffer that already has a listing, removes it."
  (setq tuned-dired--center
        (tuned-spinner-draw-center
         tuned-dired--center
         (and frame tuned-dired--blank (concat frame "  loading directory…")))))

(defun tuned-dired--start-spinner ()
  "Show this Dired buffer's loader until its listing arrives.
A first load also draws the loader in the middle of the empty window,
like GBlame; a refresh keeps the old listing visible."
  (setq tuned-dired--blank (zerop (buffer-size)))
  (tuned-spinner-mode-line-start "dired"
                              :also (and tuned-dired--blank
                                         #'tuned-dired--draw-center)))

(defun tuned-dired--stop-spinner ()
  "Remove this Dired buffer's loaders after a render."
  (setq tuned-dired--blank nil)
  (tuned-dired--draw-center nil)
  (tuned-spinner-mode-line-stop))

(defun tuned-dired--insert-listing (output)
  "Insert `ls' OUTPUT as a Dired listing in this buffer.
Dired's own insertion code adds the header, text properties and the
directory alist; only the call to `insert-directory', which would run
`ls' synchronously, is replaced with the already collected OUTPUT."
  (let ((inhibit-read-only t)
        (buffer-undo-list t)
        (dired-use-ls-dired nil)
        (directory (tuned-dired--directory)))
    (erase-buffer)
    (cl-letf (((symbol-function 'insert-directory)
               (lambda (&rest _) (insert output))))
      (dired-insert-directory directory dired-actual-switches nil nil t))
    (setq dired-subdir-alist nil)
    (dired-build-subdir-alist)
    (set-buffer-modified-p nil)))

(defun tuned-dired--insert-listing-in-process ()
  "Insert this buffer's listing with Emacs's own Lisp implementation of `ls'.
No subprocess is started: `ls-lisp' reads the directory and formats the
same `ls -l' text Dired parses.  `tuned-dired--probe' keeps this path to
folders small enough that the work stays cheap."
  (require 'ls-lisp)
  (let ((inhibit-read-only t)
        (buffer-undo-list t)
        (dired-use-ls-dired nil)
        (ls-lisp-use-insert-directory-program nil)
        (directory (tuned-dired--directory)))
    (erase-buffer)
    (dired-insert-directory directory dired-actual-switches nil nil t)
    (setq dired-subdir-alist nil)
    (dired-build-subdir-alist)
    (set-buffer-modified-p nil)))

(defun tuned-dired--center-line ()
  "Center point's line in every window that shows this buffer."
  (dolist (window (get-buffer-window-list (current-buffer) nil t))
    (with-selected-window window
      (recenter))))

(defun tuned-dired--goto-first ()
  "Put point on the entry a new listing should start at.
That is `tuned-dired--focus' when it is listed, else the first entry that is
not \".\" or \"..\", else the first entry there is."
  (unless (and tuned-dired--focus
               (ignore-errors (dired-goto-file tuned-dired--focus)))
    (goto-char (point-min))
    (let (first found)
      (while (and (not found) (not (eobp)))
        (when-let* ((name (dired-get-filename 'no-dir t)))
          (unless first (setq first (point)))
          (unless (member name '("." ".."))
            (setq found (point))))
        (forward-line 1))
      (goto-char (or found first (point-min)))
      (dired-move-to-filename)))
  (let ((center tuned-dired--focus-center))
    (setq tuned-dired--focus nil
          tuned-dired--focus-center nil)
    (dolist (window (get-buffer-window-list (current-buffer) nil t))
      (set-window-point window (point)))
    (when center
      (tuned-dired--center-line))))

(defun tuned-dired--render-with (insert)
  "Replace this Dired buffer with a listing inserted by INSERT.
INSERT is called with this buffer current.  Marks, point, icons, the
directory's modification time and the loaders are restored afterwards,
whether the text came from a process or from Emacs itself."
  (let ((new (zerop (buffer-size)))
        (positions (ignore-errors (dired-save-positions)))
        (marks (ignore-errors (dired-remember-marks (point-min) (point-max)))))
    (funcall insert)
    (tuned-dired--draw-icons)
    (when marks (ignore-errors (dired-mark-remembered marks)))
    ;; A new folder starts on an entry, not on the header line, so RET and l
    ;; work at once; a refresh keeps point where it was.
    (if new
        (tuned-dired--goto-first)
      (when positions (ignore-errors (dired-restore-positions positions))))
    (when (fboundp 'dired--align-all-files)
      (ignore-errors (dired--align-all-files)))
    (ignore-errors
      (set-visited-file-modtime
       (file-attribute-modification-time (file-attributes (tuned-dired--directory)))))
    (run-hooks 'dired-after-readin-hook)
    (setq tuned-dired--warmed-up t)
    (tuned-dired--stop-spinner)
    (force-mode-line-update)))

(defun tuned-dired--render (output)
  "Replace this Dired buffer with the directory listing in OUTPUT."
  (tuned-dired--render-with
   (lambda () (tuned-dired--insert-listing output))))

(defun tuned-dired--render-in-process ()
  "Replace this Dired buffer with a listing made inside Emacs."
  (tuned-dired--render-with #'tuned-dired--insert-listing-in-process))

(defun tuned-dired--fail (output)
  "Report a failed `ls' in this Dired buffer, showing OUTPUT."
  (tuned-spinner-mode-line-fail "dired" output))

(defun tuned-dired--ls-command ()
  "Return the asynchronous `ls' command for this buffer."
  (append (list (or insert-directory-program "ls"))
          (split-string-and-unquote (or dired-actual-switches
                                        tuned-dired-listing-switches))
          (list "--" (tuned-dired--directory))))

(defun tuned-dired--ls-missing-p ()
  "Non-nil when there is no `ls' to list with (Windows without Git tools)."
  (not (executable-find (or insert-directory-program "ls"))))

(defun tuned-dired--probe (directory)
  "Return a bounded entry count for DIRECTORY, or nil when it is not small.
The count is what `directory-files' sees, so it includes \".\" and \"..\".
`directory-files' is given a COUNT one past the limit: even a huge folder
costs only that many names here.  A remote, missing or unreadable folder,
Windows, or a disabled fast path also returns nil, so the async listing
takes over."
  (condition-case nil
      (when (and (not (tuned-async-windows-p))
                 (natnump tuned-dired-in-process-max-entries)
                 (> tuned-dired-in-process-max-entries 0)
                 (not (file-remote-p directory))
                 (file-directory-p directory))
        (let* ((max tuned-dired-in-process-max-entries)
               (count (length (directory-files directory nil nil nil
                                               (+ 3 max)))))
          (when (<= count (+ 2 max))
            count)))
    (error nil)))

(defun tuned-dired--in-process-p ()
  "Non-nil when this buffer's directory should be listed inside Emacs.
The first listing of a session is asynchronous on every platform, to warm
Emacs.  After that, macOS and Linux list a local folder within
`tuned-dired-in-process-max-entries' in process; Windows, remote folders
and bigger folders stay asynchronous."
  (and tuned-dired--warmed-up
       (tuned-dired--probe (tuned-dired--directory))))

(defun tuned-dired--load ()
  "List this buffer's directory, in process when the policy allows it.
The first listing of a session is always an asynchronous `ls', even for a
small folder, so warming Dired's font-lock and display code happens off the
first command.  A later small folder on macOS or Linux is rendered at once,
with no process, loader or job.  A bigger, remote or unavailable one keeps
the old listing on screen and starts an asynchronous `ls'; a first load is
empty and shows the loader in both the mode line and its middle."
  (if (tuned-dired--in-process-p)
      (progn
        ;; An earlier async listing must not render stale text over this one.
        (tuned-async-cancel 'listing)
        (condition-case nil
            (tuned-dired--render-in-process)
          (error
           ;; An unusual switch Emacs cannot emulate still gets listed.
           (tuned-dired--load-async))))
    (tuned-dired--load-async)))

(defun tuned-dired--load-async ()
  "Start an asynchronous listing of this buffer's directory.
The buffer keeps its old contents, if any, until `ls' answers; a first
load is empty and shows the loader in both the mode line and its middle."
  (when (tuned-dired--ls-missing-p)
    (user-error "tuned-dired needs `ls' (on Windows, Git for Windows provides it)"))
  (tuned-dired--start-spinner)
  (let* ((buffer (current-buffer))
         (directory (tuned-dired--directory))
         (process
          (tuned-async-run
           :name "tuned-dired"
           :command (tuned-dired--ls-command)
           :directory directory
           :slot 'listing
           :on-done (lambda (output code)
                      (if (zerop code)
                          (tuned-dired--render output)
                        (tuned-dired--fail output))))))
    (tuned-jobs-register
     :kind 'view
     :resource buffer
     :label (format "List %s" (abbreviate-file-name directory))
     :process process
     :cancel (lambda () (tuned-async-cancel 'listing buffer)))
    process))

(defun tuned-dired--revert (&optional _arg _noconfirm)
  "Refresh this Dired buffer; it is `revert-buffer-function'.
A small folder is re-read at once; a big one is refreshed asynchronously."
  (tuned-dired--load))

(defun tuned-dired--teardown ()
  "Forget this Dired buffer's timers, loader and process."
  (when (timerp tuned-dired--hover-timer)
    (cancel-timer tuned-dired--hover-timer))
  (setq tuned-dired--hover-timer nil)
  (when (overlayp tuned-dired--center)
    (delete-overlay tuned-dired--center)
    (setq tuned-dired--center nil))
  (tuned-spinner-stop)
  (tuned-async-cancel 'listing))

;;; ============================================================
;;; Icons
;;; ============================================================

(defconst tuned-dired--icon-directory '("\xf07b" . font-lock-type-face)
  "Icon of a directory: a Nerd Font glyph and its face.")

(defconst tuned-dired--icon-link '("\xf0c1" . font-lock-constant-face)
  "Icon of a symbolic link.")

(defconst tuned-dired--icon-file '("\xf15b" . shadow)
  "Icon of a file with no icon of its own.")

(defconst tuned-dired--icons-by-extension
  '((("el" "elc" "eln") "\xe632" font-lock-keyword-face)          ; Emacs
    (("org") "\xe633" font-lock-string-face)
    (("md" "markdown") "\xf48a" font-lock-function-name-face)
    (("sh" "bash" "zsh" "fish") "\xf489" font-lock-string-face)
    (("py") "\xe73c" font-lock-type-face)
    (("js" "mjs" "cjs") "\xe74e" font-lock-constant-face)
    (("ts" "tsx") "\xe628" font-lock-type-face)
    (("json") "\xe60b" font-lock-constant-face)
    (("html" "htm") "\xe736" font-lock-keyword-face)
    (("css" "scss") "\xe749" font-lock-function-name-face)
    (("c" "h") "\xe61e" font-lock-type-face)
    (("cc" "cpp" "cxx" "hpp" "hh") "\xe61d" font-lock-type-face)
    (("rs") "\xe7a8" font-lock-keyword-face)
    (("go") "\xe626" font-lock-type-face)
    (("java") "\xe738" font-lock-keyword-face)
    (("lua") "\xe620" font-lock-type-face)
    (("yml" "yaml" "toml" "ini" "conf" "cfg") "\xe615" font-lock-comment-face)
    (("txt" "log") "\xf15c" shadow)
    (("pdf") "\xf1c1" font-lock-warning-face)
    (("png" "jpg" "jpeg" "gif" "svg" "webp" "ico") "\xf1c5" font-lock-constant-face)
    (("zip" "gz" "tgz" "tar" "xz" "bz2" "7z") "\xf1c6" font-lock-warning-face)
    (("lock") "\xf023" shadow))
  "Icons of files by extension, as ((EXTENSION...) GLYPH FACE).")

(defconst tuned-dired--icons-by-name
  '((("Makefile" "makefile" "justfile" "Justfile") "\xf489" font-lock-builtin-face)
    ((".gitignore" ".gitmodules" ".gitattributes") "\xe702" font-lock-warning-face))
  "Icons of files by their whole name, which come before the extension.")

(defvar-local tuned-dired--icon-overlays nil
  "The icon overlays of this listing, deleted before the next one is drawn.")

(defvar tuned-dired--icon-table nil
  "Hash table from an extension, or a whole name, to (GLYPH . FACE).")

(defun tuned-dired--icon-table ()
  "Return the icon lookup table, built once from the two lists."
  (or tuned-dired--icon-table
      (let ((table (make-hash-table :test #'equal)))
        (dolist (entry (append tuned-dired--icons-by-extension
                               tuned-dired--icons-by-name))
          (dolist (key (car entry))
            (puthash key (cons (nth 1 entry) (nth 2 entry)) table)))
        (setq tuned-dired--icon-table table))))

(defun tuned-dired--icon-for (name type)
  "Return (GLYPH . FACE) for the entry NAME of TYPE, a character of `ls -l'.
TYPE is ?d for a directory and ?l for a symbolic link."
  (cond
   ((eq type ?d) tuned-dired--icon-directory)
   ((eq type ?l) tuned-dired--icon-link)
   (t (let ((table (tuned-dired--icon-table)))
        (or (gethash name table)
            (and (file-name-extension name)
                 (gethash (downcase (file-name-extension name)) table))
            tuned-dired--icon-file)))))

(defun tuned-dired--icons-p ()
  "Non-nil when this buffer's listing should get icons."
  (pcase tuned-dired-icons
    ('nil nil)
    ('t t)
    (_ (and (display-graphic-p)
            (find-font (font-spec :family tuned-dired-icon-font))
            t))))

(defun tuned-dired--draw-icons ()
  "Put an icon before every file name of this listing, as an overlay.
The names carry the `dired-filename' property Dired inserts, so finding
them is a jump from one name to the next; the buffer text is unchanged,
so Dired's commands see the listing as it was.  The old icons go first,
deleted from the list kept of them: searching the buffer for them with
`remove-overlays' cost twice the drawing."
  (mapc #'delete-overlay tuned-dired--icon-overlays)
  (setq tuned-dired--icon-overlays nil)
  (when (tuned-dired--icons-p)
    (let ((family tuned-dired-icon-font)
          (count 0)
          (position (point-min))
          (limit tuned-dired-icons-max-entries)
          (spans nil))
      ;; Collect the names first: a listing over the limit gets none.
      (while (and (setq position (text-property-any position (point-max)
                                                    'dired-filename t))
                  (<= count limit))
        (let ((end (or (next-single-property-change position 'dired-filename)
                       (point-max))))
          (push (cons position end) spans)
          (setq count (1+ count)
                position end)))
      (when (<= count limit)
        ;; One string per kind of icon, shared by every entry of that kind.
        (let ((strings (make-hash-table :test #'eq)))
          (save-excursion
            (dolist (span spans)
              (let* ((start (car span))
                     (type (progn (goto-char start)
                                  (char-after (+ (pos-bol) 2))))
                     (icon (tuned-dired--icon-for
                            (buffer-substring-no-properties start (cdr span))
                            type))
                     (string (or (gethash icon strings)
                                 (puthash icon
                                          (concat (propertize
                                                   (car icon)
                                                   'face (list (list :family family)
                                                               (cdr icon)))
                                                  " ")
                                          strings)))
                     (overlay (make-overlay start start nil t nil)))
                (overlay-put overlay 'tuned-dired-icon t)
                (overlay-put overlay 'before-string string)
                (push overlay tuned-dired--icon-overlays)))))))))

;;; ============================================================
;;; Navigation: cd here, open and preview over there
;;; ============================================================

(defun tuned-dired--entry-at-point ()
  "Return the file or directory on the current line, or nil."
  (when (derived-mode-p 'tuned-dired-mode)
    (when-let* ((file (ignore-errors (dired-get-filename nil t))))
      (expand-file-name file))))

(defun tuned-dired--buffer-name (directory)
  "Return a buffer name for DIRECTORY."
  (format "*tuned-dired: %s*" (abbreviate-file-name directory)))

;;;###autoload
(defun tuned-dired-noselect (directory)
  "Return an `tuned-dired-mode' buffer for DIRECTORY without selecting it.
A small folder is listed before this returns; a big one starts an
asynchronous listing.  An existing `tuned-dired' buffer for the same
directory is reused."
  (let* ((directory (file-name-as-directory (expand-file-name directory)))
         (buffer (or (seq-find
                      (lambda (candidate)
                        (with-current-buffer candidate
                          (and (derived-mode-p 'tuned-dired-mode)
                               (equal (tuned-dired--directory) directory))))
                      (buffer-list))
                     (generate-new-buffer (tuned-dired--buffer-name directory)))))
    (with-current-buffer buffer
      (unless (derived-mode-p 'tuned-dired-mode)
        (setq default-directory directory)
        (tuned-dired-mode))
      (setq default-directory directory
            dired-directory directory
            dired-actual-switches tuned-dired-listing-switches
            list-buffers-directory directory)
      (dired-sort-set-mode-line)
      (tuned-dired--load))
    buffer))

(defun tuned-dired--cd (directory)
  "Show DIRECTORY in the selected window, reusing this Dired buffer.
This is the `cd' of `tuned-dired': moving between directories never adds a
window and does not leave a trail of buffers behind."
  (let ((directory (file-name-as-directory (expand-file-name directory))))
    (if (not (derived-mode-p 'tuned-dired-mode))
        ;; `tuned-dired' is documented as visiting the directory in this
        ;; window.  Keep that even though the global window policy would
        ;; otherwise place Dired in a reusable window.  A dedicated or
        ;; side window (the tagbar) must not be replaced at all.  With the
        ;; panel on (`tuned-panel-mode'), Dired belongs in the panel.
        (let ((buffer (tuned-dired-noselect directory)))
          (if (or (window-dedicated-p)
                  (window-parameter nil 'window-side)
                  (tuned-windows-panel-window buffer))
              (tuned-windows-display-buffer buffer t '(dired))
            (let ((switch-to-buffer-obey-display-actions nil))
              (switch-to-buffer buffer))))
      (let ((old (tuned-dired--directory)))
        (unless (equal old directory)
          (dired-unadvertise old)
          (let ((inhibit-read-only t))
            (erase-buffer))
          (setq dired-subdir-alist nil
                tuned-dired--preview-file nil
                default-directory directory
                dired-directory directory
                dired-actual-switches tuned-dired-listing-switches
                list-buffers-directory directory
                tuned-dired--focus (and (equal (file-name-directory
                                                (directory-file-name old))
                                               directory)
                                        (directory-file-name old)))
          (dired-advertise)
          (rename-buffer (tuned-dired--buffer-name directory) t))
        (dired-sort-set-mode-line)
        (tuned-dired--load)))))

;;;###autoload
(defun tuned-dired (directory)
  "Visit DIRECTORY in this window with a fast Dired listing."
  (interactive (list (read-directory-name "XL Dired: " nil nil t)))
  (tuned-dired--cd (or directory default-directory)))

;;;###autoload
(defun tuned-dired-jump ()
  "Open the current file's directory, or this Dired buffer's directory."
  (interactive)
  (tuned-dired (or (and buffer-file-name (file-name-directory buffer-file-name))
                default-directory)))

(defun tuned-dired--reveal-plan (listed found center)
  "Return how `tuned-dired-reveal' places point.
LISTED: the listing is ready.  FOUND: the file is in the listing.  CENTER:
scroll the line to the middle.  The result is `focus' or `focus-center'
when the next render places point, `goto' or `goto-center' when the
listing is ready and has the file, and nil otherwise."
  (declare (ftype (function (boolean boolean boolean) (or null (member focus focus-center goto goto-center)))))
  (cond
   ((not listed) (if center 'focus-center 'focus))
   (found (if center 'goto-center 'goto))
   (t nil)))

(tel-type reveal-plan (member focus focus-center goto goto-center))

(tel-declare tuned-dired--reveal-plan
  ((listed bool) (found bool) (center bool)) (or null reveal-plan))

(tel-theorem reveal-unlisted-focuses ((found bool) (center bool))
  :prop (equal (tuned-dired--reveal-plan nil found center)
               (if center 'focus-center 'focus))
  :by ((unfold tuned-dired--reveal-plan) (simp)))

(tel-theorem reveal-listed-found-gotos ((center bool))
  :prop (equal (tuned-dired--reveal-plan t t center)
               (if center 'goto-center 'goto))
  :by ((unfold tuned-dired--reveal-plan) (simp)))

(tel-theorem reveal-listed-missing-leaves-point ((center bool))
  :prop (equal (tuned-dired--reveal-plan t nil center) nil)
  :by ((unfold tuned-dired--reveal-plan) (simp)))

(tel-theorem reveal-plan-sound ((listed bool) (found bool) (center bool)
                               (p reveal-plan))
  :prop (implies (equal (tuned-dired--reveal-plan listed found center) p)
                 :then (or (and (equal listed nil)
                                (or (equal p 'focus) (equal p 'focus-center))
                                (iff (equal p 'focus-center) (equal center t)))
                           (and (equal listed t)
                                (equal found t)
                                (or (equal p 'goto) (equal p 'goto-center))
                                (iff (equal p 'goto-center) (equal center t)))))
  :by ((intro h)
       (unfold tuned-dired--reveal-plan :at h)
       (cases listed
         (t (cases found
              (t (cases center
                   (t (cases p
                        (focus (grind)) (focus-center (grind))
                        (goto (grind)) (goto-center (grind))))
                   (nil (cases p
                          (focus (grind)) (focus-center (grind))
                          (goto (grind)) (goto-center (grind))))))
              (nil (cases center
                     (t (cases p
                          (focus (grind)) (focus-center (grind))
                          (goto (grind)) (goto-center (grind))))
                     (nil (cases p
                            (focus (grind)) (focus-center (grind))
                            (goto (grind)) (goto-center (grind))))))))
         (nil (cases center
                (t (cases p
                     (focus (grind)) (focus-center (grind))
                     (goto (grind)) (goto-center (grind))))
                (nil (cases p
                       (focus (grind)) (focus-center (grind))
                       (goto (grind)) (goto-center (grind)))))))))

(tel-theorem reveal-missing-never-acts ((center bool) (p reveal-plan))
  :prop (not (equal (tuned-dired--reveal-plan t nil center) p))
  :by ((unfold tuned-dired--reveal-plan) (simp)))

(tel-theorem reveal-center-only-with-an-action ((listed bool) (found bool))
  :prop (iff (equal (tuned-dired--reveal-plan listed found t) nil)
             (equal (tuned-dired--reveal-plan listed found nil) nil))
  :by ((cases listed
         (t (cases found (t (simp tuned-dired--reveal-plan))
                     (nil (simp tuned-dired--reveal-plan))))
         (nil (simp tuned-dired--reveal-plan)))))

(defun tuned-dired-reveal (file &optional center)
  "Put point on FILE's line in this Dired buffer, and return non-nil.
When the listing is not ready yet, its first render starts on FILE.  With
CENTER, that line is scrolled to the middle of the window, as
`evil-scroll-line-to-center' does."
  (when file
    (let* ((file (expand-file-name file))
           (listed (> (buffer-size) 0))
           (found (and listed (ignore-errors (dired-goto-file file))))
           (plan (tuned-dired--reveal-plan listed found center)))
      (pcase plan
        ('focus
         (setq tuned-dired--focus file
               tuned-dired--focus-center nil)
         t)
        ('focus-center
         (setq tuned-dired--focus file
               tuned-dired--focus-center t)
         t)
        ((or 'goto 'goto-center)
         (dolist (window (get-buffer-window-list (current-buffer) nil t))
           (set-window-point window (point)))
         (when (eq plan 'goto-center)
           (tuned-dired--center-line))
         t)
        (_ nil)))))

;;;###autoload
(defun tuned-dired-up-directory ()
  "Move to the parent directory in this window."
  (interactive)
  (tuned-dired--cd (file-name-directory
                 (directory-file-name (tuned-dired--directory)))))

(defun tuned-dired--new-window ()
  "Create a window beside the source area, without closing anything.
The split comes from `tuned-windows-new-window', so a Dired sidebar or
another special window is never squeezed; the window is marked as one
Dired opened for its own use."
  (let ((window (tuned-windows-new-window 'right)))
    (set-window-parameter window 'tuned-dired--created t)
    window))

(defun tuned-dired--target-window (buffer &optional allow-preview)
  "Return the window to show BUFFER in, creating one when none qualifies.
A window already showing BUFFER wins; else the most recently used
source window, or a preview window when ALLOW-PREVIEW is non-nil; else a
new window.  The selected window, side windows, dedicated windows and
respected windows are never used."
  (or (tuned-windows-reusable-window
       buffer (if allow-preview '(source preview) '(source)))
      (tuned-dired--new-window)))

(defun tuned-dired--open-other-window (file)
  "Visit FILE in a source window, select it and return the window."
  (let* ((buffer (find-file-noselect file))
         (window (tuned-windows-show
                  (tuned-dired--target-window buffer t) buffer
                  'tuned-dired--created)))
    (select-window window)
    window))

;;;###autoload
(defun tuned-dired-find-file-other-window ()
  "Open the entry at point in a source window and select it.
Works in Dired and `tuned-dired' buffers.  The window is the one already
showing the file, else an editing window, else a new one.  Git status,
eshell, the tagbar and other special windows keep their buffers."
  (interactive)
  (let ((entry (dired-get-filename nil t)))
    (unless entry (user-error "No file or directory on this line"))
    (tuned-dired--open-other-window (expand-file-name entry))))

;;;###autoload
(defun tuned-dired-open ()
  "Open the entry at point.
A file goes to a source window.  A directory is `cd' in this window."
  (interactive)
  (let ((entry (tuned-dired--entry-at-point)))
    (unless entry (user-error "No file or directory on this line"))
    (if (file-directory-p entry)
        (tuned-dired--cd entry)
      (tuned-dired--open-other-window entry))))

;;; ============================================================
;;; Preview buffer: bounded async head, GBlame loader
;;; ============================================================

(defvar-local tuned-dired-preview--file nil
  "Entry this preview buffer shows, or is loading.")

(defvar-local tuned-dired-preview--blank nil
  "Non-nil while this preview buffer has no text yet.")

(defvar-local tuned-dired-preview--center nil
  "Overlay drawing the loader in the middle of a blank preview window.")

(defun tuned-dired-preview--buffer ()
  "Return the preview buffer, creating it if needed."
  (let ((buffer (get-buffer-create tuned-dired-preview-buffer-name)))
    (with-current-buffer buffer
      (unless (derived-mode-p 'tuned-dired-preview-mode)
        (tuned-dired-preview-mode)))
    buffer))

(defun tuned-dired-preview--draw-center (frame)
  "Draw FRAME in the middle of this blank preview window; nil clears it."
  (setq tuned-dired-preview--center
        (tuned-spinner-draw-center
         tuned-dired-preview--center
         (and frame tuned-dired-preview--blank (concat frame "  loading preview…")))))

(defun tuned-dired-preview--start-spinner (entry)
  "Show this preview buffer's loader, labelled with ENTRY."
  (setq tuned-dired-preview--blank (zerop (buffer-size)))
  (tuned-spinner-mode-line-start
   (format "preview %s" (file-name-nondirectory (directory-file-name entry)))
   :also (and tuned-dired-preview--blank #'tuned-dired-preview--draw-center)))

(defun tuned-dired-preview--stop-spinner ()
  "Remove this preview buffer's loaders."
  (setq tuned-dired-preview--blank nil)
  (tuned-dired-preview--draw-center nil)
  (tuned-spinner-mode-line-stop))

(defun tuned-dired-preview--empty ()
  "Leave this preview buffer blank.
A preview with no entry must not keep showing text that could be taken
for the file the user thinks they are editing.  Any load still running
is cancelled, so it cannot fill the buffer again after this."
  (tuned-async-cancel 'preview)
  (let ((inhibit-read-only t)
        (buffer-undo-list t))
    (erase-buffer)
    (set-buffer-modified-p nil))
  (goto-char (point-min))
  (tuned-dired-preview--stop-spinner))

(defun tuned-dired-preview--entry-buffer (entry)
  "Return the buffer visiting the file ENTRY.  Folders are never previewed."
  (find-file-noselect entry))

(defun tuned-dired-preview--enter (&optional window)
  "Show this preview's entry in WINDOW once WINDOW is selected.
WINDOW defaults to the selected window.  The preview buffer is only a
view, so selecting its window opens the entry's own buffer instead and
puts point there.  If the entry cannot be found, or cannot be opened,
the preview is emptied rather than left showing stale text."
  (let ((window (or window (selected-window))))
    (when (and (window-live-p window)
               (eq window (selected-window))
               (eq (window-buffer window) (current-buffer))
               (derived-mode-p 'tuned-dired-preview-mode))
      (let ((target (and tuned-dired-preview--file
                         (file-exists-p tuned-dired-preview--file)
                         (file-regular-p tuned-dired-preview--file)
                         (condition-case nil
                             (tuned-dired-preview--entry-buffer
                              tuned-dired-preview--file)
                           (error nil)))))
        (if (buffer-live-p target)
            (let ((preview (current-buffer)))
              (switch-to-buffer target t)
              ;; The preview is no longer the window's view; drop its text so
              ;; a later preview cannot start by showing this entry again.
              (when (buffer-live-p preview)
                (with-current-buffer preview
                  (tuned-dired-preview--empty))))
          (tuned-dired-preview--empty))))))

(defun tuned-dired-preview--show (text &optional note)
  "Replace the preview buffer's text with TEXT; NOTE marks it as a message.
Works on the preview buffer whatever buffer is current."
  (with-current-buffer (tuned-dired-preview--buffer)
    (let ((inhibit-read-only t))
      (erase-buffer)
      (insert (if note (propertize text 'face 'tuned-dired-preview-note) text))
      (unless (or (bolp) (string-empty-p text))
        (insert "\n"))
      (goto-char (point-min))
      (set-buffer-modified-p nil))
    (tuned-dired-preview--stop-spinner)))

(defun tuned-dired-preview--no-preview (reason)
  "Say that no preview is available, because of REASON."
  (tuned-dired-preview--show
   (format "No preview available (%s)" reason)
   t))

(defun tuned-dired-preview--text-mime-p (mime)
  "Return non-nil when MIME names a text-like file.
`file' reports Lisp, shell and JSON under `application/...' on some
systems, so those types are listed explicitly."
  (or (string-prefix-p "text/" mime)
      (member mime '("application/json"
                     "application/xml"
                     "application/javascript"
                     "application/x-javascript"
                     "application/ecmascript"
                     "application/x-shellscript"
                     "application/x-sh"
                     "application/x-empty"
                     "inode/x-empty"
                     "application/x-subrip"
                     "application/x-yaml"
                     "application/yaml"
                     "application/toml"))))

(defun tuned-dired-preview--binary-text-p (text)
  "Return non-nil when TEXT looks binary despite what `file' said.
A NUL byte is binary.  So is a text in which more than one control
character in twenty is not a tab, newline, return, form feed or
backspace.  The count stops as soon as it passes the limit, and the
scan is a regexp search, so a 256 KB preview costs milliseconds."
  (or (and (string-search "\0" text) t)
      (let* ((total (length text))
             (limit (/ total 20))
             (controls 0)
             (pos 0))
        (and (> total 0)
             (progn
               (while (and (<= controls limit)
                           (string-match "[\x01-\x07\x0b\x0e-\x1f]" text pos))
                 (setq controls (1+ controls)
                       pos (match-end 0)))
               (> controls limit))))))

(defun tuned-dired-preview--byte-code-file-p (file)
  "Return non-nil when FILE is Emacs Lisp byte code.
A `.elc' file is written to be read: its comments and docstrings stay
text even though the byte code part contains control bytes.  So it gets
a text preview instead of a hex dump."
  (string-suffix-p ".elc" file t))

(defun tuned-dired-preview--clip-lines (lines limit)
  "Return at most LIMIT lines of LINES, marking a cut line with an ellipsis."
  (declare (ftype (function (list natnum) list)))
  (if (zerop limit)
      nil
    (let ((kept (seq-take lines limit)))
      (if (> (length lines) limit)
          (append (butlast kept)
                  (list (concat (nth (1- limit) lines) "…")))
        kept))))

(defun tuned-dired-preview--clip (text)
  "Return the first `tuned-dired-preview-lines' lines of TEXT, bounded.
A line cut short gets an ellipsis.  A limit of 0 or less keeps nothing."
  (mapconcat #'identity
             (tuned-dired-preview--clip-lines
              (split-string text "\n")
              (max 0 tuned-dired-preview-lines))
             "\n"))

(tel-declare tuned-dired-preview--clip-lines
  ((lines (list string)) (limit nat)) (list string))

(tel-theorem clip-lines-zero ((lines (list string)))
  :prop (equal (tuned-dired-preview--clip-lines lines 0) nil)
  :by ((unfold tuned-dired-preview--clip-lines) (simp)))

(tel-theorem clip-lines-short ((lines (list string)) (limit nat))
  :prop (implies (<= (length lines) limit)
                 :then (equal (tuned-dired-preview--clip-lines lines limit) lines))
  :by ((intro h)
       (unfold tuned-dired-preview--clip-lines)
       (by-cases h0 (equal limit 0)
         (t (subst h0)
            (cases lines
              (nil (simp))
              ((cons x xs) (simp :at h))))
         (nil (by-cases hgt (> (length lines) limit)
                (t (omega))
                (nil (simp h0 hgt)
                     (apply (lean "List.take_of_length_le"))
                     (exact h)))))))

(tel-theorem clip-lines-length ((lines (list string)) (limit nat))
  :prop (<= (length (tuned-dired-preview--clip-lines lines limit)) limit)
  :by ((unfold tuned-dired-preview--clip-lines)
       (by-cases h0 (equal limit 0)
         (t (subst h0) (simp))
         (nil (by-cases hgt (> (length lines) limit)
                (t (simp h0 hgt)
                   (omega))
                (nil (simp h0 hgt)
                     (omega)))))))

(tel-theorem clip-lines-examples ()
  :prop (and (equal (tuned-dired-preview--clip-lines (list "a" "b" "c") 2)
                    (list "a" "b…"))
             (equal (tuned-dired-preview--clip-lines (list "a" "b") 5)
                    (list "a" "b"))
             (equal (tuned-dired-preview--clip-lines (list "a" "b") 0)
                    nil))
  :by (decide))

(tel-theorem clip-lines-keeps-prefix ((lines (list string)) (limit nat))
  :prop (implies (< 0 limit)
                 :then (equal (seq-take (tuned-dired-preview--clip-lines lines limit)
                                        (1- limit))
                              (seq-take lines (1- limit))))
  :by ((intro hpos)
       (unfold tuned-dired-preview--clip-lines)
       (have h0 (not (equal limit 0)) :by (omega))
       (by-cases hgt (> (length lines) limit)
         (t (simp h0 hgt)
            (have hlen (equal (length (seq-take lines limit)) limit)
              :by ((rw (lean "List.length_take")) (omega)))
            (have hdrop (equal (butlast (seq-take lines limit))
                               (seq-take (seq-take lines limit) (1- limit)))
              :by ((rw (lean "List.dropLast_eq_take") hlen)))
            (rw (lean "List.take_append") hdrop)
            (have hinner
                (equal (seq-take (seq-take (seq-take lines limit) (1- limit))
                                 (1- limit))
                       (seq-take lines (1- limit)))
              :by ((rw (lean "List.take_take") (lean "List.take_take"))
                   (have hmin (equal (min (min (1- limit) (1- limit)) limit)
                                     (1- limit))
                     :by (omega))
                   (rw hmin)))
            (rw hinner)
            (have hlen1
                (equal (length (seq-take (seq-take lines limit) (1- limit)))
                       (1- limit))
              :by ((rw (lean "List.length_take") (lean "List.length_take"))
                   (omega)))
            (rw hlen1)
            (simp))
         (nil (simp h0 hgt)
              (rw (lean "List.take_take"))
              (congr)
              (omega)))))

(defun tuned-dired-preview--read-bytes (file count)
  "The first COUNT bytes of FILE, unibyte, read inside Emacs.
Bounded by COUNT, so it is cheap; used where no external program exists."
  (with-temp-buffer
    (set-buffer-multibyte nil)
    (let ((coding-system-for-read 'no-conversion))
      (insert-file-contents-literally file nil 0 count))
    (buffer-string)))

(defun tuned-dired-preview--text-result (file output code)
  "Show the text preview of FILE from OUTPUT, read with exit CODE."
  (cond
   ((not (zerop code))
    (tuned-dired-preview--no-preview "could not read the file"))
   ((string-empty-p output)
    (tuned-dired-preview--show "(empty file)" t))
   ((and (not (tuned-dired-preview--byte-code-file-p file))
         (tuned-dired-preview--binary-text-p output))
    (tuned-dired-preview--load-hex file))
   (t
    (tuned-dired-preview--show (tuned-dired-preview--clip output)))))

(defun tuned-dired-preview--load-text (file)
  "Preview FILE's first bytes as text.
`head' runs asynchronously when it exists (Unix, macOS).  Without it, as
on Windows, Emacs reads the same bounded number of bytes itself."
  (if-let* ((head (executable-find "head")))
      (tuned-async-run
       :name "tuned-dired-preview"
       :command (list head "-c" (number-to-string tuned-dired-preview-bytes) "--" file)
       :slot 'preview
       :timeout tuned-dired-preview-timeout
       :on-done (lambda (output code)
                  (tuned-dired-preview--text-result file output code)))
    (let ((bytes (condition-case nil
                     (tuned-dired-preview--read-bytes file tuned-dired-preview-bytes)
                   (error nil))))
      (if bytes
          (tuned-dired-preview--text-result file bytes 0)
        (tuned-dired-preview--no-preview "could not read the file")))))

(defun tuned-dired-preview--display (buffer)
  "Show BUFFER in a source window, creating one when none qualifies.
Return the window used.  Focus stays where it is, no window is deleted,
and a preview already on screen stays in its window.  The buffer a
borrowed window showed before is remembered, so
`tuned-dired-preview-quit' puts it back."
  (tuned-windows-show (tuned-dired--target-window buffer) buffer
                      'tuned-dired--created))

(defun tuned-dired-preview--prepare (entry)
  "Show the preview buffer for ENTRY and start its loader.
Return the preview buffer, shown in a source window without moving focus."
  (let ((buffer (tuned-dired-preview--buffer)))
    (with-current-buffer buffer
      (setq tuned-dired-preview--file entry)
      (tuned-dired-preview--start-spinner entry))
    (tuned-dired-preview--display buffer)
    buffer))

(defun tuned-dired-preview--hex-command (file)
  "The command for a hex dump of the first bytes of FILE, or nil.
`hexdump -C' gives an ASCII column too; `od' is the fallback, hex only.
Without either (Windows), `tuned-dired-preview--hex-lines' makes the dump."
  (let ((count (number-to-string tuned-dired-hex-bytes)))
    (cond
     ((executable-find "hexdump")
      (list (executable-find "hexdump") "-C" "-n" count "--" file))
     ((executable-find "od")
      (list (executable-find "od") "-A" "x" "-t" "x1" "-v" "-N" count "--" file)))))

(defun tuned-dired-preview--hex-lines (bytes)
  "A hex dump of unibyte BYTES, 16 per line, with an ASCII column.
Made in Emacs, so it needs no external program."
  (let ((offset 0) (lines nil))
    (while (< offset (length bytes))
      (let* ((end (min (length bytes) (+ offset 16)))
             (chunk (substring bytes offset end))
             (hex (mapconcat (lambda (c) (format "%02x" c)) chunk " "))
             (ascii (apply #'string
                           (mapcar (lambda (c) (if (<= 32 c 126) c ?.)) chunk))))
        (push (format "%08x  %-47s  |%s|" offset hex ascii) lines)
        (setq offset end)))
    (mapconcat #'identity (nreverse lines) "\n")))

(defun tuned-dired-preview--show-hex (bytes)
  "Show BYTES as a hex dump, with the note that says what it is."
  (tuned-dired-preview--show
   (format "Binary file: first %d bytes in hex\n%s"
           tuned-dired-hex-bytes (tuned-dired-preview--hex-lines bytes))
   t))

(defun tuned-dired-preview--load-hex (file)
  "Show FILE as a bounded hex dump, with a note saying so.
A dump program (`hexdump' or `od') runs asynchronously when present;
otherwise Emacs reads the bytes and makes the dump itself.  A file that
cannot be read says so instead."
  (if-let* ((command (tuned-dired-preview--hex-command file)))
      (tuned-async-run
       :name "tuned-dired-hex"
       :command command
       :slot 'preview
       :timeout tuned-dired-preview-timeout
       :on-done (lambda (output code)
                  (if (or (not (zerop code)) (string-empty-p output))
                      (tuned-dired-preview--no-preview "could not read the file")
                    (tuned-dired-preview--show
                     (format "Binary file: first %d bytes in hex\n%s"
                             tuned-dired-hex-bytes output)
                     t))))
    (let ((bytes (condition-case nil
                     (tuned-dired-preview--read-bytes file tuned-dired-hex-bytes)
                   (error nil))))
      (if bytes
          (tuned-dired-preview--show-hex bytes)
        (tuned-dired-preview--no-preview "could not read the file")))))

(defun tuned-dired-preview--load-file (file)
  "Preview FILE asynchronously, naming its MIME type first.
A byte-compiled `.elc' file skips the MIME test: its comments and
docstrings are readable, so it is shown as text rather than as data.
Text-like files then run `head' for a bounded number of bytes.  Both
processes are in the same `tuned-async' slot, so a newer preview cancels
the older one."
  (tuned-dired-preview--prepare file)
  (with-current-buffer (tuned-dired-preview--buffer)
    (let ((program (executable-find "file")))
      (cond
       ((tuned-dired-preview--byte-code-file-p file)
        (tuned-dired-preview--load-text file))
       (program
        (tuned-async-run
         :name "tuned-dired-mime"
         :command (list program "--mime-type" "-b" "--" file)
         :slot 'preview
         :timeout tuned-dired-preview-timeout
         :on-done (lambda (output code)
                    (if (and (zerop code)
                             (not (tuned-dired-preview--text-mime-p
                                   (string-trim output))))
                        (tuned-dired-preview--load-hex file)
                      (tuned-dired-preview--load-text file)))))
       (t
        (tuned-dired-preview--load-text file))))))

(defun tuned-dired-preview--load (entry)
  "Start loading a preview of the file ENTRY in the preview buffer.
A file first has its MIME type named, then a bounded `head'.  A
byte-compiled `.elc' file skips the MIME test and is read as text.  All
of it is asynchronous.  A folder has no preview, so nothing is loaded."
  (unless (file-directory-p entry)
    (tuned-dired-preview--load-file entry)))

(defun tuned-dired-preview--revert (&optional _arg _noconfirm)
  "Reload this preview buffer's entry asynchronously."
  (when tuned-dired-preview--file
    (tuned-dired-preview--load tuned-dired-preview--file)))

(defun tuned-dired-preview--teardown ()
  "Stop this preview buffer's process and loader."
  (when (overlayp tuned-dired-preview--center)
    (delete-overlay tuned-dired-preview--center)
    (setq tuned-dired-preview--center nil))
  (tuned-spinner-stop)
  (tuned-async-cancel 'preview))

;;;###autoload
(defun tuned-dired-preview-quit ()
  "Close the preview window.
A window opened for the preview is deleted.  A source window the preview
borrowed goes back to the buffer it showed before."
  (interactive)
  (let ((window (get-buffer-window (current-buffer) t)))
    (cond
     ((not (window-live-p window))
      (kill-buffer (current-buffer)))
     ((and (window-parameter window 'tuned-dired--created)
           (eq (window-deletable-p window) t))
      (delete-window window))
     (t (quit-window nil window)))))

(defun tuned-dired-preview--maybe-load (entry &optional force)
  "Preview the file ENTRY, unless this Dired buffer already previewed it.
A folder is never previewed.  With FORCE, start a fresh preview even for
the same ENTRY.  After the preview window has been turned into the
entry's own window, the idle timer must not replace that file with
another preview, so this check does not depend on the preview window
still being visible."
  (unless (or (file-directory-p entry)
              (and (not force) (equal entry tuned-dired--preview-file)))
    (setq tuned-dired--preview-file entry)
    (tuned-dired-preview--load entry)))

;;;###autoload
(defun tuned-dired-preview ()
  "Preview the file at point in a source window, asynchronously.
This is the TAB command.  A file shows its first lines in the preview
buffer, with the GBlame loader while it loads.  A folder, `.' and `..'
have no preview; TAB says so and leaves the windows alone."
  (interactive)
  (let ((entry (tuned-dired--entry-at-point)))
    (cond
     ((null entry) (user-error "No file or directory on this line"))
     ((file-directory-p entry)
      (message "No preview for a folder (RET opens it)"))
     (t (tuned-dired-preview--maybe-load entry t)))))

(defun tuned-dired--idle-preview (buffer)
  "Preview the entry at point in BUFFER after the idle delay."
  (when (buffer-live-p buffer)
    (with-current-buffer buffer
      (setq tuned-dired--hover-timer nil)
      (when (and (derived-mode-p 'tuned-dired-mode)
                 (eq (window-buffer (selected-window)) buffer))
        (when-let* ((entry (tuned-dired--entry-at-point)))
          (tuned-dired-preview--maybe-load entry))))))

(defun tuned-dired--schedule-preview ()
  "Start the idle timer that previews what point rests on.
Every command restarts it, so only a still cursor triggers the load."
  (when (timerp tuned-dired--hover-timer)
    (cancel-timer tuned-dired--hover-timer))
  (setq tuned-dired--hover-timer
        (run-with-idle-timer tuned-dired-preview-idle nil
                             #'tuned-dired--idle-preview (current-buffer))))

(defun tuned-dired--post-command ()
  "Schedule the idle preview after a command in this Dired buffer."
  (when (derived-mode-p 'tuned-dired-mode)
    (tuned-dired--schedule-preview)))

;;; ============================================================
;;; Modes and keys
;;; ============================================================

(defvar-keymap tuned-dired-mode-map
  :doc "Keymap for `tuned-dired-mode'."
  :parent dired-mode-map
  "TAB"      #'tuned-dired-preview
  "<tab>"    #'tuned-dired-preview
  "h"        #'tuned-dired-up-directory
  "l"        #'tuned-dired-open
  "RET"      #'tuned-dired-open
  "<return>" #'tuned-dired-open
  "q"        #'quit-window
  "g"        #'revert-buffer)

;;;###autoload
(define-derived-mode tuned-dired-mode dired-mode "Tuned-Dired"
  "Dired with fast in-process listings and asynchronous previews.
The buffer uses Dired's own insertion, faces and file operations.  The
first listing of a session is asynchronous; afterwards a small local
folder on macOS or Linux is listed inside Emacs, and a big one in a
subprocess."
  (setq-local revert-buffer-function #'tuned-dired--revert)
  (setq-local dired-actual-switches tuned-dired-listing-switches)
  (setq-local tuned-dired--preview-file nil)
  (hl-line-mode 1)
  (add-hook 'post-command-hook #'tuned-dired--post-command nil t)
  (add-hook 'kill-buffer-hook #'tuned-dired--teardown nil t))
(tuned-help-bind tuned-dired-mode-map)

(tuned-help-define-menu tuned-dired-mode
  ("Move"
   ("n" "Next line" dired-next-line)
   ("p" "Previous line" dired-previous-line)
   ("j" "Next line (Vim)" dired-next-line)
   ("k" "Previous line (Vim)" dired-previous-line)
   ("<" "Previous directory line" dired-prev-dirline)
   (">" "Next directory line" dired-next-dirline)
   ("^" "Up to the parent folder" dired-up-directory)
   ("h" "Up to the parent folder" tuned-dired-up-directory)
   ("J" "Jump to a file by name" dired-goto-file))
  ("Open"
   ("l" "Open the file, or enter the folder" tuned-dired-open)
   ("a" "Open in place of this folder" dired-find-alternate-file)
   ("v" "View the file read-only" dired-view-file)
   ("F" "Open all marked files" dired-do-find-marked-files)
   ("E" "Open with the system program" dired-do-open)
   ("W" "Open in a browser" browse-url-of-dired-file))
  ("Mark"
   ("m" "Mark" dired-mark)
   ("u" "Unmark" dired-unmark)
   ("U" "Unmark all" dired-unmark-all-marks)
   ("t" "Toggle marks" dired-toggle-marks)
   ("d" "Flag for deletion" dired-flag-file-deletion)
   ("x" "Delete the flagged files" dired-do-flagged-delete)
   ("#" "Flag auto-save files" dired-flag-auto-save-files))
  ("On marked files"
   ("C" "Copy" dired-do-copy)
   ("R" "Rename or move" dired-do-rename)
   ("D" "Delete" dired-do-delete)
   ("S" "Make symbolic links" dired-do-symlink)
   ("H" "Make hard links" dired-do-hardlink)
   ("T" "Touch (set time)" dired-do-touch)
   ("M" "Change mode" dired-do-chmod)
   ("G" "Change group" dired-do-chgrp)
   ("O" "Change owner" dired-do-chown)
   ("Z" "Compress or uncompress" dired-do-compress)
   ("c" "Compress to an archive" dired-do-compress-to)
   ("B" "Byte-compile" dired-do-byte-compile)
   ("L" "Load as Emacs Lisp" dired-do-load)
   ("P" "Print" dired-do-print)
   ("!" "Run a shell command" dired-do-shell-command)
   ("&" "Run a command asynchronously" dired-do-async-shell-command)
   ("@" "Open with sudo" tramp-dired-find-file-with-sudo))
  ("View"
   ("g" "Refresh" revert-buffer)
   ("r" "Redisplay" dired-do-redisplay)
   ("o" "Toggle sort order" dired-sort-toggle-or-edit)
   ("(" "Show or hide details" dired-hide-details-mode)
   ("$" "Show or hide the subfolder" dired-hide-subdir)
   ("I" "Insert the subfolder" dired-maybe-insert-subdir)
   ("i" "Toggle read-only" dired-toggle-read-only)
   ("=" "Diff with the file" dired-diff)
   ("y" "Show the file type" dired-show-file-type)
   ("w" "Copy the file name" dired-copy-filename-as-kill)
   ("+" "Create a folder" dired-create-directory)
   ("." "Clean up backup files" dired-clean-directory)
   ("Q" "Find and replace in marked files" dired-do-find-regexp-and-replace)
   ("A" "Find a regexp in marked files" dired-do-find-regexp)
   ("V" "Run a mail command" dired-do-run-mail)
   ("N" "Show the man page" dired-do-man)
   ("X" "Run a shell command" dired-do-shell-command)
   ("Y" "Copy the file name" dired-copy-filename-as-kill)))

(define-derived-mode tuned-dired-preview-mode special-mode "Tuned-Preview"
  "Mode for the asynchronous preview shown by `tuned-dired'.
Selecting the preview window opens the entry itself in that window;
if the entry is gone, the preview is left blank.  `q' closes the
preview window and `g' loads the file again."
  (setq-local revert-buffer-function #'tuned-dired-preview--revert)
  ;; Selecting the preview window must land in the real entry.  The window
  ;; hooks catch selection and `switch-to-buffer'; the command hook also
  ;; covers a redisplay that pending input interrupted.
  (add-hook 'post-command-hook #'tuned-dired-preview--enter nil t)
  (add-hook 'window-selection-change-functions #'tuned-dired-preview--enter nil t)
  (add-hook 'window-buffer-change-functions #'tuned-dired-preview--enter nil t)
  (add-hook 'kill-buffer-hook #'tuned-dired-preview--teardown nil t))
(tuned-help-bind tuned-dired-preview-mode-map)

(tuned-help-define-menu tuned-dired-preview-mode
  ("Move"
   ("<" "Go to the beginning" beginning-of-buffer)
   (">" "Go to the end" end-of-buffer))
  ("View"
   ("g" "Refresh the preview" revert-buffer)))

(defvar-keymap tuned-dired-preview-mode-map
  :doc "Keymap for `tuned-dired-preview-mode'."
  :parent special-mode-map
  "q" #'tuned-dired-preview-quit
  "g" #'revert-buffer)

(with-eval-after-load 'evil
  (evil-set-initial-state 'tuned-dired-mode 'normal)
  (evil-set-initial-state 'tuned-dired-preview-mode 'normal)
  (evil-define-key* 'normal tuned-dired-mode-map
    "h"             #'tuned-dired-up-directory
    "-"             #'tuned-dired-up-directory
    "l"             #'tuned-dired-open
    (kbd "RET")     #'tuned-dired-open
    (kbd "<return>") #'tuned-dired-open
    (kbd "TAB")     #'tuned-dired-preview
    "q"             #'quit-window
    "g"             #'revert-buffer)
  (evil-define-key* 'normal tuned-dired-preview-mode-map
    "q" #'tuned-dired-preview-quit
    "g" #'revert-buffer))

(provide 'tuned-dired)
;;; tuned-dired.el ends here
