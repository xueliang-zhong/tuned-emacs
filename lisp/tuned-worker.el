;;; tuned-worker.el --- a child Emacs writes slow data for this one -*- lexical-binding: t; -*-

;; Package-Requires: ((emacs "30.1"))

;;; Commentary:

;; Some listings are slow to build the first time: the documentation line of
;; every command is read with `documentation', which is most of the cost of
;; `tuned-describe-all-key-bindings'.  The data is the same in every Emacs
;; that runs this profile, so a child Emacs can write it once, as JSON, and
;; this Emacs reads it back.  Code is never shared this way: a child cannot
;; load functions into this Emacs, only the data they produce.
;;
;; Safety rules, all enforced here:
;; - The file is read with `json-parse-string', never `read' or `eval'.  A
;;   file that does not parse, has the wrong shape or is too large is ignored.
;; - A row is used only if its command exists here and the file that defines
;;   it still has the modification time and size the child recorded.  The
;;   file also carries a fingerprint of the profile; a stale fingerprint
;;   starts a new child instead of trusting old rows.
;; - The child writes a temporary file and renames it, so a reader never sees
;;   half a file.
;; - The child runs with TUNED_WORKER=1, which keeps init from installing
;;   packages or touching state: two Emacs must never install at once.
;; - One child at a time, at most one attempt per session, a time limit, and
;;   no effect on the user if it fails: the listing is then built here.
;; - `tuned-worker-enabled' turns the whole mechanism off.

;;; Code:

(require 'cl-lib)
(require 'json)
(require 'seq)
(require 'subr-x)
(require 'tuned-core)
(require 'tuned-async)
(require 'tuned-async-evaluate)

(defvar tuned-leader--doc-cache)
(declare-function tuned-leader--doc-line "tuned-key-bindings" (command))

(defgroup tuned-worker nil
  "Slow data that a child Emacs writes for this one."
  :group 'processes)

(defcustom tuned-worker-enabled t
  "Non-nil lets a child Emacs write the data cache while this Emacs is idle."
  :type 'boolean
  :group 'tuned-worker)

(defcustom tuned-worker-idle-delay 4
  "Seconds of idle time before this Emacs reads the cache or starts a child."
  :type 'number
  :group 'tuned-worker)

(defconst tuned-worker-format 1
  "The version of the cache file's layout.  A different number is ignored.")

(defconst tuned-worker--max-bytes (* 4 1024 1024)
  "The largest cache file this Emacs will read.")

(defvar tuned-worker--process nil
  "The child Emacs writing the cache, while it runs.")

(defvar tuned-worker--attempted nil
  "Non-nil once this session has started a child, so it is tried once.")

(defvar tuned-worker--timer nil
  "The idle timer that reads the cache or starts the child, if pending.")

(defun tuned-worker-child-p ()
  "Non-nil in the child Emacs that writes the cache."
  (equal (getenv "TUNED_WORKER") "1"))

(defun tuned-worker-file ()
  "The cache file, in this Emacs's user directory."
  (expand-file-name "tuned-worker-cache.json" user-emacs-directory))

;;; ============================================================
;;; Stamps and the fingerprint
;;; ============================================================

(defun tuned-worker--stamp (path &optional stamps)
  "Return (MTIME SIZE) of PATH, or nil when it does not exist.
STAMPS, a hash table, remembers each file so it is looked up once."
  (let ((known (if stamps (gethash path stamps 'unknown) 'unknown)))
    (if (not (eq known 'unknown))
        known
      (let* ((attrs (and (file-exists-p path) (file-attributes path)))
             (stamp (and attrs
                         (list (floor (float-time
                                       (file-attribute-modification-time attrs)))
                               (file-attribute-size attrs)))))
        (when stamps (puthash path stamp stamps))
        stamp))))

(defun tuned-worker--profile-files ()
  "The files whose change makes the cached data stale."
  (let ((init (expand-file-name "init.el" tuned-root))
        (early (expand-file-name "early-init.el" tuned-root))
        (user (and (fboundp 'tuned-user-file) (tuned-user-file "config.el"))))
    (append (and (file-directory-p tuned-lisp-dir)
                 (directory-files tuned-lisp-dir t "\\.el\\'"))
            (delq nil (list init early user)))))

(defun tuned-worker-fingerprint (&optional files)
  "A hash of FILES' names, sizes and times; the profile's by default."
  (let ((stamps (make-hash-table :test 'equal)))
    (secure-hash
     'sha256
     (mapconcat (lambda (file)
                  (format "%s %S" file (tuned-worker--stamp file stamps)))
                (or files (tuned-worker--profile-files))
                "\n"))))

;;; ============================================================
;;; Writing (in the child)
;;; ============================================================

(defun tuned-worker--row (command doc stamps)
  "The JSON row for COMMAND with its DOC line, or nil when it has no file.
STAMPS is the table of file stamps the write shares."
  (let* ((path (and (symbolp command)
                    (or (symbol-file command 'defun) (symbol-file command))))
         (file (and path
                    (cl-find-if #'file-exists-p
                                (list path (concat path ".el")))))
         (stamp (and file (tuned-worker--stamp (expand-file-name file) stamps))))
    (when stamp
      (vector (symbol-name command) doc (expand-file-name file)
              (car stamp) (cadr stamp)))))

(defun tuned-worker-write (file pairs)
  "Write the cache FILE from PAIRS, each (COMMAND . DOC-LINE).
Return the number of rows written.  The file is replaced atomically."
  (let* ((stamps (make-hash-table :test 'equal))
         (rows (delq nil (mapcar (lambda (pair)
                                   (tuned-worker--row (car pair) (cdr pair) stamps))
                                 pairs)))
         (text (json-serialize
                (list :format tuned-worker-format
                      :fingerprint (tuned-worker-fingerprint)
                      :docs (vconcat rows))))
         (temp (format "%s.tmp-%d" file (emacs-pid))))
    (let ((coding-system-for-write 'utf-8-unix))
      (with-temp-file temp (insert text)))
    (rename-file temp file t)
    (length rows)))

(defun tuned-worker-child-run (file)
  "Write FILE with the documentation lines of every command bound now.
This is the form the child evaluates after its init files."
  (require 'tuned-key-bindings)
  (tuned-worker-write
   file
   (mapcar (lambda (command) (cons command (tuned-leader--doc-line command)))
           (tuned-key-bindings--command-list))))

;;; ============================================================
;;; Reading (in this Emacs)
;;; ============================================================

(defun tuned-worker--read (file)
  "Return the parsed cache FILE as a plist, or nil when it is unusable."
  (condition-case nil
      (when (and (file-readable-p file)
                 (< (or (file-attribute-size (file-attributes file)) 0)
                    tuned-worker--max-bytes))
        (let* ((text (with-temp-buffer
                       (let ((coding-system-for-read 'utf-8))
                         (insert-file-contents file))
                       (buffer-string)))
               (data (json-parse-string text :object-type 'plist
                                             :array-type 'list)))
          (and (listp data)
               (eql (plist-get data :format) tuned-worker-format)
               data)))
    (error nil)))

(defun tuned-worker--fresh-p (data)
  "Non-nil when the cache DATA was written for the profile as it is now."
  (equal (plist-get data :fingerprint) (tuned-worker-fingerprint)))

(defun tuned-worker--valid-row-p (row)
  "Non-nil when ROW has the shape `tuned-worker--row' writes."
  (and (listp row)
       (= (length row) 5)
       (stringp (nth 0 row)) (stringp (nth 1 row)) (stringp (nth 2 row))
       (integerp (nth 3 row)) (integerp (nth 4 row))
       (file-name-absolute-p (nth 2 row))))

(defun tuned-worker-seed (data cache)
  "Put the validated doc lines of DATA into the hash table CACHE.
An entry already in CACHE is kept.  Return the number of entries added."
  (let ((stamps (make-hash-table :test 'equal))
        (added 0))
    (dolist (row (plist-get data :docs))
      (when (tuned-worker--valid-row-p row)
        (pcase-let ((`(,name ,doc ,path ,mtime ,size) row))
          (let ((symbol (intern-soft name)))
            (when (and symbol
                       (fboundp symbol)
                       (not (gethash symbol cache))
                       (equal (tuned-worker--stamp path stamps) (list mtime size)))
              (puthash symbol (cons (symbol-function symbol) doc) cache)
              (cl-incf added))))))
    added))

;;; ============================================================
;;; Starting the child
;;; ============================================================

(defun tuned-worker--child-form ()
  "The form the child evaluates after its init files."
  `(progn
     (setq kill-emacs-hook nil)
     (require 'tuned-worker)
     (tuned-worker-child-run ,(tuned-worker-file))))

(defun tuned-worker-start ()
  "Start the child that writes the cache.  At most once per session."
  (unless (or tuned-worker--attempted
              (and tuned-worker--process
                   (tuned-async-live-p tuned-worker--process)))
    (setq tuned-worker--attempted t)
    (setq tuned-worker--process
          (tuned-async-run
           :command (tuned-async-child-command
                     :init-directory user-emacs-directory
                     :form (format "%S" (tuned-worker--child-form)))
           :owner nil
           :name "tuned-worker"
           :timeout 180
           :environment (cons "TUNED_WORKER=1" process-environment)
           :on-done (lambda (_output code)
                      (tuned-worker--finished code))))))

(defun tuned-worker--finished (code)
  "Note the child's exit CODE; on success, use the new cache at once."
  (setq tuned-worker--process nil)
  (if (eql code 0)
      (when-let* ((data (tuned-worker--read (tuned-worker-file))))
        (require 'tuned-key-bindings nil t)
        (when (and (boundp 'tuned-leader--doc-cache) (tuned-worker--fresh-p data))
          (tuned-worker-seed data tuned-leader--doc-cache)))
    (message "tuned-worker: the cache was not written (exit %s)" code)))

(defun tuned-worker--idle ()
  "Use the cache if it is fresh; otherwise start a child to write it."
  (setq tuned-worker--timer nil)
  (when (and tuned-worker-enabled
             (not (tuned-worker-child-p))
             (not noninteractive))
    (require 'tuned-key-bindings nil t)
    (let ((data (tuned-worker--read (tuned-worker-file))))
      (if (and data (tuned-worker--fresh-p data))
          (when (boundp 'tuned-leader--doc-cache)
            (tuned-worker-seed data tuned-leader--doc-cache))
        (tuned-worker-start)))))

(defun tuned-worker-schedule ()
  "Wait for idle time, then use or write the cache.  Called once at startup."
  (when (and tuned-worker-enabled
             (not (tuned-worker-child-p))
             (not noninteractive)
             (not tuned-worker--timer))
    (setq tuned-worker--timer
          (run-with-idle-timer tuned-worker-idle-delay nil #'tuned-worker--idle))))

(provide 'tuned-worker)
;;; tuned-worker.el ends here
