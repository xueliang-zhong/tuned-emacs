;;; tuned-lean-doc.el --- K shows the documentation of Lean syntax  -*- lexical-binding: t; -*-

;; Author: Xueliang Zhong
;; Version: 0.1.0
;; Package-Requires: ((emacs "30.1") (tuned-async "0.1.0") (tuned-windows "0.1.0"))
;; Keywords: help, languages

;;; Commentary:

;; `K' in `tuned-lean-mode' shows the documentation of the tactic, command,
;; term or attribute syntax at point, of a declaration of Lean's own library
;; such as `Nat' or `List.range', or of a basic symbol or keyword such as
;; `:=' and `def'.  The longest name at point wins.
;;
;; Lean itself writes the data: `tuned-lean-doc-export.lean' lists the first
;; token and the documentation of every syntax kind.  It runs once for each
;; toolchain, in the background, once Emacs is idle after a `.lean' file is
;; opened, or else the first time `K' is pressed; the table is kept in
;; `tuned-lean-doc-directory'.  Only Lean's own syntax and declarations are
;; in it, not those of Mathlib or of the project.  Lean documents neither `:=' nor
;; `def' and its like; the export program carries our explanations of them.
;;
;; `K' on a word of a page opens the page of that word in the same window,
;; in the toolchain of the page, and C-o goes back.
;;
;; When the cursor rests on such a word, a small popup shows the first
;; sentence of its documentation and says that `K' shows the rest
;; (`tuned-lean-doc-hover-mode').  It reads only a table already written.
;;
;; `o' on a page opens the entry under point in the online reference manual,
;; in the web browser, at the toolchain's release.  The manual's index is
;; downloaded once for a release, with `curl', the first time.
;;
;; The toolchain is the one `lean --print-prefix' names in the file's
;; directory, so `lean-toolchain' files and elan overrides are respected.
;; Opening a file runs that program only for a toolchain that elan has
;; already installed, so that looking at a file never downloads one.
;;
;; lean/Tuned/LeanDoc.lean models the token, the entries and the commands,
;; lean/Tuned/LeanDocNav.lean the history of pages,
;; lean/Tuned/LeanDocPrefetch.lean writing the table ahead and the table's
;; name, lean/Tuned/LeanDocWeb.lean the manual's addresses,
;; lean/Tuned/LeanDocHover.lean the note under the cursor, and they prove
;; what these keep.

;;; Code:

(eval-when-compile (require 'tuned-tel))

(require 'seq)
(require 'subr-x)
(require 'tuned-async)
(require 'tuned-help)
(require 'tuned-lean)
(require 'tuned-windows)

(defvar evil-lookup-func)
(declare-function tuned-lean-lens-local-at-point "tuned-lean-lens")
(declare-function posframe-show "posframe")
(declare-function posframe-hide "posframe")
(declare-function posframe-poshandler-point-bottom-left-corner "posframe")

(defgroup tuned-lean-doc nil
  "Documentation of Lean syntax."
  :group 'help
  :prefix "tuned-lean-doc-")

(defcustom tuned-lean-doc-program "lean"
  "The `lean' program.
When it is not on the executable path, the one of elan in ~/.elan/bin is
used."
  :type 'string)

(defcustom tuned-lean-doc-directory
  (locate-user-emacs-file "tuned-lean-doc/")
  "Where the documentation table of each toolchain is kept."
  :type 'directory)

(defcustom tuned-lean-doc-timeout 180
  "Seconds before writing a documentation table is abandoned."
  :type 'number)

(defconst tuned-lean-doc--script
  (expand-file-name
   "../scripts/tuned-lean-doc-export.lean"
   (file-name-directory (or load-file-name buffer-file-name
                            (locate-library "tuned-lean-doc"))))
  "The Lean program that writes the table.")

;; ============================================================
;; The token at point
;; ============================================================

(defun tuned-lean-doc--id-char-p (c)
  "Return non-nil when C continues a Lean identifier.
This is `Lean.isIdRest'."
  (or (<= ?a c ?z) (<= ?A c ?Z) (<= ?0 c ?9)
      (memq c '(?_ ?\' ?! ??))
      ;; `Lean.isLetterLike'.
      (and (<= #x3b1 c #x3c9) (/= c #x3bb))
      (and (<= #x391 c #x3a9) (/= c #x3a0) (/= c #x3a3))
      (<= #x3ca c #x3fb)
      (<= #x1f00 c #x1ffe)
      (<= #x2100 c #x214f)
      (<= #x1d49c c #x1d59f)
      (and (<= #xc0 c #xff) (/= c #xd7) (/= c #xf7))
      (<= #x100 c #x17f)
      ;; `Lean.isSubScriptAlnum'.
      (<= #x2080 c #x2089)
      (<= #x2090 c #x209c)
      (<= #x1d62 c #x1d6a)
      (= c #x2c7c)))

(defun tuned-lean-doc--bounded-p (line start end)
  "Return non-nil when [START, END) of LINE is not cut from an identifier."
  (let ((id (lambda (i)
              (and (< i (length line))
                   (tuned-lean-doc--id-char-p (aref line i))))))
    (not (or (and (> start 0) (funcall id start) (funcall id (1- start)))
             (and (funcall id (1- end)) (funcall id end))
             ;; The part after the dot of `x.max' is not the global `max'.
             (and (> start 1) (funcall id start)
                  (eq (aref line (1- start)) ?.)
                  (funcall id (- start 2)))))))

(defun tuned-lean-doc--token-at (tokens longest line point)
  "Return (START . END) of the longest token at POINT of LINE, or nil.
TOKENS is a hash table whose keys are the tokens, LONGEST the length of
the longest one.  Among equally long ones the leftmost wins."
  (let ((size (length line))
        best)
    (when (< point size)
      (let ((start (max 0 (- point longest -1))))
        (while (<= start point)
          (let ((end (1+ point))
                (limit (min size (+ start longest))))
            (while (<= end limit)
              (when (and (or (null best)
                             (> (- end start) (- (cdr best) (car best))))
                         (gethash (substring line start end) tokens)
                         (tuned-lean-doc--bounded-p line start end))
                (setq best (cons start end)))
              (setq end (1+ end))))
          (setq start (1+ start)))))
    best))

;; ============================================================
;; The table and the entries of a token
;; ============================================================

;; A row is (CATEGORY TOKEN KIND DOC), all strings.  A query is what `K' was
;; pressed on, (LINE COLUMN CATEGORY); its token is found once the table is
;; there, so the first `K' of a toolchain is as exact as the later ones.

(defun tuned-lean-doc--entries (rows token here)
  "Return the documented ROWS of TOKEN.
The explanation of a basic symbol comes first, then the rows of category
HERE, then the others."
  (declare (ftype (function (list string string) list)))
  (let* ((all (seq-filter (lambda (row)
                            (and (equal (cadr row) token)
                                 (not (equal (cadddr row) ""))))
                          rows))
         (rest (seq-remove (lambda (row) (equal (car row) "basic")) all)))
    (append (seq-filter (lambda (row) (equal (car row) "basic")) all)
            (seq-filter (lambda (row) (equal (car row) here)) rest)
            (seq-remove (lambda (row) (equal (car row) here)) rest))))

(tel-declare tuned-lean-doc--entries
  ((rows (list (cons string (cons string (cons string (cons string (list string)))))))
   (token string) (here string))
  (list (cons string (cons string (cons string (cons string (list string)))))))

(tel-theorem lean-doc-mem-entries
    ((rows (list (cons string (cons string (cons string (cons string (list string)))))))
     (token string) (here string)
     (r (cons string (cons string (cons string (cons string (list string)))))))
  :prop (iff (member r (tuned-lean-doc--entries rows token here))
             (and (member r rows)
                  (equal (cadr r) token)
                  (not (equal (cadddr r) ""))))
  :by ((unfold tuned-lean-doc--entries) (grind)))

(defvar tuned-lean-doc--tables (make-hash-table :test #'equal)
  "Hash table from a table file to (ROWS TOKENS LONGEST).")

(defun tuned-lean-doc--read (file)
  "Return (ROWS TOKENS LONGEST) for the table FILE."
  (or (gethash file tuned-lean-doc--tables)
      (let ((tokens (make-hash-table :test #'equal))
            (longest 0)
            rows)
        (with-temp-buffer
          (let ((coding-system-for-read 'utf-8))
            (insert-file-contents file))
          (while (not (eobp))
            (let ((row (json-parse-string
                        (buffer-substring (point) (line-end-position))
                        :array-type 'list)))
              (push row rows)
              (puthash (nth 1 row) t tokens)
              (setq longest (max longest (length (nth 1 row)))))
            (forward-line 1)))
        (puthash file (list (nreverse rows) tokens longest)
                 tuned-lean-doc--tables))))

;; ============================================================
;; The commands, as a state machine
;; ============================================================

(defun tuned-lean-doc--step (state event)
  "Return the state after EVENT happens in STATE.
STATE is a plist of :cached and :building, lists of toolchains, and of
:waiting and :asked, (TOOLCHAIN . QUERY), and :shown, (FILE-TOOLCHAIN
TABLE-TOOLCHAIN QUERY).  EVENT is (ask), (disk VERSION HERE), (press
VERSION QUERY), (built VERSION), (failed VERSION) or (visit VERSION
INSTALLED), which also keeps :tried."
  (let ((new (copy-sequence state))
        (cached (plist-get state :cached))
        (building (plist-get state :building))
        (waiting (plist-get state :waiting))
        (version (nth 1 event)))
    (pcase (car event)
      ('ask
       (setq new (plist-put new :waiting nil))
       (setq new (plist-put new :shown nil))
       (setq new (plist-put new :asked nil)))
      ('disk
       (setq new (plist-put new :cached (if (nth 2 event)
                                            (cons version cached)
                                          (remove version cached)))))
      ('press
       (let ((token (nth 2 event)))
         (if (member version cached)
             (progn
               (setq new (plist-put new :shown (list version version token)))
               (setq new (plist-put new :waiting nil)))
           (unless (member version building)
             (setq new (plist-put new :building (cons version building))))
           (setq new (plist-put new :waiting (cons version token)))
           (setq new (plist-put new :shown nil)))
         (setq new (plist-put new :asked (cons version token)))))
      ('visit
       (when (and (nth 2 event)
                  (not (member version cached))
                  (not (member version building))
                  (not (member version (plist-get state :tried))))
         (setq new (plist-put new :building (cons version building)))
         (setq new (plist-put new :tried
                              (cons version (plist-get state :tried))))))
      ('built
       (when (member version building)
         (setq new (plist-put new :cached (cons version cached)))
         (setq new (plist-put new :building (remove version building)))
         (when (equal (car waiting) version)
           (setq new (plist-put new :shown
                                (list version version (cdr waiting))))
           (setq new (plist-put new :waiting nil)))))
      ('failed
       (when (member version building)
         (setq new (plist-put new :building (remove version building)))
         (when (equal (car waiting) version)
           (setq new (plist-put new :waiting nil))))))
    new))

(defvar tuned-lean-doc--state nil
  "The state of `tuned-lean-doc--step'.")

(defvar tuned-lean-doc--request 0
  "The number of the last `K', so that an older answer is dropped.")

(defun tuned-lean-doc--dispatch (event)
  "Apply EVENT to `tuned-lean-doc--state'."
  (setq tuned-lean-doc--state
        (tuned-lean-doc--step tuned-lean-doc--state event)))

;; ============================================================
;; The online manual
;; ============================================================

;; A target is (RELEASE KIND TACTIC): RELEASE is a string such as "4.36.0",
;; or nil for a toolchain that is not a release.

(defvar tuned-lean-doc--history) ; the pages, defined below

(defconst tuned-lean-doc--site "https://lean-lang.org/doc/reference/"
  "Where the Lean language reference lives.")

(defconst tuned-lean-doc--domains
  '("Verso.Genre.Manual.doc.tactic" "Verso.Genre.Manual.doc.tactic.conv"
    "Verso.Genre.Manual.doc.syntaxKind" "Verso.Genre.Manual.doc")
  "The parts of the manual's index keyed by syntax kind or declaration.")

(defun tuned-lean-doc--release (version)
  "Return the Lean release of toolchain VERSION, or nil."
  (and (string-match
        "---v\\([0-9]+\\.[0-9]+\\.[0-9]+\\(?:-rc[0-9]+\\)?\\) " version)
       (match-string 1 version)))

(defun tuned-lean-doc--root (release)
  "Return the address of the manual of RELEASE."
  (concat tuned-lean-doc--site (or release "latest") "/"))

(defun tuned-lean-doc--safe-p (place)
  "Return non-nil when the path of PLACE cannot climb out of the manual."
  (not (string-match-p "\\.\\.\\|%\\|\\\\" (car (split-string place "#")))))

(defun tuned-lean-doc--url (index target)
  "Return the address of TARGET.
INDEX is called with a release and a kind and returns the place of the
kind in that manual, relative to its root, or nil."
  (pcase-let* ((`(,release ,kind ,tactic) target)
               (place (funcall index release kind)))
    (concat (tuned-lean-doc--root release)
            (cond ((and place (tuned-lean-doc--safe-p place)) place)
                  (tactic "Tactic-Proofs/Tactic-Reference/")
                  (t "")))))

(defun tuned-lean-doc--web-step (index state event)
  "Return the state after EVENT happens in STATE.
STATE is a plist of :cached and :fetching, lists of releases, :waiting, a
target or nil, and :opened, the addresses opened, newest first.  INDEX is
as for `tuned-lean-doc--url'.  EVENT is (press TARGET), (arrived RELEASE)
or (failed RELEASE)."
  (let ((new (copy-sequence state))
        (cached (plist-get state :cached))
        (fetching (plist-get state :fetching))
        (waiting (plist-get state :waiting))
        (opened (plist-get state :opened)))
    (pcase event
      (`(press ,target)
       (let ((release (car target)))
         (if (member release cached)
             (progn
               (setq new (plist-put new :waiting nil))
               (setq new (plist-put new :opened
                                    (cons (tuned-lean-doc--url index target)
                                          opened))))
           (setq new (plist-put new :waiting target))
           (unless (member release fetching)
             (setq new (plist-put new :fetching (cons release fetching)))))))
      (`(,(and kind (or 'arrived 'failed)) ,release)
       (when (member release fetching)
         (setq new (plist-put new :fetching (remove release fetching)))
         (when (eq kind 'arrived)
           (setq new (plist-put new :cached (cons release cached))))
         (when (and waiting (equal (car waiting) release))
           (setq new (plist-put new :waiting nil))
           (setq new (plist-put
                      new :opened
                      (cons (if (eq kind 'arrived)
                                (tuned-lean-doc--url index waiting)
                              (tuned-lean-doc--root release))
                            opened)))))))
    new))

(defvar tuned-lean-doc--web nil
  "The state of `tuned-lean-doc--web-step'.")

(defvar tuned-lean-doc--manuals (make-hash-table :test #'equal)
  "Hash table from a release to its hash table from a kind to its place.")

(defun tuned-lean-doc--place (release kind)
  "Return the place of KIND in the manual of RELEASE, or nil."
  (when-let* ((places (gethash release tuned-lean-doc--manuals)))
    (gethash kind places)))

(defun tuned-lean-doc--manual-file (release)
  "Return the file that keeps the index of the manual of RELEASE.
nil for the latest manual, which changes and is not kept."
  (and release
       (expand-file-name (format "manual-%s.json" release)
                         tuned-lean-doc-directory)))

(defun tuned-lean-doc--read-index (file)
  "Return the places of the manual's index in FILE, or nil.
The result is a hash table from a kind to its place."
  (ignore-errors
    (let ((index (with-temp-buffer
                   (let ((coding-system-for-read 'utf-8))
                     (insert-file-contents file))
                   (json-parse-buffer)))
          (places (make-hash-table :test #'equal)))
      (dolist (domain tuned-lean-doc--domains)
        (when-let* ((part (gethash domain index))
                    (contents (gethash "contents" part)))
          (maphash
           (lambda (kind entries)
             (when-let* (((not (gethash kind places)))
                         (entry (and (> (length entries) 0) (aref entries 0)))
                         (address (gethash "address" entry))
                         (id (gethash "id" entry))
                         ((string-prefix-p "/" address)))
               (puthash kind (concat (substring address 1) "#" id) places)))
           contents)))
      (and (> (hash-table-count places) 0) places))))

(defun tuned-lean-doc--web-dispatch (event)
  "Apply EVENT to `tuned-lean-doc--web', and open what it opened."
  (let ((before (plist-get tuned-lean-doc--web :opened)))
    (setq tuned-lean-doc--web
          (tuned-lean-doc--web-step #'tuned-lean-doc--place
                                    tuned-lean-doc--web event))
    (let ((opened (plist-get tuned-lean-doc--web :opened)))
      (unless (eq opened before)
        (message "Opening %s" (car opened))
        (browse-url (car opened))))))

(defun tuned-lean-doc--fetch (release)
  "Download the index of the manual of RELEASE.
The buffer that asked shows the loader until it arrives."
  (make-directory tuned-lean-doc-directory t)
  (let ((curl (executable-find "curl"))
        (requester (current-buffer))
        (partial (make-temp-file
                  (expand-file-name "partial" tuned-lean-doc-directory))))
    (if (not curl)
        (progn (delete-file partial)
               (tuned-lean-doc--web-dispatch (list 'failed release)))
      (message "Downloading the index of the Lean manual...")
      (prog1
      (tuned-async-run
       :name "tuned-lean-manual"
       :command (list curl "-fsSL" "-o" partial
                      (concat (tuned-lean-doc--root release) "xref.json"))
       :owner nil
       :timeout 60
       :on-done
       (lambda (output code)
         (tuned-lean--job-end requester 'manual)
         (let ((places (and (eql code 0)
                            (tuned-lean-doc--read-index partial))))
           (if (not places)
               (progn
                 (delete-file partial)
                 (message "No index of the Lean manual: %s"
                          (string-trim output))
                 (tuned-lean-doc--web-dispatch (list 'failed release)))
             (if-let* ((file (tuned-lean-doc--manual-file release)))
                 (rename-file partial file t)
               (delete-file partial))
             (puthash release places tuned-lean-doc--manuals)
             (tuned-lean-doc--web-dispatch (list 'arrived release))))))
        (tuned-lean--job-begin requester 'manual "Lean manual")))))

(defun tuned-lean-doc--load-kept (release)
  "Read the index of the manual of RELEASE kept from an earlier session."
  (let ((file (tuned-lean-doc--manual-file release)))
    (when (and file
               (not (member release (plist-get tuned-lean-doc--web :cached)))
               (file-exists-p file))
      (when-let* ((places (tuned-lean-doc--read-index file)))
        (puthash release places tuned-lean-doc--manuals)
        (setq tuned-lean-doc--web
              (plist-put (copy-sequence tuned-lean-doc--web) :cached
                         (cons release
                               (plist-get tuned-lean-doc--web :cached))))))))

(defun tuned-lean-doc--shown (index state target)
  "Return the address a page shows for TARGET in STATE.
It is the address a press opens when the index is here, and the front page
of the manual before.  STATE and INDEX are as for
`tuned-lean-doc--web-step'.  Modelled by `Tuned.LeanDocWeb.shown'."
  (if (member (car target) (plist-get state :cached))
      (tuned-lean-doc--url index target)
    (tuned-lean-doc--root (car target))))

(defun tuned-lean-doc--shown-url (target)
  "Return the address to show for TARGET on a page."
  (tuned-lean-doc--load-kept (car target))
  (tuned-lean-doc--shown #'tuned-lean-doc--place tuned-lean-doc--web target))

(defun tuned-lean-doc--open (target)
  "Open TARGET in the web browser, downloading the index first if needed."
  (let ((release (car target)))
    (tuned-lean-doc--load-kept release)
    (let ((fetching (member release
                            (plist-get tuned-lean-doc--web :fetching))))
      (tuned-lean-doc--web-dispatch (list 'press target))
      (unless (or fetching
                  (member release (plist-get tuned-lean-doc--web :cached)))
        (condition-case err
            (tuned-lean-doc--fetch release)
          (error
           (tuned-lean-doc--web-dispatch (list 'failed release))
           (signal (car err) (cdr err))))))))

(defun tuned-lean-doc-browse ()
  "Open the entry under point in the online Lean reference manual."
  (interactive)
  (let ((version (car (plist-get tuned-lean-doc--history :cur)))
        (kind (get-text-property (point) 'tuned-lean-doc-kind)))
    (unless (and version kind)
      (user-error "No entry at point"))
    (tuned-lean-doc--open
     (list (tuned-lean-doc--release version)
           kind
           (equal (get-text-property (point) 'tuned-lean-doc-category)
                  "tactic")))))

;; ============================================================
;; The page
;; ============================================================

(defun tuned-lean-doc--code (code)
  "Return CODE with the colors of `tuned-lean-mode'."
  (with-temp-buffer
    (delay-mode-hooks (tuned-lean-mode))
    (insert code)
    (font-lock-ensure)
    (let ((text (buffer-string)))
      ;; Under the Lean colors, so that plain names read as code too.
      (add-face-text-property 0 (length text) 'font-lock-constant-face t text)
      text)))

(defun tuned-lean-doc--prose (line)
  "Return LINE of Markdown with its inline code and bold text colored."
  (let ((start 0)
        parts)
    (while (string-match "``\\(.+?\\)``\\|`\\([^`]+\\)`\\|\\*\\*\\([^*]+\\)\\*\\*"
                         line start)
      (let ((end (match-end 0))
            (code (or (match-string 1 line) (match-string 2 line)))
            (bold (match-string 3 line)))
        (push (substring line start (match-beginning 0)) parts)
        (push (if code
                  (save-match-data (tuned-lean-doc--code code))
                (propertize bold 'face 'bold))
              parts)
        (setq start end)))
    (push (substring line start) parts)
    (apply #'concat (nreverse parts))))

(defun tuned-lean-doc--mark (line)
  "Return what LINE of a documentation comment is, seen on its own."
  (cond
   ((string-match-p "\\`[ \t]*```" line) 'fence)
   ((string-match-p "\\`[ \t]*\\'" line) 'blank)
   ((string-match-p "\\`[ \t]*\\(?:[-*+]\\|[0-9]+[.)]\\) " line) 'item)
   ((string-match-p "\\`[ \t]*#+ " line) 'heading)
   ((string-match-p "\\`\\(?: \\{4\\}\\|[ \t]*\t\\)" line) 'deep)
   (t 'text)))

(defun tuned-lean-doc--fill (lines)
  "Return the lines of the page made from LINES, each a (MARK . BODY).
The result is a list of (MARK . BODIES): the hard-wrapped lines of a
paragraph or list item are one.  A line after a colon stays on its own,
and so does every line of a fenced code block."
  (let (fenced done)
    (dolist (line lines)
      (let ((mark (car line))
            (body (cdr line))
            (top (car done)))
        (cond
         ((eq mark 'fence)
          (setq fenced (not fenced))
          (push (list 'fence body) done))
         (fenced (push (list 'code body) done))
         ((and (eq mark 'text)
               (memq (car top) '(text item))
               ;; The newest body is the first.
               (not (string-suffix-p ":" (cadr top))))
          (setcdr top (cons body (cdr top))))
         (t (push (list mark body) done)))))
    (mapcar (lambda (block) (cons (car block) (reverse (cdr block))))
            (nreverse done))))

(defun tuned-lean-doc--filled-lines (doc)
  "Return the lines of DOC with its paragraphs joined."
  (mapcar
   (lambda (block)
     (let ((bodies (cdr block)))
       (string-join (cons (car bodies) (mapcar #'string-trim-left (cdr bodies)))
                    " ")))
   (tuned-lean-doc--fill
    (mapcar (lambda (line)
              (let ((line (string-trim-right line)))
                (cons (tuned-lean-doc--mark line) line)))
            (split-string (string-trim doc) "\n")))))

(defun tuned-lean-doc--markdown (doc)
  "Return the documentation string DOC, colored for reading.
The hard wraps inside a paragraph are undone.  Code blocks and inline code
get the colors of Lean and lose their Markdown marks; headings and list
bullets stand out."
  (let (out block fenced)
    (dolist (line (tuned-lean-doc--filled-lines doc))
      (cond
       ((string-match-p "\\`[ \t]*```" line)
        (when fenced
          (push (tuned-lean-doc--code (string-join (nreverse block) "\n")) out)
          (setq block nil))
        (setq fenced (not fenced)))
       (fenced (push (concat "    " line) block))
       ((string-match "\\`#+ +" line)
        (push (propertize (substring line (match-end 0))
                          'face 'font-lock-function-name-face)
              out))
       ((string-match "\\`\\([ \t]*\\)\\([-*]\\) +" line)
        (push (propertize
               (concat (match-string 1 line)
                       (propertize "•" 'face 'font-lock-keyword-face) " "
                       (tuned-lean-doc--prose (substring line (match-end 0))))
               'wrap-prefix (concat (match-string 1 line) "  "))
              out))
       (t (push (tuned-lean-doc--prose line) out))))
    ;; A fence that is never closed keeps its lines.
    (when block
      (push (tuned-lean-doc--code (string-join (nreverse block) "\n")) out))
    (string-join (nreverse out) "\n")))

;; Many fonts lack some of these, ₙ above all, and draw a box with its
;; code.  Asking Emacs whether a font has them was not reliable, so every
;; one is drawn as a lowered plain letter.  The text itself is unchanged.
(defconst tuned-lean-doc--subscripts
  '((?ₐ . "a") (?ₑ . "e") (?ₒ . "o") (?ₓ . "x") (?ₕ . "h") (?ₖ . "k")
    (?ₗ . "l") (?ₘ . "m") (?ₙ . "n") (?ₚ . "p") (?ₛ . "s") (?ₜ . "t"))
  "Subscript letters that many fonts lack, and their plain letters.")

(defun tuned-lean-doc--lower-subscripts ()
  "Draw the subscript letters of the buffer with letters every font has."
  (save-excursion
    (goto-char (point-min))
    (while (re-search-forward "[ₐₑₒₓₕₖₗₘₙₚₛₜ]" nil t)
      (put-text-property
       (match-beginning 0) (match-end 0) 'display
       (list '(raise -0.2) '(height 0.8)
             (cdr (assq (char-before) tuned-lean-doc--subscripts)))))))

;; A page is (TOOLCHAIN TOKEN POINT CATEGORY).

(defun tuned-lean-doc--script-hash ()
  "Return the hash of the export program."
  (with-temp-buffer
    (insert-file-contents-literally tuned-lean-doc--script)
    (secure-hash 'sha1 (current-buffer))))

(defun tuned-lean-doc--file (version)
  "Return the table file of toolchain VERSION."
  ;; The export program is part of the name: a changed one writes anew.
  ;; Its text, not its time, which every checkout of the file changes.
  (expand-file-name (concat (secure-hash
                             'sha1 (concat version " "
                                           (tuned-lean-doc--script-hash)))
                            ".jsonl")
                    tuned-lean-doc-directory))

(defun tuned-lean-doc--word (line column)
  "Return the identifier at COLUMN of LINE, or nil."
  (let ((start column)
        (end column))
    (while (and (> start 0)
                (tuned-lean-doc--id-char-p (aref line (1- start))))
      (setq start (1- start)))
    (while (and (< end (length line))
                (tuned-lean-doc--id-char-p (aref line end)))
      (setq end (1+ end)))
    (and (< start end) (substring line start end))))

(defun tuned-lean-doc--nav-step (has state event)
  "Return the history after EVENT happens in STATE.
STATE is a plist of :cur, a page or nil, :back, the pages to go back to,
and :pending, (TOOLCHAIN . TOKEN) of a `K' in a source file.  HAS is called
with a toolchain and a token and says whether it is documented.  EVENT is
(ask VERSION TOKEN), (arrive VERSION TOKEN CATEGORY), (follow TOKEN POINT
CATEGORY), (back) or (close)."
  (let ((new (copy-sequence state))
        (cur (plist-get state :cur))
        (back (plist-get state :back)))
    (pcase event
      (`(ask ,version ,token)
       (setq new (plist-put new :pending (cons version token))))
      (`(arrive ,version ,token ,category)
       (when (equal (plist-get state :pending) (cons version token))
         (when (funcall has version token)
           (setq new (plist-put new :cur (list version token 0 category)))
           (setq new (plist-put new :back nil)))
         (setq new (plist-put new :pending nil))))
      (`(follow ,token ,point ,category)
       (when cur
         (pcase-let ((`(,version ,own ,_ ,own-category) cur))
           (when (and (funcall has version token)
                      (not (equal token own)))
             (setq new (plist-put new :cur
                                  (list version token 0 category)))
             (setq new (plist-put new :back
                                  (cons (list version own point own-category)
                                        back))))
           (setq new (plist-put new :pending nil)))))
      (`(back)
       (when back
         (setq new (plist-put new :cur (car back)))
         (setq new (plist-put new :back (cdr back)))
         (setq new (plist-put new :pending nil))))
      (`(close)
       (setq new (list :cur nil :back nil :pending nil))))
    new))

(defvar tuned-lean-doc--history nil
  "The state of `tuned-lean-doc--nav-step'.")

(defun tuned-lean-doc--rows (version token)
  "Return the documented entries of TOKEN in the table of VERSION."
  (let ((file (tuned-lean-doc--file version)))
    (and token
         (file-exists-p file)
         (tuned-lean-doc--entries
          (car (tuned-lean-doc--read file)) token nil))))

(defun tuned-lean-doc--navigate (event)
  "Apply EVENT to `tuned-lean-doc--history'."
  (setq tuned-lean-doc--history
        (tuned-lean-doc--nav-step #'tuned-lean-doc--rows
                                  tuned-lean-doc--history event)))

(defun tuned-lean-doc--token (version line column)
  "Return the token at COLUMN of LINE for toolchain VERSION, or nil."
  (pcase-let* ((`(,_ ,tokens ,longest)
                (tuned-lean-doc--read (tuned-lean-doc--file version)))
               (span (tuned-lean-doc--token-at tokens longest line column)))
    (if span
        (substring line (car span) (cdr span))
      (tuned-lean-doc--word line column))))

(defvar-keymap tuned-lean-doc-mode-map
  :doc "Keymap for `tuned-lean-doc-mode'."
  "K" #'tuned-lean-doc-follow
  "<escape>" #'quit-window
  "C-o" #'tuned-lean-doc-back
  "o" #'tuned-lean-doc-browse)

(define-derived-mode tuned-lean-doc-mode special-mode "Lean-Doc"
  "Major mode for the documentation of Lean syntax.
The page is read-only and its long lines are wrapped.  `K' opens the
documentation of the word at point, \\`C-o' goes back, `o' opens the entry
in the online manual and `q' quits.  Each entry ends with the address of
the manual, which \\`RET' or a click opens too."
  (visual-line-mode 1))
(tuned-help-bind tuned-lean-doc-mode-map)

(defun tuned-lean-doc--render ()
  "Show the current page of `tuned-lean-doc--history'."
  (pcase-let* ((`(,version ,token ,point ,here)
                (plist-get tuned-lean-doc--history :cur))
               (entries (tuned-lean-doc--entries
                         (car (tuned-lean-doc--read
                               (tuned-lean-doc--file version)))
                         token here))
               ;; One buffer for every page, so they share the window.  The
               ;; name makes it a `lookup' window of `tuned-windows'.
               (name (format "*lookup: lean %s*" token))
               (buffer (or (seq-find (lambda (buffer)
                                       (eq (buffer-local-value 'major-mode buffer)
                                           'tuned-lean-doc-mode))
                                     (buffer-list))
                           (get-buffer-create name))))
    (with-current-buffer buffer
      (tuned-lean-doc-mode)
      (rename-buffer name t)
      (let ((inhibit-read-only t))
        (erase-buffer)
        (dolist (row entries)
          (pcase-let ((`(,category ,_ ,kind ,doc) row)
                      (start (point)))
            (insert (propertize (format "%s  %s" category token) 'face 'bold))
            ;; A basic symbol is our own text: no kind, no page of its own.
            (unless (equal category "basic")
              (insert "  " (propertize kind 'face 'shadow)))
            (insert "\n\n" (tuned-lean-doc--markdown doc) "\n\n")
            (unless (equal category "basic")
              (insert (propertize "Online manual: " 'face 'shadow))
              ;; Says where `o' goes, so the key need not be known.
              (insert-text-button
               (tuned-lean-doc--shown-url
                (list (tuned-lean-doc--release version) kind
                      (equal category "tactic")))
               'action (lambda (button)
                         (goto-char (button-start button))
                         (tuned-lean-doc-browse))
               'follow-link t
               'help-echo "RET, a click or o opens it in the web browser")
              (insert (propertize "  (RET, click or o opens it)" 'face 'shadow)
                      "\n"))
            (insert "\n\n")
            (add-text-properties start (point)
                                 (list 'tuned-lean-doc-category category
                                       'tuned-lean-doc-kind kind))))
        (tuned-lean-doc--lower-subscripts)))
    ;; Below the source, not beside it: the echo area already pops up there.
    (pop-to-buffer buffer '(tuned-windows-display-buffer-action
                            (direction . below)))
    ;; Again once it is shown: the default here truncates long lines.
    (with-current-buffer buffer
      (setq-local truncate-lines nil
                  truncate-partial-width-windows nil
                  word-wrap t)
      (goto-char (if (> point 0) point (point-min)))
      (set-window-point (get-buffer-window buffer) (point)))))

(defun tuned-lean-doc--show (version query)
  "Show the documentation for QUERY from the table of VERSION.
This answers a `K' in a source file and starts a new history."
  (pcase-let* ((`(,line ,column ,here) query)
               (token (tuned-lean-doc--token version line column)))
    (cond
     ((not token) (message "No Lean syntax at point"))
     ((not (tuned-lean-doc--rows version token))
      (message "No documentation for %s" token))
     (t
      (tuned-lean-doc--navigate (list 'ask version token))
      (tuned-lean-doc--navigate (list 'arrive version token here))
      (tuned-lean-doc--render)))))

(defun tuned-lean-doc--overtake ()
  "Drop the answer of a `K' in a source file that has not come yet."
  (setq tuned-lean-doc--request (1+ tuned-lean-doc--request))
  (tuned-lean-doc--dispatch '(ask)))

(defun tuned-lean-doc-follow ()
  "Show the documentation of the word at point of a documentation page."
  (interactive)
  (let ((version (car (plist-get tuned-lean-doc--history :cur))))
    (unless version
      (user-error "No page to follow from"))
    (tuned-lean-doc--overtake)
    (unless (file-exists-p (tuned-lean-doc--file version))
      (user-error "The table is gone; press K in the Lean file again"))
    (let ((token (tuned-lean-doc--token
                  version
                  (buffer-substring-no-properties
                   (line-beginning-position) (line-end-position))
                  (- (point) (line-beginning-position))))
          (before (plist-get tuned-lean-doc--history :cur)))
      (unless token
        (user-error "No Lean syntax at point"))
      (tuned-lean-doc--navigate
       (list 'follow token (point)
             (get-text-property (point) 'tuned-lean-doc-category)))
      (cond
       ((not (equal before (plist-get tuned-lean-doc--history :cur)))
        (tuned-lean-doc--render))
       ((not (equal token (nth 1 before)))
        (message "No documentation for %s" token))))))

(defun tuned-lean-doc-back ()
  "Go back to the previous documentation page."
  (interactive)
  (unless (plist-get tuned-lean-doc--history :back)
    (user-error "No earlier page"))
  (tuned-lean-doc--overtake)
  (tuned-lean-doc--navigate '(back))
  (tuned-lean-doc--render))

(tuned-help-define-menu tuned-lean-doc-mode
  ("Pages"
   ("K" "Documentation of the word at point" tuned-lean-doc-follow)
   ("C-o" "Go back to the previous page" tuned-lean-doc-back)
   ("o" "Open the entry in the online manual" tuned-lean-doc-browse)))

;; ============================================================
;; Lean processes
;; ============================================================

(defun tuned-lean-doc--program ()
  "Return the `lean' program to run, or signal a `user-error'."
  (or (executable-find tuned-lean-doc-program)
      (executable-find (expand-file-name "~/.elan/bin/lean"))
      (user-error "No `%s' program found" tuned-lean-doc-program)))

(defun tuned-lean-doc--version (prefix)
  "Return the name of the toolchain installed at PREFIX.
The time of its `lean' program is part of it, so that a channel such as
`stable' gets a new table after an update."
  (let ((lean (tuned-lean-doc--lean prefix)))
    (format "%s %s" prefix
            (format-time-string
             "%s" (file-attribute-modification-time (file-attributes lean))))))

(defun tuned-lean-doc--build (version program directory)
  "Write the table of VERSION with PROGRAM, run in DIRECTORY."
  (make-directory tuned-lean-doc-directory t)
  (let ((file (tuned-lean-doc--file version))
        (requester (current-buffer))
        (partial (make-temp-file
                  (expand-file-name "partial" tuned-lean-doc-directory))))
    (prog1
    (tuned-async-run
     :name "tuned-lean-doc"
     :command (list program "--run" tuned-lean-doc--script partial)
     :directory directory
     :owner nil                ; the table is for every buffer
     :timeout tuned-lean-doc-timeout
     :on-done
     (lambda (output code)
       (tuned-lean--job-end requester 'table)
       (if (and (eql code 0)
                (> (or (file-attribute-size (file-attributes partial)) 0) 0))
           (let ((old (plist-get tuned-lean-doc--state :waiting)))
             (rename-file partial file t)
             (remhash file tuned-lean-doc--tables)
             (tuned-lean-doc--dispatch (list 'built version))
             ;; A table written ahead says nothing.
             (when (equal (car old) version)
               (tuned-lean-doc--show version (cdr old))))
         (delete-file partial)
         (let ((waiting (plist-get tuned-lean-doc--state :waiting)))
           (tuned-lean-doc--dispatch (list 'failed version))
           (when (equal (car waiting) version)
             (message "Lean documentation table failed (%s): %s"
                      code (string-trim output)))))))
      (tuned-lean--job-begin requester 'table "Lean docs"))))

(defun tuned-lean-doc--press (version query program directory)
  "Answer `K' on QUERY for the toolchain VERSION.
PROGRAM and DIRECTORY are used when the table has to be written."
  (tuned-lean-doc--dispatch
   (list 'disk version (file-exists-p (tuned-lean-doc--file version))))
  (let ((building (member version
                          (plist-get tuned-lean-doc--state :building))))
    (tuned-lean-doc--dispatch (list 'press version query))
    (cond
     ((member version (plist-get tuned-lean-doc--state :cached))
      (tuned-lean-doc--show version query))
     (building
      (message "Still writing the Lean documentation table..."))
     (t
      (message "Writing the Lean documentation table, this happens once...")
      (condition-case err
          (tuned-lean-doc--build version program directory)
        (error
         (tuned-lean-doc--dispatch (list 'failed version))
         (signal (car err) (cdr err))))))))

(defun tuned-lean-doc--category ()
  "Guess the syntax category at point, to order the entries."
  (save-excursion
    (let ((point (point)))
      (cond
       ((progn (skip-chars-backward "^][\n")
               (and (> (point) (1+ (point-min)))
                    (eq (char-before) ?\[)
                    (eq (char-before (1- (point))) ?@)))
        "attr")
       ;; In the first word of a line that is not indented.
       ((progn (goto-char point)
               (skip-chars-backward "^ \t\n")
               (bolp))
        "command")
       ;; After `by' in the same declaration.
       ((progn
          (goto-char point)
          (re-search-backward
           "\\_<by\\_>"
           (save-excursion
             (if (re-search-backward "^[^ \t\n]" nil t) (point) (point-min)))
           t))
        "tactic")
       (t "term")))))

(defun tuned-lean-doc--query ()
  "Return (LINE COLUMN CATEGORY) for point."
  (list (buffer-substring-no-properties
         (line-beginning-position) (line-end-position))
        (- (point) (line-beginning-position))
        (tuned-lean-doc--category)))

;; ============================================================
;; Writing the table ahead
;; ============================================================

(defun tuned-lean-doc--elan-home ()
  "Return the directory elan keeps its toolchains in."
  (file-name-as-directory
   (expand-file-name (or (getenv "ELAN_HOME") "~/.elan"))))

(defun tuned-lean-doc--file-string (file)
  "Return the text of FILE, or nil when there is none."
  (when (file-readable-p file)
    (with-temp-buffer
      (insert-file-contents file)
      (buffer-string))))

(defun tuned-lean-doc--installed-prefix (directory)
  "Return the installed elan toolchain of DIRECTORY, or nil.
No program is run.  nil also when it cannot be told without one: with an
elan override or $ELAN_TOOLCHAIN, or with a toolchain not installed."
  (let* ((home (tuned-lean-doc--elan-home))
         (settings (tuned-lean-doc--file-string
                    (expand-file-name "settings.toml" home)))
         (root (locate-dominating-file directory "lean-toolchain"))
         (name (if root
                   (tuned-lean-doc--file-string
                    (expand-file-name "lean-toolchain" root))
                 (and settings
                      (string-match
                       "^default_toolchain[ \t]*=[ \t]*\"\\([^\"]+\\)\"" settings)
                      (match-string 1 settings)))))
    (when (and name
               (not (getenv "ELAN_TOOLCHAIN"))
               (not (and settings
                         (tuned-lean-doc--overridden-p settings directory))))
      (let ((prefix (expand-file-name
                     (string-replace
                      ":" "---"
                      (string-replace "/" "--" (string-trim name)))
                     (expand-file-name "toolchains" home))))
        (and (file-exists-p (tuned-lean-doc--lean prefix))
             prefix)))))

(defun tuned-lean-doc--overridden-p (settings directory)
  "Return non-nil when SETTINGS of elan override the toolchain of DIRECTORY."
  (with-temp-buffer
    (insert settings)
    (goto-char (point-min))
    (let (found)
      (when (re-search-forward "^\\[overrides\\]" nil t)
        (while (and (not found)
                    (= (forward-line 1) 0)
                    (not (eobp))
                    (not (looking-at-p "\\[")))
          (when (looking-at "[\"']\\([^\"'\n]+\\)[\"'][ \t]*=")
            (setq found (file-in-directory-p directory (match-string 1))))))
      found)))

(defun tuned-lean-doc--lean (prefix)
  "Return the `lean' program of the toolchain installed at PREFIX."
  (expand-file-name (concat "bin/lean" (car exec-suffixes)) prefix))

;;;###autoload
(defun tuned-lean-doc-prefetch (directory &optional buffer)
  "Write the table of the toolchain of DIRECTORY, unless there is one.
Nothing is shown but the loader in the mode line of BUFFER, the Lean buffer
that asked.  Each toolchain is tried once in a session."
  (save-current-buffer
  (when (buffer-live-p buffer) (set-buffer buffer))
  (when (file-directory-p directory)
    (when-let* ((prefix (tuned-lean-doc--installed-prefix directory)))
      (let ((version (tuned-lean-doc--version prefix))
            (tried (plist-get tuned-lean-doc--state :tried)))
        (tuned-lean-doc--dispatch
         (list 'disk version
               (file-exists-p (tuned-lean-doc--file version))))
        (tuned-lean-doc--dispatch (list 'visit version t))
        (unless (eq tried (plist-get tuned-lean-doc--state :tried))
          (condition-case err
              ;; The toolchain's own `lean': elan's could download.
              (tuned-lean-doc--build
               version (tuned-lean-doc--lean prefix) directory)
            (error
             (tuned-lean-doc--dispatch (list 'failed version))
             (signal (car err) (cdr err))))))))))

;;;###autoload
(defun tuned-lean-doc ()
  "Show the documentation of the Lean syntax at point, in the background."
  (interactive)
  (let ((program (tuned-lean-doc--program))
        (request (setq tuned-lean-doc--request (1+ tuned-lean-doc--request)))
        (directory default-directory)
        (query (tuned-lean-doc--query)))
    (tuned-lean-doc--dispatch '(ask))
    (tuned-async-run
     :name "tuned-lean-prefix"
     :command (list program "--print-prefix")
     :directory directory
     :owner nil
     :timeout tuned-lean-doc-timeout
     :on-done
     (lambda (output code)
       (when (eql request tuned-lean-doc--request)
         (if (eql code 0)
             (tuned-lean-doc--press
              (tuned-lean-doc--version
               (car (last (split-string output "[\r\n]+" t))))
              query program directory)
           (message "lean --print-prefix failed: %s" (string-trim output))))))))

;; ============================================================
;; A note on the word under the cursor
;; ============================================================

(defcustom tuned-lean-doc-hover-display 'echo
  "Where the note under the cursor shows.
`echo' is the echo area, in one line that fits it, which leaves the text
alone; `popup' is a child frame at the word, in a graphic display with the
package posframe."
  :type '(choice (const :tag "Echo area" echo)
                 (const :tag "Popup at the word" popup))
  :local t
  :group 'tuned-lean)

(defcustom tuned-lean-doc-hover-delay 0.3
  "Seconds the cursor rests on a word before its note is shown."
  :type 'number)

(defcustom tuned-lean-doc-hover-limit 160
  "The most characters of documentation a note shows."
  :type 'natnum)

(defcustom tuned-lean-doc-hover-doc-lines 8
  "The most lines of a doc comment the note of a definition shows."
  :type 'natnum)

(defun tuned-lean-doc--summary (limit text)
  "Return the note of the paragraph TEXT, at most LIMIT characters.
It is the first sentence, which ends at the first `.' followed by a space
outside inline code, or else the whole paragraph; one longer than LIMIT
is cut and ends with an ellipsis.  Modelled by
`Tuned.LeanDocHover.summary'."
  (let ((size (length text))
        (i 0)
        code end)
    (while (and (not end) (< i size))
      (let ((c (aref text i)))
        (cond ((eq c ?`) (setq code (not code)))
              ((and (not code) (eq c ?.) (< (1+ i) size)
                    (eq (aref text (1+ i)) ?\s))
               (setq end (1+ i)))))
      (setq i (1+ i)))
    (let ((n (or end size)))
      (if (<= n limit)
          (substring text 0 n)
        (concat (substring text 0 limit) "…")))))

(defun tuned-lean-doc--hover-step (state event)
  "Return the state of the note after EVENT happens in STATE.
STATE is a plist of :gen, the number of the current wait, :shown, the place
the note was shown at, or nil, :pending, whether a rest is waited for, and
:spent, whether the one retry since the last command is used up.  A place
is where the note's word is on the screen.  EVENT is (command PLACE),
\(check PLACE), (rest GEN PLACE) or (leave).  Modelled by
`Tuned.LeanDocHover.step'."
  ;; Before the first command there is no retry to give.
  (let* ((state (or state (list :gen 0 :shown nil :pending nil :spent t)))
         (gen (plist-get state :gen))
         (shown (plist-get state :shown))
         (spent (plist-get state :spent)))
    (pcase event
      (`(command ,place)
       (if (and shown (equal shown place))
           state
         (list :gen (1+ gen) :shown nil :pending t :spent nil)))
      (`(check ,place)
       (if (or (not shown) (equal shown place))
           state
         (list :gen (1+ gen) :shown nil :pending (not spent) :spent t)))
      (`(rest ,g ,place)
       (if (and (eql g gen) (plist-get state :pending))
           (list :gen gen :shown place :pending nil :spent spent)
         state))
      (`(leave)
       (list :gen (1+ gen) :shown nil :pending nil :spent t)))))

(defvar tuned-lean-doc--hover nil
  "The state of `tuned-lean-doc--hover-step'.
There is one note, so one state for all buffers.")

(defvar tuned-lean-doc--hover-anchor nil
  "The (WINDOW BUFFER SPAN) of the word of the note that is shown.")

(defvar tuned-lean-doc--hover-text nil
  "What the echo area shows as the note, on a display without child frames.")

(defvar-local tuned-lean-doc--hover-version 'unknown
  "The toolchain of this buffer, found without running a program.
nil when it cannot be found so.")

(defvar tuned-lean-doc--hover-timer nil
  "The timer of the last rest.")

(defconst tuned-lean-doc--hover-buffer " *tuned-lean-note*"
  "The buffer of the note's child frame.")

(defun tuned-lean-doc--hover-ok ()
  "Return non-nil when a note may show at the cursor."
  (and (eq (window-buffer (selected-window)) (current-buffer))
       (not (minibufferp))
       (or (not (bound-and-true-p evil-local-mode))
           (eq (bound-and-true-p evil-state) 'normal))))

(defun tuned-lean-doc--hover-table ()
  "Return the table file of this buffer's toolchain when it is written."
  (when (eq tuned-lean-doc--hover-version 'unknown)
    (setq tuned-lean-doc--hover-version
          (when-let* ((prefix (and default-directory
                                   (tuned-lean-doc--installed-prefix
                                    default-directory))))
            (tuned-lean-doc--version prefix))))
  (when-let* ((version tuned-lean-doc--hover-version)
              (file (tuned-lean-doc--file version)))
    (and (file-exists-p file) file)))

(defun tuned-lean-doc--hover-at ()
  "Return (SPAN TOKEN TEXT) for what the note at point tells, or nil.
It is the definition named at point or the syntax there, whichever `C-]'
would go to; see `tuned-lean--meaning'.  A name that is neither may be a
hypothesis, which Lean's table of the file knows."
  ;; Reading a large project gives way to the next key.
  (let ((found (while-no-input
                 (if (eq (tuned-lean--meaning-at-point) 'definition)
                     (or (tuned-lean--definition-at-point)
                         (and (featurep 'tuned-lean-lens)
                              (tuned-lean-lens-local-at-point)))
                   (tuned-lean-doc--hover-syntax)))))
    (and (consp found) found)))

(defun tuned-lean-doc--hover-syntax ()
  "Return (SPAN TOKEN TEXT) for the documented word at point, or nil.
SPAN is the word's (START . END) in the buffer, TEXT its note.  Only a
table already written is read."
  (when-let* ((file (tuned-lean-doc--hover-table)))
    (pcase-let* ((`(,rows ,tokens ,longest) (tuned-lean-doc--read file))
                 (bol (line-beginning-position))
                 (line (buffer-substring-no-properties bol (line-end-position)))
                 (span (tuned-lean-doc--token-at tokens longest line
                                                 (- (point) bol))))
      (when-let* ((token (and span (substring line (car span) (cdr span))))
                  (row (car (tuned-lean-doc--entries
                             rows token (tuned-lean-doc--category))))
                  (paragraph (seq-find (lambda (l) (not (string-blank-p l)))
                                       (tuned-lean-doc--filled-lines
                                        (nth 3 row)))))
        (list (cons (+ bol (car span)) (+ bol (cdr span)))
              token
              (tuned-lean-doc--summary tuned-lean-doc-hover-limit
                                       (string-trim paragraph)))))))

(defun tuned-lean-doc--definition-body (info)
  "Return the note of a definition described by the plist INFO.
It shows the signature, then the doc comment."
  (let* ((doc (plist-get info :doc))
         (lines (and doc (split-string (tuned-lean-doc--markdown doc) "\n")))
         (more (plist-get info :more)))
    (string-join
     (delq nil
           (list
            (tuned-lean-doc--code (plist-get info :signature))
            (and lines
                 (string-join
                  (append (take tuned-lean-doc-hover-doc-lines lines)
                          (and (> (length lines) tuned-lean-doc-hover-doc-lines)
                               '("…")))
                  "\n"))
            ;; A hypothesis has no definition to go to.
            (and (not (plist-get info :local))
                 (propertize
                  (concat (if (bound-and-true-p evil-local-mode)
                              "C-]"
                            (substitute-command-keys
                             "\\[xref-find-definitions]"))
                          ": go to the definition"
                          (and (> more 0) (format " (%d more)" more)))
                  'face 'shadow))))
     "\n")))

(defun tuned-lean-doc--hover-body (token text)
  "Return the note of TOKEN whose documentation starts with TEXT.
TEXT may be the plist of a definition instead."
  (if (consp text)
      (tuned-lean-doc--definition-body text)
    (with-temp-buffer
      (insert (tuned-lean-doc--prose text))
      (let ((fill-column 60))
        (fill-region (point-min) (point-max)))
      (goto-char (point-min))
      (insert (propertize token 'face 'bold) "  ")
      (goto-char (point-max))
      (insert "\n" (propertize "K: the full documentation" 'face 'shadow))
      (buffer-string))))

(tel-type hover-style (member echo popup))

(defun tuned-lean-doc--uses-popup (style graphic posframe)
  "Return non-nil when a note of STYLE is a child frame at its word.
GRAPHIC: the display is graphic.  POSFRAME: the package that draws it is
there."
  (declare (ftype (function ((member echo popup) boolean boolean) boolean)))
  (and (eq style 'popup) graphic posframe t))

(tel-declare tuned-lean-doc--uses-popup
  ((style hover-style) (graphic bool) (posframe bool)) bool)

(tel-theorem lean-doc-hover-echo-never-a-popup ((graphic bool) (posframe bool))
  :prop (not (tuned-lean-doc--uses-popup 'echo graphic posframe))
  :by ((unfold tuned-lean-doc--uses-popup) (simp)))

(tel-theorem lean-doc-hover-popup-needs-all
    ((style hover-style) (graphic bool) (posframe bool))
  :prop (implies (tuned-lean-doc--uses-popup style graphic posframe)
                 :then (and (equal style 'popup) graphic posframe))
  :by ((intro h) (unfold tuned-lean-doc--uses-popup :at h) (simp-all)))

(tel-theorem lean-doc-hover-popup-iff
    ((style hover-style) (graphic bool) (posframe bool))
  :prop (iff (tuned-lean-doc--uses-popup style graphic posframe)
             (and (equal style 'popup) graphic posframe))
  :by ((unfold tuned-lean-doc--uses-popup)
       (cases style (echo (simp)) (popup (simp)))))

(defun tuned-lean-doc--hover-positioned-p ()
  "Return non-nil when the note is a child frame at its word."
  (tuned-lean-doc--uses-popup
   tuned-lean-doc-hover-display
   (display-graphic-p)
   (and (eq tuned-lean-doc-hover-display 'popup)
        (require 'posframe nil t)
        t)))

(defun tuned-lean-doc--hover-echo-line (body)
  "Return BODY as one line that fits the echo area."
  (truncate-string-to-width
   (string-trim (replace-regexp-in-string "[ \t\n]+" " " body))
   (max 20 (1- (window-width (minibuffer-window))))
   nil nil "…"))

(defun tuned-lean-doc--hover-place (window buffer span)
  "Return where the word at SPAN of BUFFER is in WINDOW, or nil.
nil means a note about it may not show: the window is not the selected one
or shows something else, the cursor left the word, the frame lost the
focus, or the word is scrolled out of sight.  A note in the echo area has
no position, so only a child frame's place says where on the screen."
  (and (window-live-p window)
       (eq window (selected-window))
       (buffer-live-p buffer)
       (eq (window-buffer window) buffer)
       (with-current-buffer buffer
         (and (tuned-lean-doc--hover-ok)
              (<= (car span) (window-point window))
              (< (window-point window) (cdr span))
              (frame-focus-state (window-frame window))
              (if (tuned-lean-doc--hover-positioned-p)
                  (when-let* ((posn (posn-at-point (car span) window)))
                    (let ((edges (window-inside-pixel-edges window)))
                      (list window buffer (buffer-chars-modified-tick)
                            (nth 0 edges) (nth 1 edges) (posn-x-y posn))))
                (list window buffer (buffer-chars-modified-tick)))))))

(defun tuned-lean-doc--hover-place-now ()
  "Return the place of the word of the note that is shown, or nil."
  (and tuned-lean-doc--hover-anchor
       (apply #'tuned-lean-doc--hover-place tuned-lean-doc--hover-anchor)))

;; Emacs Lisp buffers show their own note with this popup (`tuned-elisp-doc').
(defvar-local tuned-lean-doc-hover-at-function #'tuned-lean-doc--hover-at
  "Function returning (SPAN TOKEN TEXT) for the word at point, or nil.")

(defvar-local tuned-lean-doc-hover-body-function #'tuned-lean-doc--hover-body
  "Function making the popup of a TOKEN and its TEXT.")

(defvar-local tuned-lean-doc-hover-echo t
  "Whether the echo area shows the note when there is no popup.")

(defun tuned-lean-doc--hover-show (token text)
  "Show the note of TOKEN, TEXT, at point."
  (let ((body (funcall tuned-lean-doc-hover-body-function token text)))
    (if (tuned-lean-doc--hover-positioned-p)
        (posframe-show tuned-lean-doc--hover-buffer
                       :string body
                       :position (point)
                       :poshandler #'posframe-poshandler-point-bottom-left-corner
                       :background-color (face-attribute 'tooltip :background nil t)
                       :foreground-color (face-attribute 'tooltip :foreground nil t)
                       :internal-border-width 6
                       :border-width 1
                       :border-color (face-attribute 'shadow :foreground nil t)
                       :accept-focus nil)
      (when tuned-lean-doc-hover-echo
        (let ((message-log-max nil))
          ;; One line: a note of many lines would grow the echo area over
          ;; the text.
          (setq tuned-lean-doc--hover-text
                (message "%s" (tuned-lean-doc--hover-echo-line body))))))))

(defvar tuned-lean-doc--hover-muted nil
  "The word whose note ESC put away, as `tuned-lean-doc--hover-anchor'.
Its note stays away while the cursor stays on it.")

(defun tuned-lean-doc--hover-mute (muted word)
  "Return (SHOW . MUTED) for the WORD under the cursor, given the one MUTED.
SHOW says whether its note may be shown.  A word put away stays so while the
cursor is on it, and any other word, or none, forgets it."
  (declare (ftype (function ((or null string) (or null string)) cons)))
  (cond ((not word) (cons nil nil))
        ((equal muted word) (cons nil muted))
        (t (cons t nil))))

(tel-declare tuned-lean-doc--hover-mute
  ((muted (or null string)) (word (or null string)))
  (cons bool (or null string)))

(tel-theorem lean-doc-hover-mute-hides ((word string))
  :prop (equal (car (tuned-lean-doc--hover-mute word word)) nil)
  :by ((unfold tuned-lean-doc--hover-mute) (simp)))

(tel-theorem lean-doc-hover-mute-forgets ((muted string) (word string))
  :prop (implies (not (equal muted word))
                 :then (equal (tuned-lean-doc--hover-mute muted word)
                              (cons t nil)))
  :by ((intro h) (unfold tuned-lean-doc--hover-mute) (simp-all)))

(tel-theorem lean-doc-hover-mute-nowhere ((muted (or null string)))
  :prop (equal (tuned-lean-doc--hover-mute muted nil)
               (cons nil nil))
  :by ((unfold tuned-lean-doc--hover-mute) (simp)))

(tel-theorem lean-doc-hover-mute-shows-only-a-word
    ((muted (or null string)) (word (or null string)))
  :prop (implies (equal (car (tuned-lean-doc--hover-mute muted word)) t)
                 :then (not (equal word nil)))
  :by ((intro h)
       (by-cases e (equal word nil)
         (t (subst e)
            (unfold tuned-lean-doc--hover-mute :at h)
            (simp :at h))
         (nil (exact e)))))

(defun tuned-lean-doc-hover-dismiss ()
  "Take the note away, and keep it away while the cursor stays on its word.
Return non-nil when there was a note."
  (interactive)
  (when (plist-get tuned-lean-doc--hover :shown)
    (setq tuned-lean-doc--hover-muted tuned-lean-doc--hover-anchor)
    (tuned-lean-doc--hover-leave)
    t))

(defun tuned-lean-doc--hover-hide ()
  "Take the note away."
  (when (fboundp 'posframe-hide)
    (posframe-hide tuned-lean-doc--hover-buffer))
  ;; The echo area is cleared only while it still shows the note.
  (when (and tuned-lean-doc--hover-text
             (equal (current-message) tuned-lean-doc--hover-text))
    (message nil))
  (setq tuned-lean-doc--hover-text nil))

(defun tuned-lean-doc--hover-watch (on)
  "Check the note before every redisplay when ON, else stop.
Whatever moves or changes the screen redisplays it: a scroll, a resize, a
split, another buffer, an edit or a larger font.  The hooks are on only
while a note shows."
  (if on
      (progn
        (add-hook 'pre-redisplay-functions #'tuned-lean-doc--hover-check)
        (add-hook 'window-scroll-functions #'tuned-lean-doc--hover-check)
        (add-function :after after-focus-change-function
                      #'tuned-lean-doc--hover-check))
    (remove-hook 'pre-redisplay-functions #'tuned-lean-doc--hover-check)
    (remove-hook 'window-scroll-functions #'tuned-lean-doc--hover-check)
    (remove-function after-focus-change-function
                     #'tuned-lean-doc--hover-check)))

(defun tuned-lean-doc--hover-dispatch (event)
  "Apply EVENT to the note, and do what the new state asks.
A note no longer shown is taken away; a new wait starts its timer."
  (let ((before tuned-lean-doc--hover))
    (setq tuned-lean-doc--hover (tuned-lean-doc--hover-step before event))
    (when (and (plist-get before :shown)
               (not (plist-get tuned-lean-doc--hover :shown)))
      (tuned-lean-doc--hover-watch nil)
      (tuned-lean-doc--hover-hide))
    (when (and (plist-get tuned-lean-doc--hover :pending)
               (not (eql (plist-get before :gen)
                         (plist-get tuned-lean-doc--hover :gen))))
      (when tuned-lean-doc--hover-timer
        (cancel-timer tuned-lean-doc--hover-timer))
      (setq tuned-lean-doc--hover-timer
            (run-with-idle-timer
             ;; A wait that begins while Emacs is idle counts from now.
             (time-add (or (current-idle-time) 0) tuned-lean-doc-hover-delay)
             nil #'tuned-lean-doc--hover-rest
             (plist-get tuned-lean-doc--hover :gen))))))

(defun tuned-lean-doc--hover-check (&rest _)
  "Take the note away when its word is no longer where it was."
  (when (plist-get tuned-lean-doc--hover :shown)
    (with-demoted-errors "tuned-lean-doc: %S"
      (tuned-lean-doc--hover-dispatch
       (list 'check (tuned-lean-doc--hover-place-now))))))

(defun tuned-lean-doc--hover-rest (gen)
  "The cursor rested in wait GEN."
  (let* ((window (selected-window))
         (buffer (window-buffer window)))
    (with-current-buffer buffer
      (let* ((found (and (bound-and-true-p tuned-lean-doc-hover-mode)
                         (tuned-lean-doc--hover-ok)
                         (ignore-errors
                           (funcall tuned-lean-doc-hover-at-function))))
             (muting (tuned-lean-doc--hover-mute
                      tuned-lean-doc--hover-muted
                      (and found (list window buffer (car found)))))
             (place (and found (car muting)
                         (tuned-lean-doc--hover-place
                          window buffer (car found)))))
        (setq tuned-lean-doc--hover-muted (cdr muting))
        (tuned-lean-doc--hover-dispatch (list 'rest gen place))
        (when (and place
                   (equal (plist-get tuned-lean-doc--hover :shown) place))
          (setq tuned-lean-doc--hover-anchor (list window buffer (car found)))
          (tuned-lean-doc--hover-show (nth 1 found) (nth 2 found))
          (tuned-lean-doc--hover-watch t))))))

(defun tuned-lean-doc--hover-command ()
  "After a command: keep the note where its word is, or wait for a rest."
  (tuned-lean-doc--hover-dispatch
   (list 'command (and (plist-get tuned-lean-doc--hover :shown)
                       (tuned-lean-doc--hover-place-now)))))

(defun tuned-lean-doc--hover-leave ()
  "Take the note away and wait for nothing."
  (when tuned-lean-doc--hover
    (tuned-lean-doc--hover-dispatch '(leave))))

;;;###autoload
(define-minor-mode tuned-lean-doc-hover-mode
  "Show a short note on what the cursor rests on in a Lean file.
On syntax, it is the first sentence of what `K' shows, from a
documentation table already written.  On the name of a definition of the
project, it is its signature and doc comment, read from the text.  Resting
the cursor never runs a program."
  :lighter nil
  (if tuned-lean-doc-hover-mode
      (progn
        (add-hook 'post-command-hook #'tuned-lean-doc--hover-command nil t)
        (add-hook 'kill-buffer-hook #'tuned-lean-doc--hover-leave nil t))
    (remove-hook 'post-command-hook #'tuned-lean-doc--hover-command t)
    (remove-hook 'kill-buffer-hook #'tuned-lean-doc--hover-leave t)
    (tuned-lean-doc--hover-leave)))

(with-eval-after-load 'evil
  (declare-function evil-define-key* "evil-core")
  (evil-define-key* 'motion tuned-lean-doc-mode-map
    (kbd "<escape>") #'quit-window))

(provide 'tuned-lean-doc)
;;; tuned-lean-doc.el ends here
