;;; tuned-eshell.el --- Eshell with the zsh history and saner defaults -*- lexical-binding: t; -*-

;; Author: Xueliang Zhong
;; Version: 0.1.0
;; Package-Requires: ((emacs "30.1"))
;; Keywords: processes, terminals

;;; Commentary:

;; Eshell keeps its own history file, so commands typed in a terminal never
;; show up in Emacs and the other way round.  This file makes every eshell
;; buffer read the zsh history as well: M-p, the history search and
;; `counsel-esh-history' see the commands typed in zsh.
;;
;; The zsh history is only read, never written.  Eshell's own commands still
;; go to eshell's history file, appended one session at a time
;; (`eshell-history-append'), so the zsh entries in the ring are never copied
;; into it.
;;
;; Reading the file:
;;
;;   - Both formats are understood: plain lines, and EXTENDED_HISTORY
;;     (`: <start>:<elapsed>;<command>'), which oh-my-zsh turns on.
;;   - A command over several lines is stored with a backslash before each
;;     newline; it is joined back into one entry.
;;   - zsh "metafies" some bytes of non-ASCII text (0x83, then the byte XOR
;;     0x20).  They are restored before the text is decoded as UTF-8, so
;;     Chinese and other non-ASCII commands read correctly.
;;   - Only the last `tuned-eshell-zsh-history-max-bytes' of the file are
;;     read, so a huge history costs bounded time.
;;   - After the first read, only the bytes zsh appended since are parsed.
;;     zsh with `share_history' (the oh-my-zsh default) writes each command
;;     at once, so a command typed in a terminal is in eshell after the next
;;     eshell command, or at once in C-r.  When zsh rewrites the file (it
;;     trims it to SAVEHIST from time to time), the change is noticed and the
;;     file is read again.
;;
;; The ring of each eshell buffer, oldest first: the zsh history, then the
;; buffer's eshell history file, then the commands of this session.  An entry
;; appears once, at its newest place.
;;
;; Also set here, each only while the user has not set it:
;;
;;   eshell-history-size              10000 (was 128)
;;   eshell-hist-ignoredups           t
;;   eshell-buffer-maximum-lines      10000, with `eshell-truncate-buffer'
;;                                    on the output, so a long output does
;;                                    not slow the buffer down forever
;;   eshell-scroll-to-bottom-on-input this
;;
;; C-r in Evil's insert and normal states searches the history with
;; `counsel-esh-history'.  evil-collection already moves point to the prompt on
;; insert, so nothing else is bound.

;;; Code:

(require 'ring)
(require 'seq)
(require 'subr-x)
(require 'evil nil t) ; optional: evil-define-key* below is a function

(defvar eshell-history-ring)
(defvar eshell-history-index)
(defvar eshell-history-size)
(defvar eshell-history-append)
(defvar eshell-hist--new-items)
(defvar eshell-mode-map)
(defvar eshell-output-filter-functions)
(declare-function eshell-truncate-buffer "esh-mode" ())
(declare-function eshell-previous-matching-input "em-hist" (regexp arg))

(defgroup tuned-eshell nil
  "Eshell with the zsh history."
  :group 'eshell
  :prefix "tuned-eshell-")

(defcustom tuned-eshell-zsh-history t
  "Whether eshell buffers read the zsh history."
  :type 'boolean
  :group 'tuned-eshell)

(defcustom tuned-eshell-zsh-history-file nil
  "The zsh history file.
Nil means $HISTFILE when Emacs sees it, else ~/.zsh_history.  A missing
file is not an error: eshell then has only its own history."
  :type '(choice (const :tag "$HISTFILE or ~/.zsh_history" nil) file)
  :group 'tuned-eshell)

(defcustom tuned-eshell-zsh-history-max-bytes (* 4 1024 1024)
  "The most bytes read from the end of the zsh history file."
  :type 'integer
  :group 'tuned-eshell)

;;; Reading the zsh history

(defvar tuned-eshell--zsh-entries nil
  "The zsh history read so far, newest first.")

(defvar tuned-eshell--zsh-generation 0
  "Incremented each time `tuned-eshell--zsh-entries' changes.")

(defvar tuned-eshell--zsh-state nil
  "Where the last read stopped: (FILE OFFSET CHECK).
OFFSET is the byte after the last complete entry read; CHECK is the bytes
just before it, compared on the next read to notice a rewritten file.")

(defconst tuned-eshell--check-bytes 64
  "How many bytes before the offset tell a grown file from a rewritten one.")

(defconst tuned-eshell--meta (unibyte-char-to-multibyte #x83)
  "zsh's Meta byte, as it reads in a buffer of raw bytes.")

(defun tuned-eshell-zsh-history-file ()
  "Return the zsh history file to read."
  (expand-file-name
   (or tuned-eshell-zsh-history-file
       (let ((env (getenv "HISTFILE")))
         (and env (not (string-empty-p env)) env))
       "~/.zsh_history")))

(defun tuned-eshell--read-bytes (file beg end)
  "Return bytes BEG to END of FILE as a raw-byte string."
  (with-temp-buffer
    (set-buffer-multibyte nil)
    (let ((coding-system-for-read 'no-conversion))
      (insert-file-contents-literally file nil beg end))
    (buffer-string)))

(defun tuned-eshell--entry-end-p ()
  "Whether the newline before point ends an entry.
A newline after a backslash is part of a command over several lines."
  (not (eq (char-before (1- (point))) ?\\)))

(defun tuned-eshell--complete-end ()
  "Return the position after the last complete entry in the buffer.
The last entry is incomplete while zsh is still writing it."
  (save-excursion
    (goto-char (point-max))
    (let (end)
      (while (and (not end) (search-backward "\n" nil t))
        (forward-char 1)
        (if (tuned-eshell--entry-end-p)
            (setq end (point))
          (forward-char -1)))
      (or end (point-min)))))

(defun tuned-eshell--unmetafy ()
  "Restore the bytes zsh metafied in the buffer of raw bytes."
  (goto-char (point-min))
  (while (search-forward (string tuned-eshell--meta) nil t)
    (delete-char -1)
    (unless (eobp)
      (let ((byte (logxor (multibyte-char-to-unibyte (char-after)) #x20)))
        (delete-char 1)
        (insert (unibyte-char-to-multibyte byte))))))

(defun tuned-eshell--trim-right (entry)
  "Return ENTRY without the newlines, carriage returns and spaces at its end.
A history file written on Windows ends each line with CR LF, so the CR is
trimmed as well as a paste's newline."
  (if (string-match "[ \t\r\n]+\\'" entry)
      (substring entry 0 (match-beginning 0))
    entry))

(defun tuned-eshell--parse-entries ()
  "Return the entries of the decoded buffer, oldest first.
The buffer is edited in place: a newline inside a command becomes a NUL
for the split and a newline again in the entry.  Done line by line in
Lisp, the parse took 40 ms for 10000 entries; this takes a few."
  (goto-char (point-min))
  (while (search-forward "\\\n" nil t)
    (replace-match "\0" t t))
  (let (entries)
    (dolist (line (split-string (buffer-substring-no-properties
                                 (point-min) (point-max))
                                "\n" t))
      (when (string-match "\\`: [0-9]+:[0-9]+;" line)
        (setq line (substring line (match-end 0))))
      (when (string-search "\0" line)
        (setq line (subst-char-in-string ?\0 ?\n line t)))
      (setq line (tuned-eshell--trim-right line))
      (unless (string-empty-p line)
        (push line entries)))
    (nreverse entries)))

(defun tuned-eshell-zsh-parse (bytes &optional partial-start)
  "Parse BYTES, a raw-byte string from a zsh history file.
Return (ENTRIES . CONSUMED): the complete entries, oldest first, and how
many bytes they used.  An incomplete last entry is left for the next read.
With PARTIAL-START, BYTES start in the middle of the file, and the text
before the first entry boundary is skipped."
  (with-temp-buffer
    (set-buffer-multibyte t)
    (insert (string-to-multibyte bytes))
    (let ((end (tuned-eshell--complete-end))
          (start (point-min)))
      (when partial-start
        (goto-char (point-min))
        (while (and (= start (point-min)) (search-forward "\n" end t))
          (when (tuned-eshell--entry-end-p)
            (setq start (point)))))
      (if (<= end start)
          (cons nil (if partial-start (1- start) 0))
        (narrow-to-region start end)
        (tuned-eshell--unmetafy)
        (decode-coding-region (point-min) (point-max) 'utf-8-unix)
        (cons (tuned-eshell--parse-entries) (1- end))))))

(defun tuned-eshell--forget-zsh ()
  "Drop the zsh history read so far."
  (when (or tuned-eshell--zsh-entries tuned-eshell--zsh-state)
    (setq tuned-eshell--zsh-entries nil
          tuned-eshell--zsh-state nil
          tuned-eshell--zsh-generation (1+ tuned-eshell--zsh-generation))))

(defun tuned-eshell--check-at (file offset)
  "Return the bytes of FILE just before OFFSET."
  (tuned-eshell--read-bytes
   file (max 0 (- offset tuned-eshell--check-bytes)) offset))

(defun tuned-eshell-zsh-history-refresh ()
  "Read what is new in the zsh history file.
Cheap when nothing changed: one `file-attributes' call.  Returns non-nil
when the entries changed."
  (let* ((default-directory (expand-file-name "~/"))
         (file (tuned-eshell-zsh-history-file))
         (size (file-attribute-size (file-attributes file)))
         (generation tuned-eshell--zsh-generation))
    (if (not (and size (file-readable-p file)))
        (tuned-eshell--forget-zsh)
      (pcase-let ((`(,old-file ,offset ,check) tuned-eshell--zsh-state))
        (cond
         ;; Nothing new.
         ((and (equal old-file file) (= size offset)))
         ;; zsh appended to the file we read: parse only the new bytes.
         ((and (equal old-file file) (> size offset)
               (equal check (tuned-eshell--check-at file offset)))
          (pcase-let ((`(,entries . ,used)
                       (tuned-eshell-zsh-parse
                        (tuned-eshell--read-bytes file offset size))))
            (when (> used 0)
              (dolist (entry entries)
                (push entry tuned-eshell--zsh-entries))
              (setq tuned-eshell--zsh-entries
                    (ntake (max eshell-history-size 1)
                           tuned-eshell--zsh-entries))
              (let ((new-offset (+ offset used)))
                (setq tuned-eshell--zsh-state
                      (list file new-offset
                            (tuned-eshell--check-at file new-offset))))
              (when entries
                (setq tuned-eshell--zsh-generation (1+ tuned-eshell--zsh-generation))))))
         ;; First read, another file, or a rewritten file: read it all.
         (t
          (let* ((start (max 0 (- size tuned-eshell-zsh-history-max-bytes)))
                 (parsed (tuned-eshell-zsh-parse
                          (tuned-eshell--read-bytes file start size)
                          (> start 0)))
                 (new-offset (+ start (cdr parsed))))
            (setq tuned-eshell--zsh-entries
                  (ntake (max eshell-history-size 1)
                         (nreverse (car parsed)))
                  tuned-eshell--zsh-state
                  (list file new-offset
                        (tuned-eshell--check-at file new-offset))
                  tuned-eshell--zsh-generation
                  (1+ tuned-eshell--zsh-generation)))))))
    (/= generation tuned-eshell--zsh-generation)))

;;; Merging it into an eshell buffer

(defvar-local tuned-eshell--own-history nil
  "The buffer's eshell history as read at start, newest first.")

(defvar-local tuned-eshell--merged-generation nil
  "The `tuned-eshell--zsh-generation' merged into this buffer's ring.")

(defvar tuned-eshell--zsh-unique nil
  "The last ZSH list given to `tuned-eshell--unique-zsh', as (ZSH . UNIQUE).
Every new eshell buffer merges the same zsh list, which is the costly part.")

(defun tuned-eshell--unique-zsh (zsh)
  "Return ZSH with each entry once, at its newest place, cached per list."
  (if (and tuned-eshell--zsh-unique
           (eq (car tuned-eshell--zsh-unique) zsh))
      (cdr tuned-eshell--zsh-unique)
    (let ((seen (make-hash-table :test #'equal))
          unique)
      (dolist (entry zsh)
        (unless (gethash entry seen)
          (puthash entry t seen)
          (push entry unique)))
      (setq unique (nreverse unique))
      (setq tuned-eshell--zsh-unique (cons zsh unique))
      unique)))

(defun tuned-eshell-merge-history (session own zsh size)
  "Merge histories into a list of at most SIZE entries, oldest first.
SESSION, OWN and ZSH are lists, newest first, from newest to oldest
source.  Each entry is kept at its newest place only.  Return (LIST
. KEPT), KEPT being how many entries of SESSION are in LIST."
  (let ((seen (make-hash-table :test #'equal))
        (count 0) (kept 0) result)
    (catch 'full
      ;; SESSION and OWN are small: their duplicates are checked one by one.
      (dolist (source (list session own))
        (dolist (entry source)
          (when (>= count size) (throw 'full nil))
          (unless (gethash entry seen)
            (puthash entry t seen)
            (push entry result)
            (setq count (1+ count))
            (when (eq source session) (setq kept (1+ kept))))))
      ;; ZSH is large and the same from one buffer to the next: it is
      ;; de-duplicated once (`tuned-eshell--unique-zsh'), so only its entries
      ;; that the session or eshell's file already gave are skipped here.
      (dolist (entry (tuned-eshell--unique-zsh zsh))
        (when (>= count size) (throw 'full nil))
        (unless (gethash entry seen)
          (push entry result)
          (setq count (1+ count)))))
    (cons result kept)))

(defun tuned-eshell--session-entries ()
  "Return this session's new history entries, newest first."
  (let (entries)
    (dotimes (i (min eshell-hist--new-items (ring-length eshell-history-ring)))
      (push (ring-ref eshell-history-ring i) entries))
    (nreverse entries)))

(defvar tuned-eshell--merge-cache nil
  "The last merge, as (ZSH SESSION OWN SIZE . RESULT).
A new eshell buffer merges the same zsh and eshell histories, with no session
entries yet, so its merge is the last one, reused.")

(defun tuned-eshell--merge-cached (session own zsh size)
  "`tuned-eshell-merge-history', reusing the last result for the same inputs."
  (let ((last tuned-eshell--merge-cache))
    (if (and last
             (eq (nth 0 last) zsh)
             (equal (nth 1 last) session)
             (equal (nth 2 last) own)
             (eql (nth 3 last) size))
        (nth 4 last)
      (let ((result (tuned-eshell-merge-history session own zsh size)))
        (setq tuned-eshell--merge-cache (list zsh session own size result))
        result))))

(defun tuned-eshell--rebuild-ring ()
  "Rebuild the buffer's history ring from zsh, eshell and this session."
  (pcase-let* ((size (max eshell-history-size 1))
               (`(,entries . ,kept)
                (tuned-eshell--merge-cached (tuned-eshell--session-entries)
                                            tuned-eshell--own-history
                                            tuned-eshell--zsh-entries
                                            size))
               (ring (make-ring size)))
    (dolist (entry entries)
      (ring-insert ring entry))
    (setq eshell-history-ring ring
          eshell-history-index nil
          eshell-hist--new-items kept
          tuned-eshell--merged-generation tuned-eshell--zsh-generation)))

(defun tuned-eshell-sync-history ()
  "Bring the zsh history into this eshell buffer's ring if it changed."
  (when (and tuned-eshell-zsh-history
             (derived-mode-p 'eshell-mode)
             (ring-p eshell-history-ring))
    (tuned-eshell-zsh-history-refresh)
    (unless (eql tuned-eshell--merged-generation tuned-eshell--zsh-generation)
      (tuned-eshell--rebuild-ring))))

(defun tuned-eshell--setup ()
  "Set up an eshell buffer: its own history first, then zsh's."
  (when (and tuned-eshell-zsh-history (ring-p eshell-history-ring))
    ;; Only this session's commands may reach eshell's history file: the
    ;; ring now holds zsh's too.
    (setq-local eshell-history-append t)
    ;; Eshell's file keeps a pasted trailing newline; it would come back at
    ;; the prompt with the entry, and shows as a multi-line candidate.
    (setq tuned-eshell--own-history
          (delete "" (mapcar #'tuned-eshell--trim-right
                             (ring-elements eshell-history-ring))))
    (tuned-eshell-sync-history)
    (add-hook 'eshell-post-command-hook #'tuned-eshell-sync-history nil t)))

;;; Searching the history

(defun tuned-eshell-history-search ()
  "Search the eshell history, zsh's included, and insert the choice."
  (interactive)
  (tuned-eshell-sync-history)
  (if (fboundp 'counsel-esh-history)
      (call-interactively #'counsel-esh-history)
    (call-interactively #'eshell-previous-matching-input)))

;;; Defaults

(defun tuned-eshell--default (symbol value standard)
  "Set SYMBOL to VALUE while it is unset or still STANDARD."
  (when (or (not (boundp symbol)) (equal (default-value symbol) standard))
    (set-default symbol value)))

(tuned-eshell--default 'eshell-history-size 10000 128)
(tuned-eshell--default 'eshell-hist-ignoredups t nil)
(tuned-eshell--default 'eshell-buffer-maximum-lines 10000 1024)
(tuned-eshell--default 'eshell-scroll-to-bottom-on-input 'this nil)

(with-eval-after-load 'esh-mode
  (add-hook 'eshell-output-filter-functions #'eshell-truncate-buffer 'append)
  (when (fboundp 'evil-define-key*)
    (evil-define-key* '(insert normal) eshell-mode-map
      (kbd "C-r") #'tuned-eshell-history-search)))

(add-hook 'eshell-mode-hook #'tuned-eshell--setup)

;;; The shell as a tool of the side panel

(declare-function tuned-panel-pin "tuned-panel" (buffer role label))
(declare-function tuned-panel-show "tuned-panel" (buffer &optional select))
(declare-function tuned-panel--role "tuned-panel" (buffer))
(declare-function tuned-panel--buffers "tuned-panel" (&optional side))
(defvar tuned-panel-mode)

;;;###autoload
(defun tuned-eshell-warm-up ()
  "Do the one-time work of the first eshell now, so a user's call is quick.
Loads eshell's modules, the same work `eshell-mode' does at its first use,
and reads the zsh history, which costs about 35 ms on a large file.  Both
are reads and loads only: no buffer, no process.  Run by the idle preloader."
  (require 'eshell)
  (eshell-load-modules eshell-modules-list)
  (when tuned-eshell-zsh-history
    (ignore-errors (tuned-eshell-zsh-history-refresh))
    ;; The de-duplicated zsh list is the same for every buffer: build it now.
    (tuned-eshell--unique-zsh tuned-eshell--zsh-entries))
  t)

(defun tuned-eshell ()
  "Show a shell in the current buffer's folder as a tab of the side panel.
With `tuned-panel-mode' on, a panel shell already in that folder is shown
again; otherwise a new shell is made there, as its own tab, named after the
folder.  Without the panel, this is `eshell', and the stock `eshell' is
unchanged."
  (interactive)
  (if (not (bound-and-true-p tuned-panel-mode))
      (eshell)
    (let* ((folder (tuned-eshell--folder default-directory))
           (existing (seq-find
                      (lambda (buffer)
                        (and (eq (tuned-panel--role buffer) 'eshell)
                             (equal (tuned-eshell--folder
                                     (buffer-local-value 'default-directory buffer))
                                    folder)))
                      (tuned-panel--buffers))))
      (if existing
          (tuned-panel-show existing t)
        ;; `(eshell t)' makes a new buffer; keep the windows as they are.
        (let ((buffer (save-window-excursion
                        (eshell t)
                        (current-buffer))))
          ;; No label: the tab names the shell after its folder, as the Dired tab does.
          (tuned-panel-pin buffer 'eshell nil)
          (tuned-panel-show buffer t))))))

(defun tuned-eshell--folder (directory)
  "Return DIRECTORY as an absolute folder name, with its trailing slash."
  (file-name-as-directory (expand-file-name directory)))

(provide 'tuned-eshell)
;;; tuned-eshell.el ends here
