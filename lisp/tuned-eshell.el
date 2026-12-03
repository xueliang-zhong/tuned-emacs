;;; tuned-eshell.el --- Eshell with the zsh history and saner defaults -*- lexical-binding: t; -*-

;; Author: Xueliang Zhong
;; Version: 0.1.0
;; Package-Requires: ((emacs "30.1"))
;; Keywords: processes, terminals

;;; Commentary:

;; Eshell keeps its own history file, so commands typed in a terminal never
;; show up in Emacs and the other way round.  This file makes every eshell
;; buffer read the zsh history as well: M-p, the history search and
;; `consult-history' see the commands typed in zsh.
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
;; `consult-history'.  evil-collection already moves point to the prompt on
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
(declare-function consult-history "consult" (&optional history index bol))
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

(defun tuned-eshell-merge-history (session own zsh size)
  "Merge histories into a list of at most SIZE entries, oldest first.
SESSION, OWN and ZSH are lists, newest first, from newest to oldest
source.  Each entry is kept at its newest place only.  Return (LIST
. KEPT), KEPT being how many entries of SESSION are in LIST."
  (let ((seen (make-hash-table :test #'equal :size (* 2 size)))
        (count 0) (kept 0) result)
    (catch 'full
      (dolist (source (list session own zsh))
        (dolist (entry source)
          (when (>= count size) (throw 'full nil))
          (unless (gethash entry seen)
            (puthash entry t seen)
            (push entry result)
            (setq count (1+ count))
            (when (eq source session) (setq kept (1+ kept)))))))
    (cons result kept)))

(defun tuned-eshell--session-entries ()
  "Return this session's new history entries, newest first."
  (let (entries)
    (dotimes (i (min eshell-hist--new-items (ring-length eshell-history-ring)))
      (push (ring-ref eshell-history-ring i) entries))
    (nreverse entries)))

(defun tuned-eshell--rebuild-ring ()
  "Rebuild the buffer's history ring from zsh, eshell and this session."
  (pcase-let* ((size (max eshell-history-size 1))
               (`(,entries . ,kept)
                (tuned-eshell-merge-history (tuned-eshell--session-entries)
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
  (if (fboundp 'consult-history)
      (call-interactively #'consult-history)
    (call-interactively #'eshell-previous-matching-input)))

;;; The newline marker in the history list

;; Vertico shows a multi-line candidate on one line, with `↲' (U+21B2) where
;; each newline was.  Many programming fonts, JetBrains Mono among them, have
;; no `↲'.  The first time Emacs draws one, it searches every installed font
;; for a fallback: 468 ms on macOS here, inside the first C-r, every session.
;; After that the font is cached and C-r opens in 4 ms.  When the default
;; font lacks `↲', a marker it has is used instead, so no search happens.

(defvar vertico-multiline)

(defcustom tuned-eshell-newline-markers '("⏎" "↩" "¶")
  "Markers for a newline in Vertico, tried when the font has no `↲'.
The first one the default font has is used."
  :type '(repeat string)
  :group 'tuned-eshell)

(defvar tuned-eshell--marker-font nil
  "The font `tuned-eshell-fix-newline-marker' last checked.")

(defun tuned-eshell-newline-marker (has-char-p)
  "Return the newline marker to use, or nil to keep Vertico's.
HAS-CHAR-P is called with a character and says whether the default font
has it."
  (unless (funcall has-char-p ?↲)
    (seq-find (lambda (marker) (funcall has-char-p (string-to-char marker)))
              tuned-eshell-newline-markers)))

(defun tuned-eshell-fix-newline-marker ()
  "Use a newline marker in Vertico that the default font can draw.
Only while `vertico-multiline' starts with Vertico's own `↲' or a
marker set here; a marker the user chose is kept."
  (when (and (boundp 'vertico-multiline)
             (display-graphic-p)
             (member (substring-no-properties (car vertico-multiline))
                     (cons "↲" tuned-eshell-newline-markers)))
    (let ((font (face-attribute 'default :font)))
      (when (and (fontp font 'font-object)
                 (not (eq font tuned-eshell--marker-font)))
        (setq tuned-eshell--marker-font font)
        (let ((marker (or (tuned-eshell-newline-marker
                           (lambda (char) (font-has-char-p font char)))
                          "↲")))
          (setq vertico-multiline
                (cons (propertize marker 'face 'vertico-multiline)
                      (cdr vertico-multiline))))))))

(with-eval-after-load 'vertico
  ;; Early, before Vertico shows the first candidates of the minibuffer.
  (add-hook 'minibuffer-setup-hook #'tuned-eshell-fix-newline-marker -90))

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

(provide 'tuned-eshell)
;;; tuned-eshell.el ends here
