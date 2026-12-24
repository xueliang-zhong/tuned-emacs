;;; tuned-async-evaluate.el --- Evaluate forms in a child Emacs -*- lexical-binding: t; -*-

;; Author: Xueliang Zhong
;; Version: 0.1.0
;; Package-Requires: ((emacs "30.1") (tuned-async "0.1.0"))
;; Keywords: processes, compile

;;; Commentary:
;; A task is a child Emacs in batch mode.  The form is not put on the
;; command line: it travels over standard input as one ASCII line, so
;; there is no shell quoting and no command-line length limit.  The child
;; answers with one line per request:
;;
;;   TUNED-ASYNC-RESULT <NONCE> <ID> (:ok VALUE)
;;   TUNED-ASYNC-RESULT <NONCE> <ID> (:error MESSAGE)
;;
;; NONCE is random for each child and is passed on its command line, so
;; output that merely prints a marker cannot forge a result.
;;
;; `tuned-async-evaluate' sends one request and closes the input.
;; `tuned-async-child-command' builds the command line every child Emacs of
;; this config uses; native compilation (tuned-native-compile.el) is
;; `(native-compile FILE)' sent to a fresh child.
;;
;; With `tuned-async-evaluate-fast-program' set, a form that uses only
;; functions on a list may run in that program instead of Emacs: lemacs/
;; interprets such forms and starts in a fraction of the instructions.  Off
;; by default.  A request with a profile or a load-path always gets Emacs.
;;
;; The output buffer is *async-buffer <pid>*, kept after the task ends.
;; Only the ten most recent such buffers are kept; older finished ones
;; are deleted, never a buffer whose child still runs.

;;; Code:

(require 'cl-lib)
(require 'seq)
(require 'tuned-async)

(defvar read-eval)                      ; a special variable of the reader

(defvar tuned-async-evaluate-program nil
  "The Emacs to run for each request.  Nil means this binary.")

(defconst tuned-async-evaluate-result-marker "TUNED-ASYNC-RESULT "
  "What the child prints before a result.")

(defconst tuned-async-evaluate--max-result-bytes (* 8 1024 1024)
  "Longest result line, in bytes, that the parent will read.")

(defcustom tuned-async-evaluate-buffer-limit 10
  "Number of *async-buffer* buffers to keep.
Starting a new evaluate or worker deletes the oldest buffers that have
finished until this many remain.  A buffer whose process still runs is
never deleted."
  :type 'natnum
  :group 'processes)

(defun tuned-async-evaluate--make-nonce ()
  "Return a random marker component for one child Emacs.
A form that prints a result line cannot know it unless it looks at the
command line, so output that merely mentions the marker is ignored."
  (format "%08x%08x"
          (random 4294967296)
          (random 4294967296)))

(defun tuned-async-evaluate--bootstrap (nonce)
  "Return the Elisp a child with NONCE evaluates to serve requests."
  (let ((marker (concat tuned-async-evaluate-result-marker nonce " ")))
    (prin1-to-string
     `(let ((print-escape-newlines t)
            (print-escape-multibyte t)
            (print-escape-nonascii t)
            (print-length nil)
            (print-level nil)
            (marker ,marker))
        (condition-case nil
            (while t
              (let* ((line (read-from-minibuffer ""))
                     (request (read line))
                     (id (car request))
                     (form (cdr request)))
                (let ((result
                       (condition-case err
                           (list :ok (eval form t))
                         (error (list :error (error-message-string err))))))
                  (terpri)
                  (princ marker)
                  (prin1 id)
                  (princ " ")
                  (prin1 result)
                  (terpri)
                  (when (fboundp 'flush-standard-output)
                    (flush-standard-output)))))
          (end-of-file nil))))))

(defvar-local tuned-async-evaluate--sequence nil
  "Creation order of an *async-buffer*, oldest first.")

(defvar tuned-async-evaluate--sequence-counter 0
  "Number assigned to the next *async-buffer*.")

;;; ============================================================
;;; Which program evaluates a form
;;; ============================================================

(defcustom tuned-async-evaluate-fast-program nil
  "A program that evaluates simple forms in place of a child Emacs, or nil.
It is the lemacs of this repository, lemacs/.lake/build/bin/lemacs.  It gets
a form only when every function and special variable in it is one of
`tuned-async-evaluate--fast-names'; Emacs gets all others."
  :type '(choice (const :tag "Always Emacs" nil) (file :must-match t))
  :group 'processes)

(defconst tuned-async-evaluate--fast-budget 20000
  "Parts of a form that are looked at before Emacs is chosen for it.")

(defconst tuned-async-evaluate--fast-names
  '(;; Control
    quote function lambda progn prog1 prog2 if cond and or when unless while
    let let* setq dolist dotimes catch throw condition-case unwind-protect
    error signal ignore-errors identity ignore funcall apply not
    ;; Predicates
    null eq eql equal consp atom listp symbolp stringp integerp floatp numberp
    vectorp zerop natnump
    ;; Numbers
    + - * / % mod 1+ 1- = /= < > <= >= max min abs floor ceiling round truncate
    float sqrt logand logior logxor lognot ash number-to-string
    string-to-number
    ;; Lists and vectors
    cons car cdr caar cadr cdar cddr nth nthcdr last butlast list append
    reverse nreverse nconc length push pop setcar setcdr memq member assq assoc
    rassq rassoc alist-get plist-get delq delete remove remq delete-dups take
    number-sequence make-list copy-sequence mapcar mapc mapconcat mapcan sort
    vector vconcat make-vector aref aset elt
    seq-filter seq-remove seq-reduce seq-find seq-some seq-every-p seq-uniq
    ;; Strings
    concat substring format string= string< string-equal string-lessp
    string-prefix-p string-suffix-p string-search string-replace string-join
    string-trim split-string string-empty-p string-match string-match-p
    match-string match-beginning match-end regexp-quote
    replace-regexp-in-string upcase downcase
    ;; Hash tables
    make-hash-table gethash puthash remhash clrhash maphash hash-table-count
    ;; Buffers
    with-temp-buffer insert point point-min point-max goto-char forward-line
    forward-char bobp eobp bolp eolp buffer-string buffer-substring
    re-search-forward search-forward looking-at replace-match delete-region)
  "Functions and variables a form for the fast program may use.
Each does the same there as in a bare Emacs, on ASCII text; the tests compare
them.  None reads or writes anything outside the child.  A form may also
define functions of its own with `defun'.

Two things differ still: the wording of some errors, such as the one for a
wrong number of arguments, and the depth of recursion, which Emacs limits
with `max-lisp-eval-depth' where the fast program goes on.")

(defconst tuned-async-evaluate--fast-reserved
  (concat "\\`\\(?:%\\|ansi-\\|benchmark-\\|cl-\\|easy-mmode-\\|eieio-"
          "\\|ert-\\|face-remap-\\|gc-\\|gv-\\|hash-table-\\|json-\\|map-"
          "\\|object-\\|perf-trace-\\|should\\|skip-\\|slot-\\|string-\\|thread-\\|windmove-\\|with-"
          "\\|\\(?:\\(?:child-of-\\|same-\\)?class-p\\|clone\\|destructor\\|dired-mode-map"
          "\\|find-class\\|initialize-instance\\|o\\(?:ref\\|set\\)\\(?:-default\\)?"
          "\\|set-slot-value\\|shared-initialize\\|warning-minimum-level\\)\\'\\)")
  "Matches the names that the fast program has and a bare Emacs may not.
Such a name would mean something there and nothing here.")

(defun tuned-async-evaluate--new-name-p (symbol)
  "Return non-nil when SYMBOL means nothing yet, here or in the fast program.
It is then a local variable, a tag, or a function the form itself defines."
  (let ((name (symbol-name symbol))
        (case-fold-search nil))
    (and (eq symbol (intern-soft name))
         (not (or (memq symbol '(nil t))
                  (keywordp symbol)
                  (memq symbol tuned-async-evaluate--fast-names)
                  (fboundp symbol)
                  (boundp symbol)
                  (special-variable-p symbol)
                  (string-match-p tuned-async-evaluate--fast-reserved name))))))

(defun tuned-async-evaluate--symbol-ok-p (symbol)
  "Return non-nil when the fast program may see SYMBOL anywhere in a form."
  (or (tuned-async-evaluate--new-name-p symbol)
      (memq symbol '(nil t))
      (keywordp symbol)
      (memq symbol tuned-async-evaluate--fast-names)))

(defun tuned-async-evaluate--fits-p (form)
  "Return non-nil when FORM has only parts the fast program may see.
All symbols count, wherever they stand, because a quoted name can be called
too.  `defun' may stand only before a new name: a definition of `car', say,
would change what the list promises about `car'.  The budget ends the search
in a circular FORM."
  (let ((stack (list form))
        (budget tuned-async-evaluate--fast-budget)
        (ok t))
    (while (and ok stack)
      (let ((part (pop stack)))
        (setq budget (1- budget)
              ok (and (>= budget 0)
                      (cond
                       ((symbolp part)
                        (tuned-async-evaluate--symbol-ok-p part))
                       ((eq (car-safe part) 'defun)
                        (let ((definition (cdr part)))
                          (and (consp definition)
                               (symbolp (car definition))
                               (tuned-async-evaluate--new-name-p
                                (car definition))
                               (progn (push (cdr definition) stack) t))))
                       ((consp part)
                        (push (cdr part) stack)
                        (push (car part) stack)
                        t)
                       ((vectorp part)
                        (setq stack (append part stack))
                        t)
                       ((stringp part)
                        (and (string-match-p "\\`[[:ascii:]]*\\'" part)
                             (equal-including-properties
                              part (substring-no-properties part))))
                       (t (numberp part)))))))
    ok))

(defun tuned-async-evaluate--choose-program (form init-directory directories)
  "Return the fast program when it may evaluate FORM, or nil for Emacs.
INIT-DIRECTORY and DIRECTORIES, for its load-path, are those of the request."
  (and tuned-async-evaluate-fast-program
       (not init-directory)
       (not directories)
       (let ((program (expand-file-name tuned-async-evaluate-fast-program)))
         (and (file-regular-p program)
              (file-executable-p program)
              (tuned-async-evaluate--fits-p form)
              program))))

;;; ============================================================
;;; Starting children and pruning their buffers
;;; ============================================================

(defun tuned-async-child-command (&rest args)
  "Return the command line of a child Emacs.
ARGS is a plist:

  :program         the Emacs binary, default `tuned-async-evaluate-program'
                   and then this Emacs
  :init-directory  a profile folder; the child starts from it as a normal
                   start does, loading early-init.el and init.el.  Without
                   it the child is bare (`-Q').
  :before-init     arguments inserted before init.el (profile children only),
                   such as settings that must apply while init runs
  :after-init      arguments appended after the init files
  :form            a Lisp form string evaluated after the init files

Every child Emacs of this config is built here, so the command line and the
order of its parts exist once."
  (let* ((program (or (plist-get args :program)
                      tuned-async-evaluate-program
                      (expand-file-name invocation-name invocation-directory)))
         (init-directory (plist-get args :init-directory))
         (form (plist-get args :form))
         (tail (append (plist-get args :after-init)
                       (and form (list "--eval" form)))))
    (if init-directory
        ;; Batch Emacs does not load the init files by itself, so they are
        ;; loaded here in the order a normal start uses.
        (let ((dir (directory-file-name (expand-file-name init-directory))))
          (append (list program "--batch"
                        "--init-directory" dir
                        "-l" (expand-file-name "early-init.el" dir)
                        "--eval" "(run-hooks (quote before-init-hook))")
                  (plist-get args :before-init)
                  (list "-l" (expand-file-name "init.el" dir))
                  tail))
      ;; A bare child would compile on the fly; see `tuned-early'.
      (append (list program "-Q" "--batch"
                    "--eval" "(setq native-comp-jit-compilation nil native-comp-enable-subr-trampolines nil)")
              tail))))

(defun tuned-async-evaluate--command (nonce &optional init-directory program)
  "The command line of a child with NONCE that serves requests on stdin.
Without INIT-DIRECTORY the child is bare (`-Q').  With it, the child starts
the way this Emacs does, with that profile's init, and then serves: the
profile's startup code needs the state a normal start sets up, which a bare
`-Q' load does not have.  PROGRAM, when given, takes the place of Emacs."
  (tuned-async-child-command
   :program program
   :init-directory init-directory
   :form (tuned-async-evaluate--bootstrap nonce)))

(defun tuned-async-evaluate--async-buffer-p (buffer)
  "Return non-nil when BUFFER is an *async-buffer <pid>*."
  (and (buffer-live-p buffer)
       (string-match-p "\\`\\*async-buffer [0-9]+\\*\\'" (buffer-name buffer))))

(defun tuned-async-evaluate--buffer-finished-p (buffer)
  "Return non-nil when BUFFER's child has run its end flow.
A dead process whose sentinel has not run may still have output in the
pipe, so its buffer is not deleted yet."
  (let ((process (get-buffer-process buffer)))
    (or (null process)
        (and (not (process-live-p process))
             (process-get process 'tuned-async-finished)))))

(defun tuned-async-evaluate--prune-buffers ()
  "Delete the oldest finished *async-buffer* buffers above the limit."
  (let* ((limit (max 1 tuned-async-evaluate-buffer-limit))
         (buffers (seq-filter #'tuned-async-evaluate--async-buffer-p
                              (buffer-list)))
         (count (length buffers))
         (finished (seq-filter #'tuned-async-evaluate--buffer-finished-p
                               buffers)))
    (dolist (buffer (sort finished
                          (lambda (one other)
                            (< (or (buffer-local-value
                                    'tuned-async-evaluate--sequence one)
                                   0)
                               (or (buffer-local-value
                                    'tuned-async-evaluate--sequence other)
                                   0)))))
      (when (>= count limit)
        (kill-buffer buffer)
        (setq count (1- count))))))

(defun tuned-async-evaluate--mark-buffer (proc)
  "Give PROC's output buffer its place in the pruning order."
  (let ((buffer (process-buffer proc)))
    (when (buffer-live-p buffer)
      (with-current-buffer buffer
        (setq tuned-async-evaluate--sequence
              (setq tuned-async-evaluate--sequence-counter
                    (1+ tuned-async-evaluate--sequence-counter)))))))

;;; ============================================================
;;; Requests and results
;;; ============================================================

(defun tuned-async-evaluate--request-string (id form)
  "Return one ASCII line holding ID and FORM."
  (let ((print-escape-newlines t)
        (print-escape-multibyte t)
        (print-escape-nonascii t)
        (print-length nil)
        (print-level nil))
    (concat (prin1-to-string (cons id form)) "\n")))

(defun tuned-async-evaluate--with-load-path (proc form)
  "Wrap FORM in PROC's :load-path, when it has one."
  (let ((directories (process-get proc 'tuned-async-evaluate-load-path)))
    (if directories
        `(let ((load-path (append ',directories load-path))) ,form)
      form)))

(defun tuned-async-evaluate--request (proc id form)
  "Send FORM to PROC under ID."
  (tuned-async-send proc
                 (tuned-async-evaluate--request-string
                  id (tuned-async-evaluate--with-load-path proc form))))

(defun tuned-async-evaluate--register (proc id callback)
  "Call CALLBACK with PROC when ID's result arrives."
  (process-put proc 'tuned-async-evaluate-requests
               (cons (cons id callback)
                     (process-get proc 'tuned-async-evaluate-requests))))

(defun tuned-async-evaluate--deliver (proc id result)
  "Store RESULT for ID on PROC and call its callback once."
  (process-put proc 'tuned-async-evaluate-last-result result)
  (unless (assoc id (process-get proc 'tuned-async-evaluate-results))
    (process-put proc 'tuned-async-evaluate-results
                 (cons (cons id result)
                       (process-get proc 'tuned-async-evaluate-results))))
  (let ((entry (assoc id (process-get proc 'tuned-async-evaluate-requests))))
    (when entry
      (process-put proc 'tuned-async-evaluate-requests
                   (assq-delete-all
                    id (process-get proc 'tuned-async-evaluate-requests)))
      (condition-case err
          (funcall (cdr entry) proc)
        (error
         (message "tuned-async-evaluate: callback for %s failed: %s"
                  id (error-message-string err)))))))

(defun tuned-async-evaluate-result (proc &optional id)
  "Return PROC's result: (:ok VALUE) or (:error MESSAGE).
With ID, return that request's result.  Without it, return the result
delivered last, which is the one a worker callback is handling."
  (if id
      (cdr (assq id (process-get proc 'tuned-async-evaluate-results)))
    (process-get proc 'tuned-async-evaluate-last-result)))

(defun tuned-async-evaluate--marker (proc)
  "Return the result-marker prefix for PROC, including its nonce."
  (concat tuned-async-evaluate-result-marker
          (or (process-get proc 'tuned-async-evaluate-nonce) "")
          " "))

(defun tuned-async-evaluate--line-id (proc line)
  "Return the request id at the start of PROC's result LINE, or nil."
  (let* ((marker (tuned-async-evaluate--marker proc))
         (rest (substring line (length marker)))
         (space (string-match " " rest)))
    (when space
      (let ((read-eval nil))
        (let ((id (ignore-errors (read (substring rest 0 space)))))
          (and (integerp id) id))))))

(defun tuned-async-evaluate--queue-result (proc id result)
  "Hold RESULT for ID until the current output chunk has been parsed.
The last marker line for an id wins, so output printed before the real
result cannot replace it.  An evaluate child answers one request and
exits, so its result is held until the child has gone; a worker delivers
on the next turn, because its requests keep coming."
  (let ((pending (process-get proc 'tuned-async-evaluate-pending-results)))
    (setf (alist-get id pending) result)
    (process-put proc 'tuned-async-evaluate-pending-results pending)
    (unless (or (process-get proc 'tuned-async-evaluate-defer)
                (timerp (process-get proc 'tuned-async-evaluate-delivery-timer)))
      (process-put
       proc 'tuned-async-evaluate-delivery-timer
       (run-at-time
        0 nil
        (lambda ()
          (tuned-async-evaluate--flush-pending proc)))))))

(defun tuned-async-evaluate--flush-pending (proc)
  "Deliver the results held for PROC, oldest first."
  (let ((timer (process-get proc 'tuned-async-evaluate-delivery-timer)))
    (when (timerp timer) (cancel-timer timer)))
  (process-put proc 'tuned-async-evaluate-delivery-timer nil)
  (let ((pending (nreverse
                  (process-get proc 'tuned-async-evaluate-pending-results))))
    (process-put proc 'tuned-async-evaluate-pending-results nil)
    (dolist (entry pending)
      (tuned-async-evaluate--deliver proc (car entry) (cdr entry)))))

(defun tuned-async-evaluate--handle-line (proc line)
  "Parse LINE from PROC and hold any result it carries."
  (when (string-prefix-p (tuned-async-evaluate--marker proc) line)
    (cond
     ((> (string-bytes line) tuned-async-evaluate--max-result-bytes)
      (when-let* ((id (tuned-async-evaluate--line-id proc line)))
        (tuned-async-evaluate--queue-result
         proc id
         (list :error
               (format "result line too long (%d bytes)"
                       (string-bytes line))))))
     (t
      (let* ((marker (tuned-async-evaluate--marker proc))
             (rest (substring line (length marker)))
             (space (string-match " " rest)))
        (when space
          (let* ((read-eval nil)
                 (id (ignore-errors
                       (read (substring rest 0 space))))
                 (text (substring rest (1+ space))))
            (when (integerp id)
              (let ((result
                     (condition-case err
                         (read text)
                       (error
                        (list :error
                              (format "unreadable result %s: %s"
                                      text (error-message-string err)))))))
                (tuned-async-evaluate--queue-result proc id result))))))))))

(defun tuned-async-evaluate--output (proc chunk)
  "Split CHUNK into lines and hand each complete line to PROC's parser."
  (let ((text (concat (or (process-get proc 'tuned-async-evaluate-line) "")
                      chunk)))
    (while (string-match "\n" text)
      (let ((line (substring text 0 (match-beginning 0))))
        (setq text (substring text (match-end 0)))
        (tuned-async-evaluate--handle-line proc line)))
    ;; Do not grow without bound when a line never ends.
    (when (> (string-bytes text) tuned-async-evaluate--max-result-bytes)
      (when (string-prefix-p (tuned-async-evaluate--marker proc) text)
        (when-let* ((id (tuned-async-evaluate--line-id proc text)))
          (tuned-async-evaluate--queue-result
           proc id
           (list :error
                 (format "result line too long (over %d bytes)"
                         tuned-async-evaluate--max-result-bytes)))))
      (setq text ""))
    (process-put proc 'tuned-async-evaluate-line text)))

;;; ============================================================
;;; Ending
;;; ============================================================

(defun tuned-async-evaluate--exit-reason (proc)
  "Describe why PROC ended, for an error result."
  (pcase (tuned-async-status proc)
    ('timeout "timed out")
    ('cancelled "cancelled")
    (_ (format "exit code %s" (tuned-async-exit-code proc)))))

(defun tuned-async-evaluate--finish (proc)
  "Deliver held results, then fail requests PROC left unanswered."
  (process-put proc 'tuned-async-evaluate-line "")
  (tuned-async-evaluate--flush-pending proc)
  (let ((kind (process-get proc 'tuned-async-evaluate-kind))
        (reason (tuned-async-evaluate--exit-reason proc))
        (pending (copy-sequence
                  (process-get proc 'tuned-async-evaluate-requests))))
    ;; Stopping a worker on purpose drops its pending callbacks.
    (unless (process-get proc 'tuned-async-evaluate-stop-requested)
      (dolist (entry pending)
        (tuned-async-evaluate--deliver
         proc (car entry)
         (list :error
               (if (eq kind 'worker)
                   (format "worker exited: %s" reason)
                 (format "no result; the child ended: %s" reason)))))))
  (process-put proc 'tuned-async-evaluate-requests nil))

(defun tuned-async-evaluate--init (proc kind directories nonce)
  "Prepare PROC, a child of KIND with NONCE, to serve requests.
DIRECTORIES is prepended to every request's load-path."
  (tuned-async-evaluate--mark-buffer proc)
  (process-put proc 'tuned-async-evaluate-kind kind)
  (process-put proc 'tuned-async-evaluate-nonce nonce)
  (process-put proc 'tuned-async-evaluate-defer (eq kind 'evaluate))
  (process-put proc 'tuned-async-evaluate-load-path directories)
  (process-put proc 'tuned-async-evaluate-requests nil)
  (process-put proc 'tuned-async-evaluate-results nil)
  (process-put proc 'tuned-async-evaluate-last-result nil)
  (process-put proc 'tuned-async-evaluate-pending-results nil)
  (process-put proc 'tuned-async-evaluate-delivery-timer nil)
  (process-put proc 'tuned-async-evaluate-line "")
  (process-put proc 'tuned-async-evaluate-next-id 0)
  (tuned-async-on-output proc #'tuned-async-evaluate--output)
  (tuned-async-finally proc #'tuned-async-evaluate--finish))

;;; ============================================================
;;; Evaluate
;;; ============================================================

;;;###autoload
(defun tuned-async-evaluate (form &optional callback &rest args)
  "Evaluate FORM in a fresh child Emacs and return the process.
ARGS may give `:load-path', a list of directories prepended to the
child's load-path, and `:init-directory', a profile folder the child
starts from, its init running as in a normal start.  CALLBACK, when
given, is called once with the process; read the result with
`tuned-async-evaluate-result'.  The output buffer is *async-buffer
<pid>* and stays after the child ends."
  (tuned-async-evaluate--prune-buffers)
  (let* ((nonce (tuned-async-evaluate--make-nonce))
         (proc (tuned-async-start
                (tuned-async-evaluate--command
                 nonce (plist-get args :init-directory)
                 (tuned-async-evaluate--choose-program
                  form (plist-get args :init-directory)
                  (plist-get args :load-path)))
                :keep-input t
                :buffer-name "*async-buffer %d*"
                :name "tuned-async-evaluate")))
    (tuned-async-evaluate--init proc 'evaluate (plist-get args :load-path) nonce)
    (when callback
      (tuned-async-evaluate--register proc 0 callback))
    (tuned-async-evaluate--request proc 0 form)
    (tuned-async-close-input proc)
    proc))

(provide 'tuned-async-evaluate)
;;; tuned-async-evaluate.el ends here
