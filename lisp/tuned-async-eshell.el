;;; tuned-async-eshell.el --- eshell that runs in a child Emacs -*- lexical-binding: t; -*-

;; Author: Xueliang Zhong
;; Version: 0.1.0
;; Package-Requires: ((emacs "30.1"))
;; Keywords: processes, terminals

;;; Commentary:
;; `tuned-async-eshell' is a shell buffer that never loads eshell and never
;; waits for a command.  Its built-ins, aliases, Lisp forms and pipelines of
;; them run in a child Emacs (tuned-async-eshell-worker.el); other programs
;; are started here with `make-process', so one that reads input gets it.
;;
;; What this Emacs keeps is the model of lean/Tuned/AsyncEshell.lean: a queue
;; of typed commands, the one that runs, the working directory and the
;; worker's generation.  `tuned-async-eshell--step' is that model's `step';
;; it changes nothing but the state and returns what to do.
;;
;; A command you define as `eshell/NAME' in this Emacs works here too: the
;; worker hands it back, and it runs in this Emacs from the shell's folder.
;;
;; C-c C-c stops the running command and drops what was typed ahead.  A
;; program started here is stopped alone; only when the worker is the one busy
;; is it restarted, losing variables and aliases.  The environment is kept
;; here, so both sides see what `export' set.
;;
;; A line with a command for eshell and a program that needs a terminal, as in
;; `cd x && head', runs part by part; the parts do not share the state of one
;; `sh', such as `stty' or its variables.  A program line ending in `&' runs on
;; its own.  The rules are those of lean/Tuned/AsyncEshellWorld.lean.

;;; Code:

(require 'cl-lib)
(require 'seq)
(require 'subr-x)
(require 'tuned-help) ; the ? key
(require 'ansi-color)

;; Loading man.el runs `man -k apropos' and waits for it, to choose this
;; value; on macOS that first indexes every manual, and the screen stands
;; still for seconds.  A variable that has a value is not computed again.
(when (eq system-type 'darwin)
  (defvar Man-man-k-flags '("-k")))

(defgroup tuned-async-eshell nil
  "A shell whose eshell commands run in a child Emacs."
  :group 'processes
  :prefix "tuned-async-eshell-")

(defcustom tuned-async-eshell-history-file
  (locate-user-emacs-file "tuned-async-eshell-history")
  "Where the commands typed are kept, or nil to keep none."
  :type '(choice file (const nil))
  :group 'tuned-async-eshell)

(defcustom tuned-async-eshell-maximum-lines 10000
  "Lines of transcript kept."
  :type 'natnum
  :group 'tuned-async-eshell)

(defcustom tuned-async-eshell-maximum-characters 1000000
  "Characters of transcript kept, however they are cut into lines."
  :type 'natnum
  :group 'tuned-async-eshell)

(defface tuned-async-eshell-prompt
  '((t :inherit minibuffer-prompt :weight bold))
  "Face for prompts."
  :group 'tuned-async-eshell)

(defface tuned-async-eshell-note
  '((t :inherit shadow))
  "Face for what the shell itself says."
  :group 'tuned-async-eshell)

;;; ------------------------------------------------------------
;;; The model
;;; ------------------------------------------------------------

(cl-defstruct (tuned-async-eshell--state
               (:constructor tuned-async-eshell--state-make)
               (:copier tuned-async-eshell--state-copy))
  (next 0) (epoch 0) (directory "") (queue nil) (running nil) (calls nil))

(defun tuned-async-eshell--dispatch (state)
  "Start the oldest waiting command of STATE when nothing runs.
Return what to do."
  (when (and (not (tuned-async-eshell--state-running state))
             (tuned-async-eshell--state-queue state))
    (pcase-let ((`(,id . ,line) (pop (tuned-async-eshell--state-queue state))))
      (setf (tuned-async-eshell--state-running state) id)
      `((start ,id ,(tuned-async-eshell--state-directory state) ,line)))))

(defun tuned-async-eshell--current-p (state epoch id)
  "Non-nil when a message of EPOCH about ID is about STATE's running command."
  (and (eql epoch (tuned-async-eshell--state-epoch state))
       (eql id (tuned-async-eshell--state-running state))))

(defun tuned-async-eshell--step (state event)
  "Change STATE by EVENT and return the list of things to do.
EVENT is (submit LINE), (output EPOCH ID TEXT), (done EPOCH ID DIRECTORY),
\(call EPOCH ID NAME OFFERED ARGS DIRECTORY), (fire) or (stop WHY), WHY being
`interrupted' or `died'.  The things to do are (start ID DIRECTORY LINE),
\(append ID TEXT), (mark ID STATUS), (defer) for a (fire) later, and
\(run NAME ARGS DIRECTORY).  A call and its run are two events, so a stop
between them drops it: lean/Tuned/AsyncEshellCall.lean."
  (pcase event
    (`(submit ,line)
     (let ((id (tuned-async-eshell--state-next state)))
       (setf (tuned-async-eshell--state-queue state)
             (append (tuned-async-eshell--state-queue state)
                     (list (cons id line)))
             (tuned-async-eshell--state-next state) (1+ id))
       (tuned-async-eshell--dispatch state)))
    (`(output ,epoch ,id ,text)
     (when (tuned-async-eshell--current-p state epoch id)
       `((append ,id ,text))))
    (`(done ,epoch ,id ,directory)
     (when (tuned-async-eshell--current-p state epoch id)
       (setf (tuned-async-eshell--state-directory state) directory
             (tuned-async-eshell--state-running state) nil)
       (cons `(mark ,id ok) (tuned-async-eshell--dispatch state))))
    (`(call ,epoch ,id ,name ,offered ,args ,directory)
     (when (and (tuned-async-eshell--current-p state epoch id)
                (member name offered))
       (setf (tuned-async-eshell--state-calls state)
             (append (tuned-async-eshell--state-calls state)
                     (list (list name args directory))))
       '((defer))))
    ('(fire)
     (when (tuned-async-eshell--state-calls state)
       (list (cons 'run (pop (tuned-async-eshell--state-calls state))))))
    (`(stop ,why)
     (let ((id (tuned-async-eshell--state-running state)))
       (cl-incf (tuned-async-eshell--state-epoch state))
       (setf (tuned-async-eshell--state-queue state) nil
             (tuned-async-eshell--state-calls state) nil
             (tuned-async-eshell--state-running state) nil)
       (and id `((mark ,id ,why)))))))

;;; ------------------------------------------------------------
;;; The buffer
;;; ------------------------------------------------------------

(defvar-local tuned-async-eshell--state nil)
(defvar-local tuned-async-eshell--worker nil "The child Emacs, or nil.")
(defvar-local tuned-async-eshell--names nil "What the worker runs itself.")
(defvar-local tuned-async-eshell--process nil "The program started here, or nil.")
(defvar-local tuned-async-eshell--transcript-end nil
  "Where the next output goes: just before the prompt.")
(defvar-local tuned-async-eshell--input nil "Where the input starts.")
(defvar-local tuned-async-eshell--history nil "Commands typed, newest first.")
(defvar-local tuned-async-eshell--environment nil
  "The shell's `process-environment' as the worker last reported it, or nil.")
(defvar-local tuned-async-eshell--return nil
  "Non-nil after a carriage return that nothing has followed yet.")
(defvar-local tuned-async-eshell--chain nil
  "The parts of the running line still to run, as (OP . TEXT).")
(defvar-local tuned-async-eshell--users nil
  "Your own commands, as looked up for the line that is running by parts.")
(defvar-local tuned-async-eshell--jobs nil "The programs started with `&'.")
(defvar-local tuned-async-eshell--history-at -1)
(defvar-local tuned-async-eshell--history-prefix ""
  "What was typed when the walk through the history began.")

(defconst tuned-async-eshell--builtins
  '("cd" "pwd" "echo" "ls" "cp" "mv" "rm" "mkdir" "rmdir" "cat" "ln" "which"
    "export" "setq" "alias" "unalias" "pushd" "popd" "dirs" "du" "env" "info"
    "man" "date" "time" "basename" "dirname" "find-file" "dired" "printnl"
    "umask" "kill" "listify" "occur" "whoami" "addpath" "history")
  "What goes to the worker before it has said what it knows.")

(defconst tuned-async-eshell--programs
  '("grep" "egrep" "fgrep" "agrep" "glimpse" "diff" "locate")
  "Eshell commands that answer in an Emacs buffer.
In the worker that buffer could not be seen, so the program runs instead.")

(defconst tuned-async-eshell--lisp-directory
  (file-name-directory (or load-file-name buffer-file-name "")))

(defun tuned-async-eshell--note (text)
  (propertize text 'face 'tuned-async-eshell-note))

(defun tuned-async-eshell--insert-transcript (text)
  "Insert TEXT before the prompt, read-only."
  (let ((inhibit-read-only t)
        (following (= (point) (point-max))))
    (save-excursion
      (goto-char tuned-async-eshell--transcript-end)
      (insert text)
      (add-text-properties (marker-position tuned-async-eshell--transcript-end)
                           (point) '(read-only t front-sticky (read-only)
                                               rear-nonsticky (read-only)))
      (set-marker tuned-async-eshell--transcript-end (point))
      (when (> (count-lines (point-min) (point))
               tuned-async-eshell-maximum-lines)
        (let ((end (point)))
          (goto-char (point-min))
          (forward-line (- (count-lines (point-min) end)
                           tuned-async-eshell-maximum-lines))
          (delete-region (point-min) (point))))
      ;; One very long line is cut too.
      (let ((excess (- (marker-position tuned-async-eshell--transcript-end)
                       (point-min) tuned-async-eshell-maximum-characters)))
        (when (> excess 0)
          (delete-region (point-min) (+ (point-min) excess)))))
    (when following
      (goto-char (point-max))
      (dolist (window (get-buffer-window-list nil nil t))
        (set-window-point window (point-max))))))

(defun tuned-async-eshell--feed (line back piece)
  "Write PIECE after LINE, the unfinished line, as a terminal would.
BACK says a carriage return is waiting.  Return (DONE LINE BACK): DONE is the
whole lines finished.  `feed' of lean/Tuned/AsyncEshellWorld.lean."
  (let ((start 0) (end (length piece)) done)
    (while (< start end)
      (let* ((at (or (string-match "[\r\n]" piece start) end))
             (chunk (substring piece start at)))
        (unless (string-empty-p chunk)
          (setq line (if back chunk (concat line chunk))
                back nil))
        (when (< at end)
          (if (eq (aref piece at) ?\r)
              (setq back t)
            (push (concat line "\n") done)
            (setq line "" back nil)))
        (setq start (1+ at))))
    (list (apply #'concat (nreverse done)) line back)))

(defun tuned-async-eshell--colour (text)
  "Turn the colour codes of TEXT into faces and drop other control sequences.
A code cut between two pieces is held for the next."
  (let* ((out (ansi-color-apply text))
         (i 0))
    (while (< i (length out))
      (let ((next (or (next-single-property-change i 'font-lock-face out)
                      (length out)))
            (face (get-text-property i 'font-lock-face out)))
        (when face
          (put-text-property i next 'face face out))
        (setq i next)))
    out))

(defun tuned-async-eshell--output (text)
  "Show TEXT, printed by a command."
  (let ((text (tuned-async-eshell--colour text)))
    (if (not (or tuned-async-eshell--return (string-search "\r" text)))
        (tuned-async-eshell--insert-transcript text)
      (let* ((from (save-excursion
                     (goto-char tuned-async-eshell--transcript-end)
                     (line-beginning-position)))
             (line (buffer-substring from tuned-async-eshell--transcript-end)))
        (pcase-let ((`(,done ,rest ,back)
                     (tuned-async-eshell--feed
                      line tuned-async-eshell--return text)))
          (setq tuned-async-eshell--return back)
          (let ((inhibit-read-only t))
            (delete-region from tuned-async-eshell--transcript-end))
          (tuned-async-eshell--insert-transcript (concat done rest)))))))

(defun tuned-async-eshell--prompt-string (directory)
  (format "%s $ " (abbreviate-file-name (directory-file-name directory))))

(defun tuned-async-eshell--draw-prompt ()
  "Draw the prompt for the current directory, keeping the input."
  (let ((inhibit-read-only t)
        (offset (and (>= (point) tuned-async-eshell--input)
                     (- (point) tuned-async-eshell--input))))
    (save-excursion
      (delete-region tuned-async-eshell--transcript-end
                     tuned-async-eshell--input)
      (goto-char tuned-async-eshell--transcript-end)
      (insert-before-markers
       (propertize (tuned-async-eshell--prompt-string
                    (tuned-async-eshell--state-directory
                     tuned-async-eshell--state))
                   'face 'tuned-async-eshell-prompt
                   'read-only t 'front-sticky '(read-only)
                   'rear-nonsticky '(read-only face)))
      (set-marker tuned-async-eshell--input (point))
      (set-marker tuned-async-eshell--transcript-end
                  (- (point) (length (tuned-async-eshell--prompt-string
                                      (tuned-async-eshell--state-directory
                                       tuned-async-eshell--state))))))
    (when offset
      (goto-char (min (point-max) (+ tuned-async-eshell--input offset))))))

(defun tuned-async-eshell--do (actions)
  "Carry out ACTIONS, as `tuned-async-eshell--step' returns them."
  (dolist (action actions)
    (pcase action
      (`(start ,id ,directory ,line)
       (setq tuned-async-eshell--return nil
             ansi-color-context nil
             tuned-async-eshell--chain nil)
       (tuned-async-eshell--insert-transcript
        (concat (propertize (tuned-async-eshell--prompt-string directory)
                            'face 'tuned-async-eshell-prompt)
                line "\n"))
       (tuned-async-eshell--execute id directory line))
      (`(append ,_ ,text)
       (tuned-async-eshell--output text))
      ;; After the process filter returns: the command may read from the
      ;; minibuffer, as `fzf' does.
      (`(defer) (tuned-async-eshell--later '(fire)))
      (`(run ,name ,args ,directory)
       (condition-case err
           (tuned-async-eshell--attend
            (lambda () (tuned-async-eshell--call name args directory)))
         (error (message "%s: %s" name (error-message-string err)))))
      (`(mark ,_ ,status)
       (save-excursion
         (goto-char tuned-async-eshell--transcript-end)
         (unless (bolp) (tuned-async-eshell--insert-transcript "\n")))
       (pcase status
         ('interrupted (tuned-async-eshell--insert-transcript
                        (tuned-async-eshell--note "interrupted\n")))
         ('died (tuned-async-eshell--insert-transcript
                 (tuned-async-eshell--note
                  "the worker Emacs stopped; its variables are lost\n"))))))))

(defun tuned-async-eshell--attend (function)
  "Call FUNCTION, which may select a window, without pulling you away.
It keeps the selection only when you are still in this shell."
  (if (eq (window-buffer (selected-window)) (current-buffer))
      ;; The window may change; the current buffer, whose state the caller
      ;; goes on to read, must not.
      (save-current-buffer (funcall function))
    (let ((shell (current-buffer)))
      (save-selected-window
        (with-current-buffer shell
          (funcall function))))))

(defun tuned-async-eshell--event (event)
  "Apply EVENT to this shell."
  (let ((directory (tuned-async-eshell--state-directory
                    tuned-async-eshell--state))
        (actions (tuned-async-eshell--step tuned-async-eshell--state event)))
    (tuned-async-eshell--do actions)
    (unless (equal directory (tuned-async-eshell--state-directory
                              tuned-async-eshell--state))
      (setq default-directory (tuned-async-eshell--state-directory
                               tuned-async-eshell--state))
      (tuned-async-eshell--draw-prompt))))

;;; ------------------------------------------------------------
;;; Running a command
;;; ------------------------------------------------------------

(defun tuned-async-eshell--user-commands ()
  "Return the names of the `eshell/' commands defined here, not by eshell.
They may edit, open windows or read from the minibuffer, so only this Emacs
can run them."
  (let (names)
    (mapatoms
     (lambda (symbol)
       (let ((name (symbol-name symbol)))
         (when (and (string-prefix-p "eshell/" name) (fboundp symbol))
           (let ((file (symbol-file symbol 'defun)))
             ;; Eshell's own, once loaded, or not yet.
             (unless (or (autoloadp (symbol-function symbol))
                         (and file (string-match-p "/eshell/[^/]*\\'" file)))
               (push (substring name 7) names)))))))
    (sort names #'string<)))

(defconst tuned-async-eshell--editor-commands
  '(("man" . tuned-async-eshell--man)
    ("info" . tuned-async-eshell--info)
    ("compile" . tuned-async-eshell--compile)
    ("rgrep" . tuned-async-eshell--rgrep)
    ("occur" . tuned-async-eshell--occur))
  "Eshell's commands that answer in a window, as (NAME . FUNCTION).
In the worker that window could not be seen, so they run here.  A command
you define as `eshell/NAME' wins over these.")

(declare-function man "man" (man-args))
(declare-function info "info" (&optional file-or-node buffer))
(defvar compile-command)

(defun tuned-async-eshell--man (&rest args)
  (man (string-join args " ")))

(defun tuned-async-eshell--info (&rest args)
  (if args (info (car args)) (info)))

(defun tuned-async-eshell--compile (&rest args)
  (compile (if args (string-join args " ") compile-command)))

(defun tuned-async-eshell--rgrep (&rest args)
  (grep (concat "grep -rn " (mapconcat #'shell-quote-argument args " ") " .")))

(defun tuned-async-eshell--occur (&rest args)
  "Search the shell's own text, as eshell's `occur' does."
  (occur (string-join args " ")))

(defun tuned-async-eshell--offered (&rest known)
  "Return the names of the commands this Emacs runs for the worker.
KNOWN, when given, is what `tuned-async-eshell--user-commands' returned,
nil included."
  (delete-dups (append (copy-sequence
                        (if known
                            (car known)
                          (tuned-async-eshell--user-commands)))
                       (mapcar #'car tuned-async-eshell--editor-commands))))

(defun tuned-async-eshell--call (name args directory)
  "Run the command NAME with ARGS from DIRECTORY, as eshell would."
  (let* ((default-directory (file-name-as-directory directory))
         (function (if (member name (tuned-async-eshell--user-commands))
                       (intern (concat "eshell/" name))
                     (cdr (assoc name tuned-async-eshell--editor-commands))))
         (result (apply function args)))
    (when (stringp result)
      (message "%s" result))))

(defun tuned-async-eshell--needs-eshell-p (word pipe)
  "Non-nil when WORD, facts about a command word, is eshell's to run.
WORD is (USER WINDOW BUILTIN PROGRAM TEXT); PIPE says the line has a pipe or
a redirection.  Otherwise `sh' would run something else than you meant, or
forget what it did, as with `cd' in a child."
  (pcase-let ((`(,user ,window ,builtin ,program ,text) word))
    (or user
        (and window (not pipe))
        (and builtin (not text))
        (not program))))

(defun tuned-async-eshell--route (words lisp pipe)
  "Where a line goes: `worker' or `spawn'.
WORDS are the facts of each command word; LISP says the line holds a Lisp
form.  This is `route' of lean/Tuned/AsyncEshellRoute.lean."
  (if (or lisp
          (seq-some (lambda (word)
                      (tuned-async-eshell--needs-eshell-p word pipe))
                    words))
      'worker
    'spawn))

;;; The scanner: lean/Tuned/AsyncEshellScan.lean, step for step

(defconst tuned-async-eshell--openers '("if" "for" "while" "until" "case"))
(defconst tuned-async-eshell--closers '("fi" "done" "esac"))
(defconst tuned-async-eshell--leads
  '("if" "while" "until" "then" "do" "else" "elif")
  "Keywords after which the next word is a command again.")

(defun tuned-async-eshell--scan (line)
  "Return (MARKS COMMENTS) for LINE, in one pass.
MARKS are (POSITION KIND DEPTH) for every place a command ends: KIND is
`seq', `and', `or', `pipe' or `amp', DEPTH how many brackets and keywords it
is inside.  COMMENTS are the positions of comment characters.  Nothing is
reported inside quotes, after a backslash, or in a comment."
  (let ((state 'top) (depth 0) word (in-word nil) (cmd t) skip (prev ?\s)
        marks comments (i 0) (end (length line)))
    (cl-flet ((finish ()
                (when in-word
                  (let ((text (apply #'string (reverse word))))
                    (cond
                     ((and cmd (member text tuned-async-eshell--openers))
                      (cl-incf depth))
                     ((and cmd (member text tuned-async-eshell--closers))
                      (setq depth (max 0 (1- depth)))))
                    (setq cmd (and cmd
                                   (member text tuned-async-eshell--leads)
                                   t)))
                  (setq word nil in-word nil)))
              (hide (next-state)
                ;; Part of a word, and of no keyword.
                (setq state next-state word (list ?? ??) in-word t)))
      (while (< i end)
        (let ((c (aref line i))
              (next (and (< (1+ i) end) (aref line (1+ i)))))
          (if skip
              (setq skip nil)
            (pcase state
              ('single (when (eq c ?') (setq state 'top)))
              ('double (cond ((eq c ?\") (setq state 'top))
                             ((eq c ?\\) (setq state 'esc-double))))
              ('back (when (eq c ?`) (setq state 'top)))
              ('esc-top (setq state 'top))
              ('esc-double (setq state 'double))
              ('comment
               (if (eq c ?\n)
                   (progn (setq state 'top cmd t)
                          (push (list i 'seq depth) marks))
                 (push i comments)))
              ('top
               (cond
                ((eq c ?') (hide 'single))
                ((eq c ?\") (hide 'double))
                ((eq c ?`) (hide 'back))
                ((eq c ?\\) (hide 'esc-top))
                ((and (eq c ?#) (not in-word))
                 (setq state 'comment)
                 (push i comments))
                ((memq c '(?\s ?\t)) (finish))
                ((or (eq c ?\;) (eq c ?\n))
                 (finish) (setq cmd t)
                 (push (list i 'seq depth) marks))
                ((and (eq c ?&) (eq next ?&))
                 (finish) (setq cmd t skip t)
                 (push (list i 'and depth) marks))
                ((and (eq c ?|) (eq next ?|))
                 (finish) (setq cmd t skip t)
                 (push (list i 'or depth) marks))
                ((eq c ?|)
                 (finish) (setq cmd t)
                 (push (list i 'pipe depth) marks))
                ((and (eq c ?&) (not (eq prev ?>)) (not (eq next ?>)))
                 (finish) (setq cmd t)
                 (push (list i 'amp depth) marks))
                ((memq c '(?\( ?\{)) (finish) (cl-incf depth) (setq cmd t))
                ((memq c '(?\) ?\})) (finish) (setq depth (max 0 (1- depth))))
                (t (push c word) (setq in-word t)))))))
        (setq prev (aref line i)
              i (1+ i))))
    (list (nreverse marks) (nreverse comments))))

(defun tuned-async-eshell--uncomment (line)
  "Return LINE without its comments."
  (let ((comments (nth 1 (tuned-async-eshell--scan line))))
    (if (not comments)
        line
      (let ((from 0) pieces)
        (dolist (at comments)
          (when (> at from)
            (push (substring line from at) pieces))
          (setq from (1+ at)))
        (push (substring line from) pieces)
        (string-trim-right (apply #'concat (nreverse pieces)))))))

(defun tuned-async-eshell--segments (line marks)
  "Return the pieces of LINE between MARKS, as (KIND . TEXT).
KIND is what stood before the piece, `seq' before the first."
  (let ((from 0) (kind 'seq) segments)
    (pcase-dolist (`(,at ,mark ,_) marks)
      (push (cons kind (substring line from at)) segments)
      (setq kind mark
            from (+ at (if (memq mark '(and or)) 2 1))))
    (push (cons kind (substring line from)) segments)
    (nreverse segments)))

(defun tuned-async-eshell--words (segment)
  "Return the words of SEGMENT from its command on, redirections aside."
  (let ((words (split-string segment "[ \t<>\n]+" t)))
    ;; `VAR=x make', `then vim', `} ; fi': the command comes after these.
    (while (and words
                (or (string-match-p "\\`[[:alpha:]_][[:alnum:]_]*=" (car words))
                    (member (car words) tuned-async-eshell--leads)
                    (member (car words) tuned-async-eshell--closers)
                    (member (car words) '("{" "}" ")"))))
      (pop words))
    ;; `for x in …' and `case x in' run nothing themselves.
    (unless (member (car words) '("for" "case"))
      words)))

(defun tuned-async-eshell--closing (line from quote)
  "Return where the QUOTE opened before FROM closes in LINE, or nil."
  (if (eq quote ?')
      (string-search "'" line from)
    (let (end)
      (while (and (not end) (string-match "[\"\\\\]" line from))
        (if (eq (aref line (match-beginning 0)) ?\")
            (setq end (match-beginning 0))
          (setq from (min (length line) (+ 2 (match-beginning 0))))))
      end)))

(defun tuned-async-eshell--bare (line by)
  "Return LINE with each quoted string replaced by BY.
A loop rather than one pattern, which runs out of stack on a long string."
  (let ((from 0) (look 0) pieces)
    (while (string-match "[\"']" line look)
      (let* ((at (match-beginning 0))
             (end (tuned-async-eshell--closing line (1+ at) (aref line at))))
        (if (not end)
            (setq look (1+ at))
          (push (substring line from at) pieces)
          (push by pieces)
          (setq from (1+ end)
                look from))))
    (push (substring line from) pieces)
    (apply #'concat (nreverse pieces))))

(defun tuned-async-eshell--parse (line)
  "Return (NAMES LISP PIPE) for LINE.
NAMES are the command words, one for each command of the line."
  (let ((marks (car (tuned-async-eshell--scan line)))
        (lisp (and (string-match-p "\\$(\\s-*(\\|\\${" line) t))
        names)
    (pcase-dolist (`(,_ . ,text) (tuned-async-eshell--segments line marks))
      (when-let* ((word (car (tuned-async-eshell--words text))))
        (if (string-match-p "\\`[({]" word)
            (setq lisp t)
          (push word names))))
    (list (nreverse names)
          lisp
          (and (or (assq 'pipe (mapcar (lambda (mark) (cdr mark)) marks))
                   (string-match-p "[<>]" (tuned-async-eshell--bare line "")))
               t))))

(defconst tuned-async-eshell--state-commands
  '("cd" "pushd" "popd" "export" "unset" "setq" "alias" "unalias" "addpath")
  "Built-ins whose effect must stay in the shell.")

(defun tuned-async-eshell--sh-syntax-p (line)
  "Non-nil when LINE is written for `sh' and eshell would not understand it:
a compound command, arithmetic, a here-string or document, a group, a shell
variable being set, or a program's output substituted."
  (let ((marks (car (tuned-async-eshell--scan line)))
        (bare (tuned-async-eshell--bare line "_")))
    (and (not (string-prefix-p "(" (string-trim-left line)))
         (or (string-search "$((" bare)
             (string-search "<<" bare)
             (and (string-match "\\$(\\s-*\\([^ \t()]+\\)" bare)
                  (executable-find (match-string 1 bare)))
             (seq-some
              (lambda (segment)
                (let ((words (split-string (cdr segment) "[ \t\n]+" t)))
                  (or (member (car words) tuned-async-eshell--openers)
                      (equal (car words) "{")
                      (and words
                           (seq-every-p
                            (lambda (word)
                              (string-match-p
                               "\\`[[:alpha:]_][[:alnum:]_]*=" word))
                            words)))))
              (tuned-async-eshell--segments line marks)))
         t)))

;;; Who can be typed to: lean/Tuned/AsyncEshellInput.lean
;; Only a program started here gets your keys; the worker gets none.

(defun tuned-async-eshell--reads-keys-p (args)
  "Non-nil when `cat' with arguments ARGS reads the keyboard.
That is when no argument is a file, or one of them is `-'.  `reads' of
lean/Tuned/AsyncEshellInput.lean."
  (let ((options t)
        files keys)
    (dolist (arg args)
      (cond
       ((equal arg "-") (setq keys t))
       ((and options (equal arg "--")) (setq options nil))
       ((and options (string-prefix-p "-" arg)))
       (t (setq files t
                options nil))))
    (or keys (not files))))

(defun tuned-async-eshell--input-file-p (part)
  "Non-nil when PART takes input from a file with `<', which eshell lacks.
A `<' in quotes or brackets, after a backslash or in `#<buffer …>' is not one."
  (let ((bare (tuned-async-eshell--bare part "_"))
        (depth 0) (at 0) found)
    (while (and (not found) (< at (length bare)))
      (pcase (aref bare at)
        (?\\ (setq at (1+ at)))
        ((or ?\( ?\{) (setq depth (1+ depth)))
        ((or ?\) ?\}) (setq depth (max 0 (1- depth))))
        (?< (setq found (and (= depth 0)
                             (not (and (> at 0)
                                       (eq (aref bare (1- at)) ?#)))))))
      (setq at (1+ at)))
    found))

(defun tuned-async-eshell--cat-args (command)
  "Return (ARGS) when COMMAND, one command of a line, is a `cat'.
`env' and `time' before it are looked through."
  (let ((words (split-string
                (replace-regexp-in-string
                 "[0-9]*\\(?:>+&?\\|<\\)[ \t]*[^ \t\n<>]*" " "
                 (tuned-async-eshell--bare command "_"))
                "[ \t\n]+" t)))
    (while (member (car words) '("env" "time"))
      (pop words)
      (while (and words (string-match-p "\\`[[:alpha:]_][[:alnum:]_]*="
                                        (car words)))
        (pop words)))
    (and (equal (car words) "cat")
         (list (cdr words)))))

(defun tuned-async-eshell--keys-p (line)
  "Non-nil when a part of LINE must run where you can type, or read a file.
That is a part with a `<', or one whose first command is a `cat' that reads
the keyboard."
  (let ((marks (car (tuned-async-eshell--scan line))))
    (seq-some
     (lambda (segment)
       ;; After a `|' the input is the command before.
       (and (not (eq (car segment) 'pipe))
            (let ((cat (tuned-async-eshell--cat-args (cdr segment))))
              (and cat
                   (not (tuned-async-eshell--input-file-p (cdr segment)))
                   (tuned-async-eshell--reads-keys-p (car cat))))))
     (tuned-async-eshell--segments line marks))))

(defun tuned-async-eshell--only-eshell-p (names users)
  "Non-nil when one of NAMES can only be run by eshell.
USERS are your own commands."
  (seq-some (lambda (name)
              (or (member name users)
                  (assoc name tuned-async-eshell--editor-commands)
                  (member name tuned-async-eshell--state-commands)))
            names))

(defun tuned-async-eshell--word (name users)
  "Return the facts (USER WINDOW BUILTIN PROGRAM TEXT) about NAME.
USERS are the names of your own commands."
  (let ((window (and (assoc name tuned-async-eshell--editor-commands) t)))
    (list (and (member name users) t)
          window
          (and (not window)
               (member name (or tuned-async-eshell--names
                                tuned-async-eshell--builtins))
               t)
          (and (executable-find name) t)
          (and (member name tuned-async-eshell--programs) t))))

(defun tuned-async-eshell--worker-line-p (line &rest known)
  "Non-nil when LINE is for the worker rather than a program of its own.
KNOWN, when given, is what `tuned-async-eshell--user-commands' returned:
that looks through every symbol, so a caller that has it passes it."
  (pcase-let* ((users (if known
                          (car known)
                        (tuned-async-eshell--user-commands)))
               (`(,names ,lisp ,pipe) (tuned-async-eshell--parse line)))
    (cond
     ((and (or (tuned-async-eshell--sh-syntax-p line)
               (and (not lisp)
                    (or (tuned-async-eshell--input-file-p line)
                        (tuned-async-eshell--keys-p line))))
           (not (tuned-async-eshell--only-eshell-p names users)))
      nil)
     ;; Nothing to run, a comment say, is eshell's too.
     ((and (not names) (not lisp)) t)
     (t (eq 'worker (tuned-async-eshell--route
                     (mapcar (lambda (name)
                               (tuned-async-eshell--word name users))
                             (delete-dups names))
                     lisp pipe))))))

(defun tuned-async-eshell--split (line)
  "Return the parts of LINE that `;', `&&' and `||' separate, as (OP . TEXT).
Only what separates at the top: not inside brackets, `if … fi' and the like."
  (let ((from 0) (op ";") parts)
    (pcase-dolist (`(,at ,kind ,depth) (car (tuned-async-eshell--scan line)))
      (when (and (= depth 0) (memq kind '(seq and or)))
        (push (cons op (string-trim (substring line from at))) parts)
        (setq op (pcase kind ('and "&&") ('or "||") (_ ";"))
              from (+ at (if (eq kind 'seq) 1 2)))))
    (push (cons op (string-trim (substring line from))) parts)
    (seq-remove (lambda (part) (string-empty-p (cdr part))) (nreverse parts))))

(defun tuned-async-eshell--chain-of (line users)
  "Return the parts of LINE when it has to run part by part, else nil.
That is when eshell must run one part and a terminal can serve another."
  (let ((parts (tuned-async-eshell--split line)))
    (when (and (cdr parts)
               (not (nth 1 (tuned-async-eshell--parse line)))
               ;; A here-document or a `case' is one thing.
               (not (string-match-p "<<\\|\\_<case\\_>" line))
               ;; A shell variable set in one part would be lost in the next.
               (not (seq-some (lambda (part)
                                (let ((words (split-string (cdr part) "[ \t]+" t)))
                                  (seq-every-p
                                   (lambda (word)
                                     (string-match-p
                                      "\\`[[:alpha:]_][[:alnum:]_]*=" word))
                                   words)))
                              parts)))
      (let ((worker (mapcar (lambda (part)
                              (tuned-async-eshell--worker-line-p (cdr part) users))
                            parts)))
        (when (and (memq t worker) (memq nil worker))
          parts)))))

(defun tuned-async-eshell--next (ok chain)
  "Return (PART . REST), the part of CHAIN to run after one ending in OK.
CHAIN is a list of (OP . TEXT).  `next' of lean/Tuned/AsyncEshellWorld.lean."
  (let (found)
    (while (and chain (not found))
      (pcase-let ((`(,op . ,text) (pop chain)))
        (when (pcase op ("&&" ok) ("||" (not ok)) (_ t))
          (setq found (cons text chain)))))
    found))

(defun tuned-async-eshell--finished (epoch id directory status)
  "A part of command ID of EPOCH ended in DIRECTORY with STATUS.
Run the next part of the line, or else the command is done."
  (let ((next (and tuned-async-eshell--chain
                   (tuned-async-eshell--current-p tuned-async-eshell--state
                                                  epoch id)
                   (tuned-async-eshell--next (eql status 0)
                                             tuned-async-eshell--chain))))
    (if (not next)
        (progn
          (setq tuned-async-eshell--chain nil)
          (tuned-async-eshell--event `(done ,epoch ,id ,directory)))
      (setq tuned-async-eshell--chain (cdr next))
      (tuned-async-eshell--run-part epoch id directory (car next)
                                    tuned-async-eshell--users))))

(defun tuned-async-eshell--run-part (epoch id directory line users)
  "Run LINE, all or a part of command ID of EPOCH, from DIRECTORY.
USERS are the names of your own commands."
  (let ((words (split-string line "[ \t]+" t)))
    (cond
     ;; These act on this buffer.
     ((equal words '("clear"))
      (let ((inhibit-read-only t))
        (delete-region (point-min) tuned-async-eshell--transcript-end))
      (tuned-async-eshell--later `(finished ,epoch ,id ,directory 0)))
     ((equal words '("exit"))
      (tuned-async-eshell--later 'exit))
     ((tuned-async-eshell--worker-line-p line users)
      (tuned-async-eshell--send
       `(run ,epoch ,id ,directory ,line
             ,(tuned-async-eshell--offered users))))
     (t (tuned-async-eshell--spawn epoch id directory line)))))

(defun tuned-async-eshell--environment-for (&rest overrides)
  "Return the environment a program of this shell starts with."
  (append overrides
          (or tuned-async-eshell--environment process-environment)))

(defun tuned-async-eshell--job (directory line)
  "Start LINE in DIRECTORY on its own, as `&' asks."
  (let* ((buffer (current-buffer))
         (default-directory directory)
         (process-environment (tuned-async-eshell--environment-for
                               "TERM=dumb" "PAGER=cat" "GIT_PAGER=cat"))
         (say (lambda (text)
                (when (buffer-live-p buffer)
                  (with-current-buffer buffer
                    (tuned-async-eshell--insert-transcript text)))))
         (job (make-process
               :name "tuned-async-eshell-job"
               :buffer nil
               :noquery t
               :connection-type 'pipe
               :command (list shell-file-name shell-command-switch line)
               :filter (lambda (_ text)
                         (funcall say (ansi-color-filter-apply text)))
               :sentinel
               (lambda (process _)
                 (when (memq (process-status process) '(exit signal))
                   (funcall say (tuned-async-eshell--note
                                 (format "[done %d] %s\n"
                                         (process-exit-status process)
                                         line))))))))
    (process-send-eof job)
    (push job tuned-async-eshell--jobs)
    (tuned-async-eshell--insert-transcript
     (tuned-async-eshell--note (format "[started] %s\n" line)))))

(defun tuned-async-eshell--execute (id directory line)
  "Run command ID, LINE, from DIRECTORY."
  (let* ((epoch (tuned-async-eshell--state-epoch tuned-async-eshell--state))
         ;; Nothing after this sees a comment: what is commented never runs.
         (line (tuned-async-eshell--uncomment line))
         ;; One look through the symbols for the whole line.
         (users (tuned-async-eshell--user-commands))
         (background
          (pcase (car (last (car (tuned-async-eshell--scan line))))
            (`(,at amp 0)
             (and (string-blank-p (substring line (1+ at)))
                  (string-trim (substring line 0 at))))))
         chain)
    (cond
     ((and background (not (string-empty-p background))
           (not (tuned-async-eshell--worker-line-p background users)))
      (tuned-async-eshell--job directory background)
      (tuned-async-eshell--later `(done ,epoch ,id ,directory)))
     ((setq chain (tuned-async-eshell--chain-of line users))
      (setq tuned-async-eshell--chain (cdr chain)
            tuned-async-eshell--users users)
      (tuned-async-eshell--run-part epoch id directory (cdar chain) users))
     (t (tuned-async-eshell--run-part epoch id directory line users)))))

(defun tuned-async-eshell--later (event)
  "Apply EVENT once the current step is over."
  (let ((buffer (current-buffer)))
    (run-at-time 0 nil (lambda ()
                         (when (buffer-live-p buffer)
                           (cond
                            ((eq event 'exit) (kill-buffer buffer))
                            (t (with-current-buffer buffer
                                 (if (eq (car event) 'finished)
                                     (apply #'tuned-async-eshell--finished
                                            (cdr event))
                                   (tuned-async-eshell--event event))))))))))

(defun tuned-async-eshell--spawn (epoch id directory line)
  "Start LINE here as command ID of EPOCH, in DIRECTORY."
  (let ((buffer (current-buffer))
        (default-directory directory)
        (process-environment (tuned-async-eshell--environment-for
                              "TERM=dumb" "PAGER=cat" "GIT_PAGER=cat")))
    (condition-case err
        (setq tuned-async-eshell--process
              (make-process
               :name "tuned-async-eshell"
               :buffer nil
               :noquery t
               :connection-type 'pty
               :command (list shell-file-name shell-command-switch line)
               :filter
               (lambda (process text)
                 (when (buffer-live-p buffer)
                   (with-current-buffer buffer
                     (tuned-async-eshell--event `(output ,epoch ,id ,text))
                     (tuned-async-eshell--ask-password process text))))
               :sentinel
               (lambda (process _)
                 (when (and (memq (process-status process) '(exit signal))
                            (buffer-live-p buffer))
                   (with-current-buffer buffer
                     (when (eq process tuned-async-eshell--process)
                       (setq tuned-async-eshell--process nil))
                     (tuned-async-eshell--finished
                      epoch id directory (process-exit-status process)))))))
      (error
       (tuned-async-eshell--later
        `(output ,epoch ,id ,(concat (error-message-string err) "\n")))
       (tuned-async-eshell--later `(done ,epoch ,id ,directory))))))

;;; Passwords

(defvar comint-password-prompt-regexp)

(defun tuned-async-eshell--ask-password (process text)
  "When TEXT from PROCESS asks for a password, read it unseen and send it."
  (require 'comint)
  (let ((case-fold-search t)
        (prompt (car (last (split-string text "[\r\n]")))))
    (when (string-match-p comint-password-prompt-regexp prompt)
      (run-at-time 0 nil
                   (lambda ()
                     (when (process-live-p process)
                       (let ((password (read-passwd prompt)))
                         (when (process-live-p process)
                           (process-send-string process
                                                (concat password "\n")))
                         (clear-string password))))))))

;;; The worker

(defun tuned-async-eshell--start-worker ()
  "Start this shell's child Emacs."
  (let* ((buffer (current-buffer))
         (pending "")
         ;; A restarted worker gets back what was exported.
         (process-environment (tuned-async-eshell--environment-for
                               "TUNED_WORKER=1"))
         (worker
          (make-process
           :name "tuned-async-eshell-worker"
           :buffer nil
           :noquery t
           :connection-type 'pipe
           :coding 'utf-8-unix
           :stderr (get-buffer-create " *tuned-async-eshell-stderr*")
           :command
           (list (expand-file-name invocation-name invocation-directory)
                 "-Q" "--batch"
                 ;; Never a stale .elc: the two sides must speak alike.
                 "--eval" "(setq load-prefer-newer t)"
                 "-L" tuned-async-eshell--lisp-directory
                 "--eval" (format "(setq eshell-directory-name %S)"
                                  (file-name-as-directory
                                   (expand-file-name
                                    (locate-user-emacs-file "eshell/"))))
                 "-l" "tuned-async-eshell-worker"
                 "-f" "tuned-async-eshell-worker-main")
           :filter
           (lambda (process text)
             (setq pending (concat pending text))
             (let (end)
               (while (setq end (string-search "\n" pending))
                 (let ((line (substring pending 0 end)))
                   (setq pending (substring pending (1+ end)))
                   (when (and (string-prefix-p "\002" line)
                              (buffer-live-p buffer))
                     (with-current-buffer buffer
                       (when (eq process tuned-async-eshell--worker)
                         (tuned-async-eshell--reply
                          (car (read-from-string
                                (decode-coding-string
                                 (base64-decode-string (substring line 1))
                                 'utf-8)))))))))))
           :sentinel
           (lambda (process _)
             (when (and (memq (process-status process) '(exit signal))
                        (buffer-live-p buffer))
               (with-current-buffer buffer
                 ;; Not one `tuned-async-eshell-interrupt' let go of.
                 (when (eq process tuned-async-eshell--worker)
                   (setq tuned-async-eshell--worker nil)
                   (tuned-async-eshell--event '(stop died)))))))))
    (setq tuned-async-eshell--worker worker)))

(defun tuned-async-eshell--send (request)
  "Send REQUEST to the worker, starting one if there is none."
  (unless (process-live-p tuned-async-eshell--worker)
    (tuned-async-eshell--start-worker))
  (process-send-string
   tuned-async-eshell--worker
   (concat (base64-encode-string
            (encode-coding-string (prin1-to-string request) 'utf-8) t)
           "\n")))

(defun tuned-async-eshell--reply (reply)
  "Handle REPLY from the worker."
  (pcase reply
    (`(hello ,names) (setq tuned-async-eshell--names names))
    (`(output ,epoch ,id ,text)
     (tuned-async-eshell--event `(output ,epoch ,id ,text)))
    (`(env ,environment) (setq tuned-async-eshell--environment environment))
    (`(done ,epoch ,id ,directory ,status)
     (tuned-async-eshell--finished epoch id directory status))
    (`(visit ,epoch ,id ,kind ,path)
     ;; Only for the command that runs now, and only these two things.
     (when (tuned-async-eshell--current-p tuned-async-eshell--state epoch id)
       (tuned-async-eshell--attend
        (lambda ()
          (pcase kind
            ('file (find-file-other-window path))
            ('directory (dired-other-window path)))))))
    (`(call ,epoch ,id ,name ,args ,directory)
     (tuned-async-eshell--event
      `(call ,epoch ,id ,name ,(tuned-async-eshell--offered)
             ,args ,directory)))))

(defun tuned-async-eshell--kill-worker ()
  (let ((worker tuned-async-eshell--worker))
    (setq tuned-async-eshell--worker nil)
    (when (process-live-p worker) (delete-process worker))))

(defun tuned-async-eshell--kill-program ()
  (let ((process tuned-async-eshell--process))
    (setq tuned-async-eshell--process nil)
    (when (process-live-p process) (delete-process process))))

(defun tuned-async-eshell--stop-processes ()
  "Kill everything this shell started."
  (tuned-async-eshell--kill-worker)
  (tuned-async-eshell--kill-program)
  (mapc (lambda (job) (when (process-live-p job) (delete-process job)))
        tuned-async-eshell--jobs)
  (setq tuned-async-eshell--jobs nil))

;;; ------------------------------------------------------------
;;; Commands
;;; ------------------------------------------------------------

(defun tuned-async-eshell--input-string ()
  (buffer-substring-no-properties tuned-async-eshell--input (point-max)))

(defun tuned-async-eshell--replace-input (text)
  (delete-region tuned-async-eshell--input (point-max))
  (goto-char (point-max))
  (insert text))

(defun tuned-async-eshell--remember (line)
  (unless (or (string-blank-p line)
              (equal line (car tuned-async-eshell--history)))
    (push line tuned-async-eshell--history)
    (when tuned-async-eshell-history-file
      (let ((coding-system-for-write 'utf-8-unix))
        (write-region (concat line "\n") nil tuned-async-eshell-history-file
                      t 'silent)))))

(defun tuned-async-eshell--type-to (process line)
  "Give LINE, of any length, to PROCESS."
  ;; A terminal holds only about a thousand bytes of an unfinished line;
  ;; the end-of-input key in the middle of a line hands over what it holds.
  (let ((from 0) (end (length line)))
    (when (process-tty-name process)
      (while (> (- end from) 200)
        (process-send-string process (substring line from (+ from 200)))
        (process-send-string process "\C-d")
        (setq from (+ from 200))))
    (process-send-string process (concat (substring line from) "\n"))))

(defun tuned-async-eshell-send ()
  "Run the input, or give it to the program that is running."
  (interactive)
  (let ((line (tuned-async-eshell--input-string)))
    (delete-region tuned-async-eshell--input (point-max))
    (goto-char (point-max))
    (setq tuned-async-eshell--history-at -1)
    (if (process-live-p tuned-async-eshell--process)
        (tuned-async-eshell--type-to tuned-async-eshell--process line)
      (tuned-async-eshell--remember line)
      (if (string-blank-p line)
          (unless (tuned-async-eshell--state-running tuned-async-eshell--state)
            (tuned-async-eshell--insert-transcript
             (concat (tuned-async-eshell--prompt-string default-directory) "\n")))
        (tuned-async-eshell--event `(submit ,line))))))

(defun tuned-async-eshell-interrupt ()
  "Stop the running command and drop what was typed ahead."
  (interactive)
  (setq tuned-async-eshell--chain nil)
  (cond
   ;; The program alone: the worker is idle and keeps what it knows.
   ((process-live-p tuned-async-eshell--process)
    (tuned-async-eshell--kill-program)
    (tuned-async-eshell--event '(stop interrupted)))
   ((tuned-async-eshell--state-running tuned-async-eshell--state)
    (tuned-async-eshell--kill-worker)
    (tuned-async-eshell--event '(stop interrupted))
    (tuned-async-eshell--insert-transcript
     (tuned-async-eshell--note
      "the worker Emacs was stopped; its variables and aliases are lost\n"))))
  (delete-region tuned-async-eshell--input (point-max)))

(defun tuned-async-eshell-quit ()
  "Delete the next character; with no input, end a program's input.
With neither, close the shell."
  (interactive)
  (cond
   ((not (string-empty-p (tuned-async-eshell--input-string)))
    (delete-char 1))
   ((process-live-p tuned-async-eshell--process)
    (process-send-eof tuned-async-eshell--process))
   ;; A panel shows its next tab; any other window goes with the shell.
   ((window-parameter nil 'tuned-panel) (kill-buffer))
   (t (quit-window t))))

(defun tuned-async-eshell-beginning-of-line ()
  "Go to the start of the input."
  (interactive)
  (if (>= (point) tuned-async-eshell--input)
      (goto-char tuned-async-eshell--input)
    (beginning-of-line)))

(defun tuned-async-eshell-previous-input (n)
  "Show the Nth older command that starts as the input did."
  (interactive "p")
  ;; A walk begins: what is typed now is what the commands must start with.
  (unless (and (>= tuned-async-eshell--history-at 0)
               (equal (tuned-async-eshell--input-string)
                      (nth tuned-async-eshell--history-at
                           tuned-async-eshell--history)))
    (setq tuned-async-eshell--history-at -1
          tuned-async-eshell--history-prefix
          (tuned-async-eshell--input-string)))
  (let ((at tuned-async-eshell--history-at)
        (step (if (< n 0) -1 1))
        (left (abs n))
        (last (1- (length tuned-async-eshell--history))))
    (while (> left 0)
      (let ((next (+ at step)))
        (while (and (<= 0 next last)
                    (not (string-prefix-p tuned-async-eshell--history-prefix
                                          (nth next tuned-async-eshell--history))))
          (setq next (+ next step)))
        (cond
         ((<= 0 next last) (setq at next left (1- left)))
         ;; Newer than the newest: back to what was typed.
         ((< next 0) (setq at -1 left 0))
         (t (setq left 0)))))
    (setq tuned-async-eshell--history-at at)
    (tuned-async-eshell--replace-input
     (if (< at 0)
         tuned-async-eshell--history-prefix
       (nth at tuned-async-eshell--history)))))

(defun tuned-async-eshell-next-input (n)
  "Show the Nth newer command."
  (interactive "p")
  (tuned-async-eshell-previous-input (- n)))

(defun tuned-async-eshell-up (n)
  "At the prompt, show an older command; in the output, move up N lines."
  (interactive "p")
  (if (>= (point) tuned-async-eshell--input)
      (tuned-async-eshell-previous-input n)
    (forward-line (- n))))

(defun tuned-async-eshell-down (n)
  "At the prompt, show a newer command; in the output, move down N lines."
  (interactive "p")
  (if (>= (point) tuned-async-eshell--input)
      (tuned-async-eshell-next-input n)
    (forward-line n)))

(defun tuned-async-eshell-history-search ()
  "Choose an older command."
  (interactive)
  (tuned-async-eshell--replace-input
   (completing-read "History: " tuned-async-eshell--history nil nil
                    (tuned-async-eshell--input-string))))

(defun tuned-async-eshell--complete-file ()
  "Complete the file name before point."
  (when (>= (point) tuned-async-eshell--input)
    (let ((start (save-excursion
                   (skip-chars-backward "^ \t\n|;&<>" tuned-async-eshell--input)
                   (point))))
      (list start (point) #'completion-file-name-table
            :exclusive 'no))))

(defvar eshell-history-file-name)

(defun tuned-async-eshell--read-history (file)
  "Return the commands in FILE, newest first."
  (and file
       (file-readable-p file)
       (with-temp-buffer
         (let ((coding-system-for-read 'utf-8))
           (insert-file-contents file))
         (nreverse (split-string (buffer-string) "\n" t)))))

(defun tuned-async-eshell--load-history ()
  "The commands typed here, then those eshell kept."
  (and tuned-async-eshell-history-file
       (delete-dups
        (append (tuned-async-eshell--read-history
                 tuned-async-eshell-history-file)
                (tuned-async-eshell--read-history
                 (if (bound-and-true-p eshell-history-file-name)
                     eshell-history-file-name
                   (locate-user-emacs-file "eshell/history")))))))

(defvar-keymap tuned-async-eshell-mode-map
  :doc "Keys of `tuned-async-eshell-mode'."
  "RET" #'tuned-async-eshell-send
  "<return>" #'tuned-async-eshell-send
  "C-c C-c" #'tuned-async-eshell-interrupt
  "C-d" #'tuned-async-eshell-quit
  "C-a" #'tuned-async-eshell-beginning-of-line
  "C-r" #'tuned-async-eshell-history-search
  "M-p" #'tuned-async-eshell-previous-input
  "M-n" #'tuned-async-eshell-next-input
  "<up>" #'tuned-async-eshell-up
  "<down>" #'tuned-async-eshell-down
  "TAB" #'completion-at-point)

(defun tuned-async-eshell--help-or-type (help)
  "What `?' does: type it in the input, run HELP anywhere else."
  (if (and (derived-mode-p 'tuned-async-eshell-mode)
           (>= (point) tuned-async-eshell--input))
      #'self-insert-command
    help))

(tuned-help-bind tuned-async-eshell-mode-map)
(keymap-set tuned-async-eshell-mode-map "?"
            '(menu-item "" tuned-help
                        :filter tuned-async-eshell--help-or-type))

(define-derived-mode tuned-async-eshell-mode fundamental-mode "Async-Eshell"
  "A shell whose eshell commands run in a child Emacs."
  :group 'tuned-async-eshell
  (setq tuned-async-eshell--state
        (tuned-async-eshell--state-make :directory default-directory)
        tuned-async-eshell--transcript-end (copy-marker (point-min))
        tuned-async-eshell--input (copy-marker (point-min))
        tuned-async-eshell--history (tuned-async-eshell--load-history))
  (add-hook 'completion-at-point-functions
            #'tuned-async-eshell--complete-file nil t)
  (add-hook 'kill-buffer-hook #'tuned-async-eshell--stop-processes nil t))

(declare-function evil-define-key* "evil-core")
(declare-function evil-set-initial-state "evil-core")
(defvar evil-window-map)
(with-eval-after-load 'evil
  (evil-set-initial-state 'tuned-async-eshell-mode 'insert)
  (evil-define-key* '(insert normal) tuned-async-eshell-mode-map
    (kbd "RET") #'tuned-async-eshell-send
    (kbd "<return>") #'tuned-async-eshell-send
    (kbd "s-<return>") #'tuned-async-eshell-send
    (kbd "C-c C-c") #'tuned-async-eshell-interrupt
    (kbd "C-r") #'tuned-async-eshell-history-search)
  (evil-define-key* 'insert tuned-async-eshell-mode-map
    (kbd "C-d") #'tuned-async-eshell-quit
    (kbd "C-a") #'tuned-async-eshell-beginning-of-line
    (kbd "C-k") #'kill-line
    (kbd "<f1>") #'evil-force-normal-state ; F1 acts like ESC, as in eshell
    (kbd "<up>") #'tuned-async-eshell-up
    (kbd "<down>") #'tuned-async-eshell-down
    ;; C-w goes to other windows here too, as in normal state.  Deleting the
    ;; word before point would run into the read-only prompt.
    (kbd "C-w") 'evil-window-map
    (kbd "TAB") #'completion-at-point))

;;; The shell as a tool of the side panel

(declare-function tuned-panel-pin "tuned-panel" (buffer role label))
(declare-function tuned-panel-show "tuned-panel" (buffer &optional select))
(defvar tuned-panel-mode)

(defun tuned-async-eshell--of-folder (directory)
  "Return a shell whose working directory is DIRECTORY, or nil."
  (let ((folder (file-name-as-directory (expand-file-name directory))))
    (seq-find
     (lambda (buffer)
       (with-current-buffer buffer
         (and (derived-mode-p 'tuned-async-eshell-mode)
              (equal folder (file-name-as-directory
                             (expand-file-name default-directory))))))
     (buffer-list))))

(defun tuned-async-eshell--make (directory)
  "Return a new shell in DIRECTORY, its worker starting."
  (let ((buffer (generate-new-buffer
                 (format "*async-eshell: %s*"
                         (file-name-nondirectory
                          (directory-file-name directory))))))
    (with-current-buffer buffer
      (setq default-directory directory)
      (tuned-async-eshell-mode)
      (tuned-async-eshell--draw-prompt)
      (goto-char (point-max))
      ;; Ready before the first command is typed.
      (tuned-async-eshell--start-worker))
    buffer))

;;;###autoload
(defun tuned-async-eshell (&optional new)
  "Show the async shell of the current folder, making one when there is none.
With NEW, a prefix argument, always make one.  With `tuned-panel-mode' on
the shell is a tab of the side panel, as `tuned-eshell' makes one."
  (interactive "P")
  (let ((buffer (or (and (not new)
                         (tuned-async-eshell--of-folder default-directory))
                    (tuned-async-eshell--make default-directory))))
    (if (not (bound-and-true-p tuned-panel-mode))
        (pop-to-buffer buffer)
      ;; No label: the tab names the shell after its folder.
      (tuned-panel-pin buffer 'eshell nil)
      (tuned-panel-show buffer t))
    buffer))

(provide 'tuned-async-eshell)
;;; tuned-async-eshell.el ends here
