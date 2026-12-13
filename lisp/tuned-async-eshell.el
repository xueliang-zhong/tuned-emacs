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
;; restarted worker has lost its variables and aliases.

;;; Code:

(require 'cl-lib)
(require 'seq)
(require 'subr-x)
(require 'tuned-help) ; the ? key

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
          (delete-region (point-min) (point)))))
    (when following
      (goto-char (point-max))
      (dolist (window (get-buffer-window-list nil nil t))
        (set-window-point window (point-max))))))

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
       (tuned-async-eshell--insert-transcript
        (concat (propertize (tuned-async-eshell--prompt-string directory)
                            'face 'tuned-async-eshell-prompt)
                line "\n"))
       (tuned-async-eshell--execute id directory line))
      (`(append ,_ ,text)
       (tuned-async-eshell--insert-transcript text))
      ;; After the process filter returns: the command may read from the
      ;; minibuffer, as `fzf' does.
      (`(defer) (tuned-async-eshell--later '(fire)))
      (`(run ,name ,args ,directory)
       (condition-case err
           (tuned-async-eshell--call name args directory)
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

(defun tuned-async-eshell--parse (line)
  "Return (NAMES LISP PIPE) for LINE.
NAMES are the command words, one for each command that `;', `&&', `||', `&'
or `|' separates, quoted text aside."
  (let ((segment "") segments quote pipe (i 0) (end (length line)))
    (while (< i end)
      (let ((char (aref line i))
            (next (and (< (1+ i) end) (aref line (1+ i))))
            (previous (and (> i 0) (aref line (1- i)))))
        (cond
         (quote
          (when (eq char quote) (setq quote nil))
          (setq segment (concat segment (string char))))
         ((memq char '(?\" ?\'))
          (setq quote char segment (concat segment (string char))))
         ((or (eq char ?\;) (eq char ?\n)
              ;; Not the `&' of `2>&1'.
              (and (eq char ?&) (not (eq previous ?>)) (not (eq next ?>))))
          (push segment segments)
          (setq segment ""))
         ((eq char ?|)
          (push segment segments)
          (setq segment "")
          (if (eq next ?|) (setq i (1+ i)) (setq pipe t)))
         (t (when (memq char '(?< ?>)) (setq pipe t))
            (setq segment (concat segment (string char))))))
      (setq i (1+ i)))
    (push segment segments)
    (let ((lisp (and (string-match-p "\\$[({]" line) t))
          names)
      (dolist (text (nreverse segments))
        (let ((words (split-string text "[ \t<>]+" t)))
          ;; `VAR=x make': the command is `make'.
          (while (and words (string-match-p "\\`[[:alpha:]_][[:alnum:]_]*=" (car words)))
            (pop words))
          (when words
            (if (string-match-p "\\`[({]" (car words))
                (setq lisp t)
              (push (car words) names)))))
      (list (nreverse names) lisp pipe))))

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
    ;; Nothing to run, a comment say, is eshell's too.
    (or (and (not names) (not lisp))
        (eq 'worker (tuned-async-eshell--route
                     (mapcar (lambda (name)
                               (tuned-async-eshell--word name users))
                             names)
                     lisp pipe)))))

(defun tuned-async-eshell--execute (id directory line)
  "Run command ID, LINE, from DIRECTORY."
  (let ((epoch (tuned-async-eshell--state-epoch tuned-async-eshell--state))
        (words (split-string line "[ \t]+" t))
        ;; One look through the symbols for the whole line.
        (users (tuned-async-eshell--user-commands)))
    (cond
     ;; These act on this buffer.
     ((equal words '("clear"))
      (let ((inhibit-read-only t))
        (delete-region (point-min) tuned-async-eshell--transcript-end))
      (tuned-async-eshell--later `(done ,epoch ,id ,directory)))
     ((equal words '("exit"))
      (tuned-async-eshell--later 'exit))
     ((tuned-async-eshell--worker-line-p line users)
      (tuned-async-eshell--send
       `(run ,epoch ,id ,directory ,line
             ,(tuned-async-eshell--offered users))))
     (t (tuned-async-eshell--spawn epoch id directory line)))))

(defun tuned-async-eshell--later (event)
  "Apply EVENT once the current step is over."
  (let ((buffer (current-buffer)))
    (run-at-time 0 nil (lambda ()
                         (when (buffer-live-p buffer)
                           (if (eq event 'exit)
                               (kill-buffer buffer)
                             (with-current-buffer buffer
                               (tuned-async-eshell--event event))))))))

(defun tuned-async-eshell--spawn (epoch id directory line)
  "Start LINE here as command ID of EPOCH, in DIRECTORY."
  (let ((buffer (current-buffer))
        (default-directory directory)
        (process-environment (append '("TERM=dumb" "PAGER=cat" "GIT_PAGER=cat")
                                     process-environment)))
    (condition-case err
        (setq tuned-async-eshell--process
              (make-process
               :name "tuned-async-eshell"
               :buffer nil
               :noquery t
               :connection-type 'pty
               :command (list shell-file-name shell-command-switch line)
               :filter
               (lambda (_ text)
                 (when (buffer-live-p buffer)
                   (with-current-buffer buffer
                     (tuned-async-eshell--event
                      `(output ,epoch ,id
                               ,(string-replace "\r" "" text))))))
               :sentinel
               (lambda (process _)
                 (when (and (memq (process-status process) '(exit signal))
                            (buffer-live-p buffer))
                   (with-current-buffer buffer
                     (when (eq process tuned-async-eshell--process)
                       (setq tuned-async-eshell--process nil))
                     (tuned-async-eshell--event
                      `(done ,epoch ,id ,directory)))))))
      (error
       (tuned-async-eshell--later
        `(output ,epoch ,id ,(concat (error-message-string err) "\n")))
       (tuned-async-eshell--later `(done ,epoch ,id ,directory))))))

;;; The worker

(defun tuned-async-eshell--start-worker ()
  "Start this shell's child Emacs."
  (let* ((buffer (current-buffer))
         (pending "")
         (process-environment (cons "TUNED_WORKER=1" process-environment))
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
    (`(done ,epoch ,id ,directory ,_status)
     (tuned-async-eshell--event `(done ,epoch ,id ,directory)))
    (`(visit ,epoch ,id ,kind ,path)
     ;; Only for the command that runs now, and only these two things.
     (when (tuned-async-eshell--current-p tuned-async-eshell--state epoch id)
       (pcase kind
         ('file (find-file-other-window path))
         ('directory (dired-other-window path)))))
    (`(call ,epoch ,id ,name ,args ,directory)
     (tuned-async-eshell--event
      `(call ,epoch ,id ,name ,(tuned-async-eshell--offered)
             ,args ,directory)))))

(defun tuned-async-eshell--stop-processes ()
  "Kill the worker and the program of this shell."
  (let ((worker tuned-async-eshell--worker)
        (process tuned-async-eshell--process))
    (setq tuned-async-eshell--worker nil
          tuned-async-eshell--process nil)
    (when (process-live-p worker) (delete-process worker))
    (when (process-live-p process) (delete-process process))))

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

(defun tuned-async-eshell-send ()
  "Run the input, or give it to the program that is running."
  (interactive)
  (let ((line (tuned-async-eshell--input-string)))
    (delete-region tuned-async-eshell--input (point-max))
    (goto-char (point-max))
    (setq tuned-async-eshell--history-at -1)
    (if (process-live-p tuned-async-eshell--process)
        (process-send-string tuned-async-eshell--process (concat line "\n"))
      (tuned-async-eshell--remember line)
      (if (string-blank-p line)
          (unless (tuned-async-eshell--state-running tuned-async-eshell--state)
            (tuned-async-eshell--insert-transcript
             (concat (tuned-async-eshell--prompt-string default-directory) "\n")))
        (tuned-async-eshell--event `(submit ,line))))))

(defun tuned-async-eshell-interrupt ()
  "Stop the running command and drop what was typed ahead."
  (interactive)
  (tuned-async-eshell--stop-processes)
  (tuned-async-eshell--event '(stop interrupted))
  (delete-region tuned-async-eshell--input (point-max)))

(defun tuned-async-eshell-quit ()
  "Delete the next character, or close the shell when there is no input."
  (interactive)
  (cond
   ((not (string-empty-p (tuned-async-eshell--input-string)))
    (delete-char 1))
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
