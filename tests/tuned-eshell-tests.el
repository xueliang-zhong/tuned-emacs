;;; tuned-eshell-tests.el --- tests for tuned-eshell -*- lexical-binding: t; -*-

;; Run: emacs --batch -Q -L tuned-emacs/lisp -L tuned-emacs/tests \
;;        -l tuned-emacs/tests/tuned-eshell-tests.el \
;;        -f ert-run-tests-batch-and-exit

(require 'ert)
(require 'eshell)
(require 'em-hist)
(require 'tuned-eshell)

(defun tuned-eshell-tests-bytes (&rest parts)
  "Concatenate PARTS, strings and byte lists, into a raw-byte string."
  (apply #'concat
         (mapcar (lambda (part)
                   (if (stringp part)
                       (encode-coding-string part 'utf-8-unix)
                     (apply #'unibyte-string part)))
                 parts)))

(defun tuned-eshell-tests-write (file bytes &optional append)
  "Write raw BYTES to FILE, with no newline conversion on any system."
  (let ((coding-system-for-write 'no-conversion))
    (write-region bytes nil file append 'silent)))

(defmacro tuned-eshell-tests-with-history (var &rest body)
  "Run BODY with VAR a fresh zsh history file and no zsh state read yet."
  (declare (indent 1))
  `(let* ((dir (make-temp-file "tuned-eshell-" t))
          (,var (expand-file-name "zsh_history" dir))
          (tuned-eshell-zsh-history t)
          (tuned-eshell-zsh-history-file ,var)
          (tuned-eshell--zsh-entries nil)
          (tuned-eshell--zsh-state nil)
          (tuned-eshell--zsh-generation 0))
     (unwind-protect (progn ,@body)
       (delete-directory dir t))))

;;; Parsing

(ert-deftest tuned-eshell-parse-extended-format ()
  "EXTENDED_HISTORY timestamps are dropped, the command is kept."
  (let ((parsed (tuned-eshell-zsh-parse
                 (tuned-eshell-tests-bytes
                  ": 1608729051:0;git status\n: 1608729060:3;make -j8\n"))))
    (should (equal '("git status" "make -j8") (car parsed)))
    (should (= (cdr parsed) (length ": 1608729051:0;git status\n: 1608729060:3;make -j8\n")))))

(ert-deftest tuned-eshell-parse-plain-format ()
  "A history without timestamps has one command per line."
  (should (equal '("ls -la" "cd /tmp")
                 (car (tuned-eshell-zsh-parse
                       (tuned-eshell-tests-bytes "ls -la\ncd /tmp\n"))))))

(ert-deftest tuned-eshell-parse-joins-multiline-commands ()
  "A backslash before a newline continues the command on the next line."
  (should (equal '("for f in *; do\necho $f\ndone" "pwd")
                 (car (tuned-eshell-zsh-parse
                       (tuned-eshell-tests-bytes
                        ": 1:0;for f in *; do\\\necho $f\\\ndone\n: 2:0;pwd\n"))))))

(ert-deftest tuned-eshell-parse-drops-trailing-whitespace-and-blanks ()
  "A pasted trailing newline or space is not part of the entry."
  (should (equal '("just smoke")
                 (car (tuned-eshell-zsh-parse
                       (tuned-eshell-tests-bytes
                        ": 1:0;just smoke  \\\n\n: 2:0;   \n"))))))

(ert-deftest tuned-eshell-parse-unmetafies-non-ascii ()
  "zsh's Meta byte is undone before the text is decoded as UTF-8."
  ;; 日 is E6 97 A5; zsh writes 0x97 as 0x83 then 0x97 XOR 0x20 = 0xB7.
  (should (equal '("vim 日知录")
                 (car (tuned-eshell-zsh-parse
                       (tuned-eshell-tests-bytes
                        ": 1:0;vim " '(#xe6 #x83 #xb7 #xa5) "知录\n"))))))

(ert-deftest tuned-eshell-parse-leaves-an-incomplete-entry ()
  "An entry zsh is still writing is neither returned nor consumed."
  (let ((parsed (tuned-eshell-zsh-parse
                 (tuned-eshell-tests-bytes ": 1:0;ls\n: 2:0;echo a\\\nb"))))
    (should (equal '("ls") (car parsed)))
    (should (= (cdr parsed) (length ": 1:0;ls\n")))))

(ert-deftest tuned-eshell-parse-skips-a-partial-first-entry ()
  "Read from the middle of the file, the cut entry is skipped."
  (should (equal '("pwd")
                 (car (tuned-eshell-zsh-parse
                       (tuned-eshell-tests-bytes "tail of x\\\nmore\n: 2:0;pwd\n")
                       t)))))

;;; Reading the file

(ert-deftest tuned-eshell-refresh-reads-and-appends ()
  "The first read takes the file; later reads take only what zsh appended."
  (tuned-eshell-tests-with-history file
    (tuned-eshell-tests-write file (tuned-eshell-tests-bytes ": 1:0;one\n: 2:0;two\n"))
    (should (tuned-eshell-zsh-history-refresh))
    (should (equal '("two" "one") tuned-eshell--zsh-entries))
    (should-not (tuned-eshell-zsh-history-refresh))
    (tuned-eshell-tests-write file (tuned-eshell-tests-bytes ": 3:0;three\n") t)
    (should (tuned-eshell-zsh-history-refresh))
    (should (equal '("three" "two" "one") tuned-eshell--zsh-entries))))

(ert-deftest tuned-eshell-refresh-waits-for-a-complete-entry ()
  "Half an entry is read once zsh has finished writing it."
  (tuned-eshell-tests-with-history file
    (tuned-eshell-tests-write file (tuned-eshell-tests-bytes ": 1:0;one\n: 2:0;tw"))
    (tuned-eshell-zsh-history-refresh)
    (should (equal '("one") tuned-eshell--zsh-entries))
    (tuned-eshell-tests-write file (tuned-eshell-tests-bytes "o\n") t)
    (tuned-eshell-zsh-history-refresh)
    (should (equal '("two" "one") tuned-eshell--zsh-entries))))

(ert-deftest tuned-eshell-refresh-notices-a-rewritten-file ()
  "When zsh rewrites the file, even to a larger one, it is read again."
  (tuned-eshell-tests-with-history file
    (tuned-eshell-tests-write file (tuned-eshell-tests-bytes ": 1:0;one\n"))
    (tuned-eshell-zsh-history-refresh)
    (tuned-eshell-tests-write file (tuned-eshell-tests-bytes ": 5:0;alpha\n: 6:0;beta\n"))
    (should (tuned-eshell-zsh-history-refresh))
    (should (equal '("beta" "alpha") tuned-eshell--zsh-entries))))

(ert-deftest tuned-eshell-refresh-reads-only-the-tail ()
  "At most `tuned-eshell-zsh-history-max-bytes' are read, from the end."
  (tuned-eshell-tests-with-history file
    (tuned-eshell-tests-write file (tuned-eshell-tests-bytes
                                    ": 1:0;first-long-command\n: 2:0;b\n: 3:0;c\n"))
    (let ((tuned-eshell-zsh-history-max-bytes 20))
      (tuned-eshell-zsh-history-refresh))
    (should (equal '("c" "b") tuned-eshell--zsh-entries))))

(ert-deftest tuned-eshell-refresh-without-a-file ()
  "No zsh history is not an error, and forgets what was read."
  (tuned-eshell-tests-with-history file
    (should-not (tuned-eshell-zsh-history-refresh))
    (tuned-eshell-tests-write file (tuned-eshell-tests-bytes ": 1:0;one\n"))
    (tuned-eshell-zsh-history-refresh)
    (delete-file file)
    (should (tuned-eshell-zsh-history-refresh))
    (should-not tuned-eshell--zsh-entries)))

;;; Merging

(ert-deftest tuned-eshell-merge-keeps-each-entry-at-its-newest-place ()
  "Session beats eshell's file, which beats zsh; duplicates appear once."
  (let ((merged (tuned-eshell-merge-history '("make" "ls")
                                            '("cd /tmp" "make")
                                            '("ls" "git status" "cd /tmp")
                                            100)))
    (should (equal '("git status" "cd /tmp" "ls" "make") (car merged)))
    (should (= 2 (cdr merged)))))

(ert-deftest tuned-eshell-merge-respects-the-size ()
  "Only the newest SIZE entries are kept."
  (let ((merged (tuned-eshell-merge-history '("s") nil '("c" "b" "a") 3)))
    (should (equal '("b" "c" "s") (car merged)))
    (should (= 1 (cdr merged)))))

(ert-deftest tuned-eshell-merge-counts-repeated-session-entries-once ()
  "A command run twice this session is one new entry, not two."
  (should (= 2 (cdr (tuned-eshell-merge-history '("ls" "pwd" "ls") nil nil 10)))))

(defun tuned-eshell-tests--merge-reference (session own zsh size)
  "The merge as it was before the zsh list was cached, for comparison."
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

(ert-deftest tuned-eshell-merge-matches-the-reference-with-the-cache ()
  "The cached zsh path gives the same list as the plain merge, duplicates and size included."
  (let ((zsh '("ls" "git status" "cd /tmp" "ls" "make" "cd /tmp" "a" "b" "c")))
    (dolist (size '(1 3 5 9 20))
      (dolist (session '(nil ("make" "ls") ("x" "x" "y")))
        (dolist (own '(nil ("cd /tmp" "make") ("ls")))
          (should (equal (tuned-eshell-tests--merge-reference session own zsh size)
                         (tuned-eshell-merge-history session own zsh size))))))))

(ert-deftest tuned-eshell-zsh-unique-is-reused-for-the-same-list ()
  "The de-duplicated zsh list is computed once per list object, not once per merge."
  (let ((tuned-eshell--zsh-unique nil)
        (zsh (list "a" "b" "a")))
    (let ((first (tuned-eshell--unique-zsh zsh)))
      (should (eq first (tuned-eshell--unique-zsh zsh)))
      (should (equal '("a" "b") first))
      (let ((other (list "a" "b" "a")))
        (should-not (eq first (tuned-eshell--unique-zsh other)))))))

(ert-deftest tuned-eshell-merge-cache-matches-a-fresh-merge ()
  "A cached merge is the merge of the same inputs, and a changed input is merged again."
  (let* ((tuned-eshell--merge-cache nil)
         (zsh (list "ls" "make" "ls" "cd /tmp"))
         (own (list "make"))
         (first (tuned-eshell--merge-cached nil own zsh 10)))
    (should (equal first (tuned-eshell-merge-history nil own zsh 10)))
    (should (eq first (tuned-eshell--merge-cached nil own zsh 10)))
    (should (equal (tuned-eshell-merge-history '("new") own zsh 10)
                   (tuned-eshell--merge-cached '("new") own zsh 10)))
    (should (equal (tuned-eshell-merge-history '("new") own zsh 2)
                   (tuned-eshell--merge-cached '("new") own zsh 2)))))

;;; In an eshell buffer

(defmacro tuned-eshell-tests-with-eshell (history-file &rest body)
  "Run BODY in a fresh eshell buffer whose history file is HISTORY-FILE."
  (declare (indent 1))
  `(let* ((eshell-directory-name (file-name-directory ,history-file))
          (eshell-history-file-name ,history-file)
          (eshell-history-size 100)
          (eshell-hist-ignoredups t)
          (eshell-history-append nil)
          (buffer (generate-new-buffer "*tuned-eshell-test*")))
     (unwind-protect
         (with-current-buffer buffer
           (let ((default-directory eshell-directory-name))
             (eshell-mode))
           ,@body)
       (let ((kill-buffer-query-functions nil))
         (kill-buffer buffer)))))

(defun tuned-eshell-tests-run (command)
  "Run COMMAND at the eshell prompt and wait for it."
  (goto-char (point-max))
  (insert command)
  (eshell-send-input)
  (with-timeout (5 (error "Command did not finish: %s" command))
    (while eshell-foreground-command
      (accept-process-output nil 0.05))))

(ert-deftest tuned-eshell-buffer-has-the-zsh-history ()
  "M-p finds zsh commands; eshell's own history is newer than zsh's."
  (tuned-eshell-tests-with-history zsh
    (let ((own (expand-file-name "eshell-history" (file-name-directory zsh))))
      (tuned-eshell-tests-write zsh (tuned-eshell-tests-bytes ": 1:0;from-zsh\n: 2:0;shared\n"))
      (tuned-eshell-tests-write own (tuned-eshell-tests-bytes "shared\nfrom-eshell\n"))
      (tuned-eshell-tests-with-eshell own
        (should (equal '("from-eshell" "shared" "from-zsh")
                       (ring-elements eshell-history-ring)))))))

(ert-deftest tuned-eshell-buffer-never-writes-zsh-entries ()
  "Only this session's commands reach eshell's history file."
  (tuned-eshell-tests-with-history zsh
    (let ((own (expand-file-name "eshell-history" (file-name-directory zsh))))
      (tuned-eshell-tests-write zsh (tuned-eshell-tests-bytes ": 1:0;from-zsh\n"))
      (tuned-eshell-tests-write own (tuned-eshell-tests-bytes "old-eshell\n"))
      (tuned-eshell-tests-with-eshell own
        (tuned-eshell-tests-run "echo hello")
        (eshell-write-history nil eshell-history-append)
        (with-temp-buffer
          (insert-file-contents own)
          ;; Windows writes CR LF; compare the lines, not the line endings.
          (should (equal "old-eshell\necho hello\n"
                         (string-replace "\r" "" (buffer-string)))))))))

(ert-deftest tuned-eshell-buffer-picks-up-new-zsh-commands ()
  "A command typed in zsh is in the ring after the next eshell command."
  (tuned-eshell-tests-with-history zsh
    (let ((own (expand-file-name "eshell-history" (file-name-directory zsh))))
      (tuned-eshell-tests-write zsh (tuned-eshell-tests-bytes ": 1:0;first\n"))
      (tuned-eshell-tests-with-eshell own
        (tuned-eshell-tests-write zsh (tuned-eshell-tests-bytes ": 2:0;typed-in-zsh\n") t)
        (tuned-eshell-tests-run "echo hello")
        (should (equal '("echo hello" "typed-in-zsh" "first")
                       (ring-elements eshell-history-ring)))
        ;; The zsh entry did not count as this session's.
        (should (= 1 eshell-hist--new-items))))))

(ert-deftest tuned-eshell-buffer-trims-carriage-returns-of-its-history ()
  "A history file with CR LF line ends, as Windows writes it, gives clean entries."
  (tuned-eshell-tests-with-history zsh
    (let ((own (expand-file-name "eshell-history" (file-name-directory zsh))))
      (tuned-eshell-tests-write own (tuned-eshell-tests-bytes "open https://x\177\r\nls\r\n"))
      (tuned-eshell-tests-with-eshell own
        (should (equal '("ls" "open https://x")
                       (ring-elements eshell-history-ring)))
        (should-not (seq-some (lambda (e) (string-search "\r" e))
                              (ring-elements eshell-history-ring)))))))

(ert-deftest tuned-eshell-buffer-trims-its-own-history ()
  "A trailing newline saved in eshell's file does not come back."
  (tuned-eshell-tests-with-history zsh
    (let ((own (expand-file-name "eshell-history" (file-name-directory zsh))))
      ;; Eshell writes a newline inside an entry as DEL.
      (tuned-eshell-tests-write own (tuned-eshell-tests-bytes "open https://x\177\nls\n"))
      (tuned-eshell-tests-with-eshell own
        (should (equal '("ls" "open https://x")
                       (ring-elements eshell-history-ring)))))))

(provide 'tuned-eshell-tests)
;;; tuned-eshell-tests.el ends here
