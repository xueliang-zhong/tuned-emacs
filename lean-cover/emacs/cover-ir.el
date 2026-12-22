;;; cover-ir.el --- extract and query the IR of lisp/ -*- lexical-binding: t; -*-

;; Commentary:
;; Runs cover-worker.el on every file and answers questions about the graph of
;; blocks of a function.  A function is the plist that the worker wrote, with
;; :file added.

;;; Code:

(require 'cl-lib)
(require 'seq)
(require 'subr-x)

(defconst cover-emacs-version "31.1"
  "The version of Emacs whose compiler is read.  Its IR is not stable.")

(defconst cover-packages '(counsel ivy orderless swiper)
  "Packages that lisp/ requires and that need not be installed here.
None of their macros is used at the top level of a compiled file; a call to
one would appear as a function that does not exist, see the rule `callee'.")

(defconst cover-skipped '("tuned-autoloads.el")
  "Files that are not compiled: they say `no-byte-compile'.")

(defvar cover-dir
  (expand-file-name "../" (file-name-directory (or load-file-name
                                                   buffer-file-name)))
  "The directory of lean-cover.")

(defvar cover-worker (expand-file-name "emacs/cover-worker.el" cover-dir)
  "The program that reads the IR of one file.")

(defvar cover-lisp-dir (expand-file-name "../lisp/" cover-dir)
  "The directory of the Lisp to cover.")

(defvar cover-build-dir (expand-file-name ".build/" cover-dir)
  "Where what can be made again is kept.")

(defvar cover-functions nil "Every function of the Lisp, in order.")
(defvar cover-files nil "The plists the worker wrote, without the functions.")
(defvar cover-variables nil
  "Hash table from a variable that a file of lisp/ gives a value to the files.")
(defvar cover-requires nil
  "Alist from a file of lisp/ to those it requires when it is loaded.")
(defvar cover-index nil "Hash table from the name of a function to its plist.")

;; ============================================================
;; Extraction
;; ============================================================
(defun cover-sources ()
  "Return the Lisp files to read, sorted by name."
  (seq-remove (lambda (file)
                (member (file-name-nondirectory file) cover-skipped))
              (directory-files cover-lisp-dir t "\\`[^.].*\\.el\\'")))

(defun cover--digest ()
  "Return a hash of all that the IR depends on."
  (with-temp-buffer
    (set-buffer-multibyte nil)
    (insert emacs-version)
    (dolist (file (append (cover-sources)
                          (list cover-worker)))
      (insert "\n" (file-name-nondirectory file) "\n")
      (insert-file-contents-literally file nil nil nil)
      (goto-char (point-max)))
    (secure-hash 'sha256 (current-buffer))))

(defun cover--run-workers (sources from to)
  "Read SOURCES, copied to the directory FROM, into the directory TO.
Each file gets an Emacs of its own, so the order cannot matter."
  (let* ((queue sources) (running 0) (failed nil)
         (most (max 1 (min 8 (num-processors))))
         ;; Not relative to the home that is about to change.
         (default-directory from)
         (process-environment
          (cons (concat "HOME=" (expand-file-name "home" from))
                process-environment)))
    (make-directory (expand-file-name "home" from) t)
    (while (or queue (> running 0))
      (while (and queue (< running most))
        (let* ((name (file-name-nondirectory (pop queue)))
               (buffer (generate-new-buffer (concat " *cover " name "*"))))
          (cl-incf running)
          (make-process
           :name name :buffer buffer :noquery t :connection-type 'pipe
           :command
           (list (expand-file-name invocation-name invocation-directory)
                 "-Q" "--batch" "-L" (expand-file-name "lisp" from)
                 "--eval" "(setq native-comp-jit-compilation nil)"
                 "-l" cover-worker "--eval"
                 (format "(cover-worker %S %S)"
                         (expand-file-name (concat "lisp/" name) from)
                         (expand-file-name name to)))
           :sentinel
           (lambda (process _event)
             (unless (process-live-p process)
               (cl-decf running)
               (unless (and (eq (process-exit-status process) 0)
                            (file-exists-p (expand-file-name name to)))
                 (push (format "%s:\n%s" name
                               (with-current-buffer buffer (buffer-string)))
                       failed))
               (kill-buffer buffer))))))
      (accept-process-output nil 0.05))
    (when failed
      (error "Cannot read the IR of %s" (string-join (sort failed #'string<)
                                                     "\n")))))

(defun cover-extract ()
  "Bring the IR in `cover-build-dir' up to date and return its directory."
  (unless (string-prefix-p cover-emacs-version emacs-version)
    (error "The IR is read from Emacs %s; this is %s" cover-emacs-version
           emacs-version))
  (let* ((digest (cover--digest))
         (parent (expand-file-name "ir/" cover-build-dir))
         (to (expand-file-name (concat digest "/") parent)))
    (unless (file-directory-p to)
      (let ((from (file-name-as-directory (make-temp-file "cover-" t)))
            (new (expand-file-name (format "new-%d/" (emacs-pid)) parent)))
        (unwind-protect
            (progn
              ;; Only sources: byte code from another commit may have other
              ;; macros, and compiling leaves files beside the source.
              (make-directory (expand-file-name "lisp" from))
              (dolist (file (directory-files cover-lisp-dir t
                                             "\\`[^.].*\\.el\\'"))
                (copy-file file (expand-file-name "lisp/" from)))
              (let ((version (expand-file-name "../VERSION" cover-lisp-dir)))
                (when (file-exists-p version)
                  (copy-file version from)))
              (make-directory new t)
              (cover--run-workers (cover-sources) from new)
              ;; The old IR is of no more use.
              (dolist (old (directory-files parent t "\\`[0-9a-f]+\\'"))
                (delete-directory old t))
              (rename-file (directory-file-name new) (directory-file-name to)))
          (delete-directory from t)
          (when (file-directory-p new) (delete-directory new t)))))
    to))

(defun cover-load ()
  "Extract if needed and set `cover-functions', `cover-files' and the index."
  (let ((directory (cover-extract)))
    (setq cover-functions nil cover-files nil
          cover-index (make-hash-table :test #'eq))
    (dolist (file (directory-files directory t "\\.el\\'"))
      (let ((data (with-temp-buffer
                    (let ((coding-system-for-read 'utf-8-unix))
                      (insert-file-contents file))
                    (read (current-buffer)))))
        (when-let* ((missing (seq-difference (plist-get data :missing)
                                             cover-packages)))
          (error "%s needs %S, which could not be loaded"
                 (plist-get data :file) missing))
        (push (list :file (plist-get data :file)
                    :toplevel (plist-get data :toplevel))
              cover-files)
        (dolist (function (plist-get data :functions))
          (setq function (append function
                                 (list :file (plist-get data :file))))
          (push function cover-functions)
          (when (gethash (plist-get function :name) cover-index)
            (error "Two functions are called %s" (plist-get function :name)))
          (puthash (plist-get function :name) function cover-index))))
    (cover--read-variables)
    (setq cover-functions (nreverse cover-functions)
          cover-files (nreverse cover-files))))

(defun cover--read-variables ()
  "Set `cover-variables' and `cover-requires' from the source."
  (setq cover-variables (make-hash-table :test #'eq) cover-requires nil)
  (dolist (source (cover-sources))
    (let ((file (file-name-nondirectory source)) (needs nil) form)
      (with-temp-buffer
        (insert-file-contents source)
        (while (setq form (condition-case nil (read (current-buffer))
                            (end-of-file nil)))
          (pcase form
            (`(,(or 'defvar 'defconst 'defcustom 'defvar-local) ,name ,_ . ,_)
             (push file (gethash name cover-variables)))
            (`(define-minor-mode ,name . ,_)
             (push file (gethash name cover-variables)))
            (`(require ',feature . ,_)
             (push (format "%s.el" feature) needs)))))
      (push (cons file needs) cover-requires))))

(defun cover-variable-loaded-p (name file)
  "Return non-nil when the variable NAME has a value once FILE is loaded."
  (or (boundp name)
      (let ((queue (list file)) seen found)
        (while (and queue (not found))
          (let ((next (pop queue)))
            (unless (member next seen)
              (push next seen)
              (setq found (member next (gethash name cover-variables))
                    queue (append (cdr (assoc next cover-requires)) queue)))))
        found)))

(defun cover-function (name)
  "Return the function NAME, a symbol, or signal an error."
  (or (gethash name cover-index)
      (error "No function `%s' in lisp/" name)))

;; ============================================================
;; The graph of blocks
;; ============================================================
(defun cover-successors (block)
  "Return the names of the blocks that BLOCK, as (NAME . INSNS), can go to."
  (pcase (car (last (cdr block)))
    (`(jump ,to) (list to))
    (`(cond-jump ,_ ,_ ,a ,b) (list a b))
    (`(cond-jump-narg-leq ,_ ,a ,b) (list a b))
    (`(push-handler ,_ ,_ ,a ,b) (list a b))
    (`(return ,_) nil)
    (last (error "Block %s ends with %S, which is no jump" (car block) last))))

(defun cover-predecessors (function)
  "Return an alist from each block of FUNCTION to those that go to it."
  (let ((blocks (plist-get function :blocks)))
    (mapcar (lambda (block)
              (cons (car block)
                    (mapcar #'car
                            (seq-filter
                             (lambda (b) (memq (car block) (cover-successors b)))
                             blocks))))
            blocks)))

(defun cover-components (nodes successors)
  "Return the strongly connected components of NODES, a component after those
it leads to.  SUCCESSORS returns the nodes after a node.  Tarjan's algorithm."
  (let ((max-lisp-eval-depth 100000)
        (index (make-hash-table :test #'eq)) (low (make-hash-table :test #'eq))
        (on-stack (make-hash-table :test #'eq)) (stack nil) (n 0) (result nil))
    (cl-labels
        ((visit (v)
           (puthash v n index) (puthash v n low) (cl-incf n)
           (push v stack) (puthash v t on-stack)
           (dolist (w (funcall successors v))
             (cond ((not (gethash w index))
                    (visit w)
                    (puthash v (min (gethash v low) (gethash w low)) low))
                   ((gethash w on-stack)
                    (puthash v (min (gethash v low) (gethash w index)) low))))
           (when (= (gethash v low) (gethash v index))
             (let (component w)
               (while (not (eq w v))
                 (setq w (pop stack))
                 (puthash w nil on-stack)
                 (push w component))
               (push component result)))))
      (dolist (v nodes)
        (unless (gethash v index) (visit v))))
    (nreverse result)))

(defun cover-loops (function)
  "Return the loops of FUNCTION as (HEADER . BLOCKS).
A header is a block that a later block of the search goes back to."
  (let* ((blocks (plist-get function :blocks))
         (components
          (cover-components (mapcar #'car blocks)
                            (lambda (b) (cover-successors (assq b blocks)))))
         (state (make-hash-table :test #'eq)) (headers nil)
         (max-lisp-eval-depth 100000))
    (cl-labels ((visit (b)
                  (puthash b 'open state)
                  (dolist (next (cover-successors (assq b blocks)))
                    (pcase (gethash next state)
                      ('nil (visit next))
                      ('open (cl-pushnew next headers))))
                  (puthash b 'done state)))
      (when blocks (visit (caar blocks))))
    (mapcar (lambda (header)
              (cons header (seq-find (lambda (c) (memq header c)) components)))
            (seq-filter (lambda (b) (memq b headers)) (mapcar #'car blocks)))))

;; ============================================================
;; Slots
;; ============================================================
(defun cover-uses (insn)
  "Return the slots that INSN reads."
  (let (slots)
    (cl-labels ((visit (x)
                  (pcase x
                    (`(slot ,n) (cl-pushnew n slots))
                    (`(,(or 'const 'function 'captured 'opaque) . ,_) nil)
                    ((pred consp) (mapc #'visit x)))))
      (pcase insn
        (`(,(or 'set 'setimm) ,_ ,source) (visit source))
        (`(,(or 'set-par-to-local 'set-args-to-local 'set-rest-args-to-local
                'fetch-handler)
           . ,_)
         nil)
        (_ (mapc #'visit (cdr insn)))))
    slots))

(defun cover-sets (insn)
  "Return the slot that INSN sets, or nil."
  (pcase insn
    (`(,(or 'set 'setimm 'set-par-to-local 'set-args-to-local
            'set-rest-args-to-local 'fetch-handler)
       (slot ,n) . ,_)
     n)))

(defun cover-live (function)
  "Return an alist from each block of FUNCTION to the slots it needs, sorted."
  (let* ((blocks (plist-get function :blocks))
         (live (mapcar (lambda (b) (list (car b))) blocks))
         (changed t))
    (while changed
      (setq changed nil)
      (dolist (block (reverse blocks))
        (let ((slots (seq-uniq
                      (mapcan (lambda (b) (copy-sequence (cdr (assq b live))))
                              (cover-successors block)))))
          (dolist (insn (reverse (cdr block)))
            (setq slots (seq-union (cover-uses insn)
                                   (remq (cover-sets insn) slots))))
          (setq slots (sort slots (lambda (a b)
                                    (and (integerp a)
                                         (or (not (integerp b)) (< a b))))))
          (unless (equal slots (cdr (assq (car block) live)))
            (setq changed t)
            (setcdr (assq (car block) live) slots)))))
    live))

(defun cover-slot-names (function)
  "Return a function from a slot of FUNCTION to a symbol for its value.
A parameter that is never assigned keeps its name; the others are vN."
  (let ((parameters (plist-get function :parameters))
        (assigned nil))
    (dolist (block (plist-get function :blocks))
      (dolist (insn (cdr block))
        (unless (memq (car insn) '(set-par-to-local set-args-to-local
                                   set-rest-args-to-local))
          (cl-pushnew (cover-sets insn) assigned))))
    (lambda (slot)
      (or (and (integerp slot) (not (memq slot assigned))
               ;; `cover-lean--with-captures' puts what a closure captured into
               ;; slots from 1000 on.
               (if (>= slot 1000) (nth (- slot 1000) parameters)
                 (nth (+ slot (or (plist-get function :captured) 0))
                      parameters)))
          (intern (format "v%s" slot))))))

(provide 'cover-ir)
;;; cover-ir.el ends here
