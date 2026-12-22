;;; cover-rules.el --- what each instruction takes for granted -*- lexical-binding: t; -*-

;; Commentary:
;; The tables that turn an instruction into assumptions.  This is the part of
;; lean-cover that people review: an assumption without a rule here is never
;; listed.
;;
;; Three things keep the tables honest:
;; - An instruction or an opcode that is not in its table stops the extraction.
;; - A function outside lisp/ that is not in its table raises `outside', the
;;   strongest rule, or `domain' when Emacs declares that it changes nothing.
;;   It is never passed over.
;; - test/cover-tests.el calls every function that is said to assume nothing
;;   with arguments of every type.  What Emacs declares about its functions is
;;   not enough for that: 31.1 is wrong about `buffer-size' and `mod'.

;;; Code:

;; It gives functions the property `side-effect-free', used below.
(require 'byte-opt)

(defconst cover-rules
  '((domain    1 "its arguments have the types it accepts")
    (range     3 "the position or element exists")
    (arith     3 "the divisor is not zero")
    (ends      4 "this happens finitely often")
    (requires  2 "the contract of this function holds here")
    (callee    0 "the function exists and takes this many arguments")
    (computed  2 "the value is a function; its effects are the caller's risk")
    (outside   1 "unknown function: it may signal, change any state or run other code")
    (bound     1 "the variable is set and its value has the expected shape")
    (keeps     2 "what other code expects of this variable still holds")
    (owned     3 "nobody else holds the structure that is changed")
    (identity  2 "`eq' and `equal' agree for these values")
    (alive     5 "the buffer, window or process has not been deleted")
    (current   2 "the current buffer is the one that is meant")
    (writable  2 "the buffer may be changed here")
    (match     4 "the last search succeeded, and nothing has searched since")
    (yields    5 "what was known before still holds after other code has run")
    (captured  4 "what the closure captured is still valid when it runs")
    (quit      1 "the state is consistent if C-g arrives here")
    (handled   2 "only the errors that are meant are caught here")
    (raises    1 "this signal is meant to reach the caller")
    (predicted 1 "the type that the compiler infers for the result is right")
    (unread    1 "this code is not analysed"))
  "Every rule as (RULE WEIGHT TEXT).
WEIGHT orders the work: how much an assumption of this kind tends to matter
when it is false.  TEXT says what is assumed.")

(defconst cover-once-rules '(current match)
  "The rules that raise at most one entry in a function.")

(defconst cover-instructions
  '((comment) (jump) (cond-jump) (cond-jump-narg-leq) (return)
    (set-par-to-local) (set-args-to-local) (set-rest-args-to-local) (inc-args)
    (setimm) (pop-handler) (fetch-handler)
    (set call) (call call) (callref call)
    (push-handler handled))
  "Every instruction of LIMPLE as (INSTRUCTION . RULES).
The rule `call' stands for those of the function that is called.  What a
jump assumes, that a loop ends, comes from the shape of the graph.  The byte
compiler guarantees that bindings and handlers are undone on every way out.")

(defconst cover-opcodes
  '(;; Nothing is assumed.
    (cons) (list) (consp) (stringp) (symbolp) (listp) (numberp) (integerp)
    (equal) (car-safe) (cdr-safe) (current-buffer)
    ;; The compiler's own bookkeeping.
    (helper_unbind_n) (helper_unwind_protect) (helper_save_restriction)
    (record_unwind_current_buffer) (record_unwind_protect_excursion)
    ;; Lists and other data.
    (car domain) (cdr domain) (nth domain) (nthcdr domain) (length domain)
    (member domain) (eq identity) (memq domain identity) (assq domain identity)
    (elt domain range) (aref domain range) (aset domain range owned)
    (setcar domain owned) (setcdr domain owned) (nreverse domain owned)
    (nconc domain owned) (get domain)
    (concat domain) (substring domain range)
    (string-equal domain) (string-lessp domain) (upcase domain)
    (downcase domain) (char-syntax domain)
    ;; Numbers.
    (+ domain) (- domain) (* domain) (max domain) (min domain) (1+ domain)
    (1- domain) (negate domain) (< domain) (> domain) (<= domain) (>= domain)
    (= domain) (/ domain arith) (% domain arith)
    ;; Variables.
    (symbol-value bound) (set_internal keeps) (specbind keeps)
    (set domain keeps) (symbol-function domain) (fset domain keeps)
    ;; Buffers.  `goto-char' does not signal outside the text, it stops short.
    (point current) (point-min current) (point-max current) (bolp current)
    (eolp current) (bobp current) (eobp current) (following-char current)
    (preceding-char current) (current-column current) (widen current)
    (char-after domain current) (goto-char domain range current)
    (forward-char domain range current) (forward-word domain current)
    (forward-line domain current) (end-of-line domain current)
    (skip-chars-forward domain current) (skip-chars-backward domain current)
    (buffer-substring domain range current)
    (narrow-to-region domain range current)
    (insert domain current writable) (indent-to domain current writable)
    (delete-region domain range current writable)
    (set-buffer domain alive) (set-marker domain alive)
    (match-beginning domain match) (match-end domain match)
    ;; At the end of each round of a loop.
    (comp-maybe-gc-or-quit quit))
  "Every function that an instruction calls directly, as (FUNCTION . RULES).")

(defconst cover-outside
  '(;; Nothing is assumed: these take any value.
    (type-of) (cl-type-of) (null) (not) (atom) (eql identity) (vectorp) (arrayp)
    (sequencep) (functionp) (bufferp) (buffer-live-p) (windowp) (window-live-p)
    (overlayp) (markerp) (processp) (timerp) (hash-table-p) (keymapp) (floatp)
    (natnump) (characterp) (vector) (buffer-list) (selected-window)
    (selected-frame) (current-message) (current-local-map) (match-data)
    (identity) (ignore) (proper-list-p) (booleanp) (keywordp)
    ;; These change what the last search left, or look at text.
    (string-match domain) (string-match-p domain) (set-match-data domain match)
    ;; These signal when an argument has the wrong type, and no more.
    (format domain) (message domain) (propertize domain) (plist-member domain)
    (plist-get domain) (process-live-p domain) (process-get domain)
    (expand-file-name domain) (split-string domain) (string-trim domain)
    (boundp domain) (fboundp domain)
    (gethash domain) (make-hash-table domain) (default-value domain bound)
    ;; These change variables and definitions that others see.
    (make-local-variable domain keeps) (kill-local-variable domain keeps)
    (set-default domain keeps) (put domain keeps) (add-hook domain keeps)
    (remove-hook domain keeps) (process-put domain alive keeps)
    (advice-add domain keeps) (advice-remove domain keeps)
    ;; These wait, and other code runs meanwhile.
    (sit-for outside yields) (sleep-for outside yields)
    ;; From a dead process this one reads, in C, until the pipe is empty.
    (accept-process-output outside yields ends) (redisplay outside yields)
    (read-event outside yields) (read-key outside yields)
    (read-char outside yields) (read-key-sequence outside yields)
    (read-string outside yields) (read-from-minibuffer outside yields)
    (read-file-name outside yields) (completing-read outside yields)
    (y-or-n-p outside yields) (yes-or-no-p outside yields)
    (recursive-edit outside yields) (call-interactively outside yields)
    (ivy-read outside yields)
    ;; These signal by design.
    (error raises) (user-error raises) (signal raises) (throw raises)
    ;; These call the function they are given.
    (mapcar domain computed) (mapc domain computed) (mapcan domain computed)
    (mapconcat domain computed) (maphash domain computed)
    (seq-filter domain computed) (seq-remove domain computed)
    (seq-find domain computed) (seq-some domain computed)
    (seq-every-p domain computed) (seq-reduce domain computed)
    (seq-map domain computed) (seq-do domain computed)
    ;; Closures.
    (make-closure captured)
    ;; These read or change what the last search left.
    (match-string domain match) (match-string-no-properties domain match)
    (replace-match domain match current writable)
    ;; These change what they are given.
    (sort domain computed owned) (delq domain owned) (delete domain owned)
    (puthash domain owned) (remhash domain owned) (clrhash domain owned)
    (plist-put domain owned)
    ;; Buffers, windows and processes.
    (buffer-substring-no-properties domain range current)
    (line-beginning-position domain current) (line-end-position domain current)
    (search-forward domain range current) (search-backward domain range current)
    (re-search-forward domain range current)
    (re-search-backward domain range current)
    (looking-at domain current) (looking-at-p domain current)
    (beginning-of-line domain current)
    (erase-buffer current writable)
    (put-text-property domain range current)
    (add-text-properties domain range current)
    (buffer-local-value domain alive bound)
    (window-buffer domain alive) (set-window-buffer outside alive)
    (select-window outside alive) (delete-window outside alive)
    (window-parameter domain alive) (set-window-parameter domain alive)
    (set-window-start domain alive) (set-window-point domain alive)
    (window-start domain alive) (window-point domain alive)
    (kill-buffer outside alive) (overlay-put domain) (make-overlay domain range)
    (process-send-string outside alive) (process-send-region outside alive)
    (process-send-eof outside alive))
  "Functions called by name whose behaviour is known, as (FUNCTION . RULES).
A function that is not here is looked up in what Emacs itself declares
\(`side-effect-free'), and else raises `outside'.")

(defun cover-rule (rule)
  "Return the entry of RULE in `cover-rules', or signal an error."
  (or (assq rule cover-rules)
      (error "No such rule: %S" rule)))

(defun cover-instruction-rules (instruction)
  "Return the rules of INSTRUCTION, or signal an error."
  (cdr (or (assq instruction cover-instructions)
           (error "No rule for the instruction `%s'; add it to `cover-instructions'"
                  instruction))))

(defun cover-opcode-rules (function)
  "Return the rules of FUNCTION, called by an instruction, or signal an error."
  (cdr (or (assq function cover-opcodes)
           (error "No rule for the opcode `%s'; add it to `cover-opcodes'"
                  function))))

(defun cover-outside-rules (function)
  "Return the rules of a call by name to FUNCTION, which is not in lisp/."
  (let ((known (or (assq function cover-outside)
                   ;; The same function, called by name.
                   (assq function cover-opcodes))))
    (cond (known (cdr known))
          ;; Emacs declares some functions free of errors, wrongly at times:
          ;; (buffer-size t) signals.  So that is not taken over.
          ((or (function-get function 'side-effect-free)
               (function-get function 'pure))
           '(domain))
          (t '(outside)))))

(provide 'cover-rules)
;;; cover-rules.el ends here
