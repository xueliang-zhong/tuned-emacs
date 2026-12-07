;;; tuned-keystroke-latency-sample.el --- one sample of real key presses -*- lexical-binding: t; -*-

;; Run by tests/tuned-keystroke-latency-tests.el, once per child process, with
;; TUNED_LATENCY_OUT set to the file to write.  Each key of each scenario is
;; sent as a key press (`execute-kbd-macro'), and the clock runs until
;; `redisplay' returns, so the command, the completion and the redraw all
;; count.  The buffer is a plain file in a sandbox folder; nothing is saved.

;;; Code:

(require 'cl-lib)

(defconst tuned-keystroke-latency-scenarios
  '(("motion"    "j" "k" "w" "b" "0" "$" "G" "g g" "x")
    ("insert"    "i" "h" "e" "l" "l" "o" "<escape>")
    ("scroll"    "C-e" "C-v" "M-v" "C-y")
    ("completion" "A" " " "t" "u" "n" "C-n" "<escape>")) ; C-n completes "tun"
  "The scenarios, each a name and the keys pressed in order.")

(defun tuned-keystroke-latency--sample-text ()
  "Text for the sandbox buffer: lines with words the completion can offer."
  (mapconcat (lambda (n)
               (format "line %d tuned-emacs tuned-package tuned-latency %d" n n))
             (number-sequence 1 40) "\n"))

(defun tuned-keystroke-latency--press (key)
  "Press KEY, as typed; return the milliseconds until `redisplay' returns."
  (let ((start (float-time)))
    (condition-case nil
        (execute-kbd-macro (kbd key))
      ((error quit) nil))
    (redisplay t)
    (* 1000.0 (- (float-time) start))))

(defun tuned-keystroke-latency--run-scenario (name keys root)
  "Run the scenario NAME with KEYS in a sandbox file under ROOT; return rows."
  (let* ((file (expand-file-name (format "%s.txt" name) root))
         (rows nil))
    (with-temp-file file (insert (tuned-keystroke-latency--sample-text)))
    (save-window-excursion
      (find-file file)
      (unwind-protect
          (progn
            (when (fboundp 'evil-normal-state) (evil-normal-state))
            (cl-loop for key in keys for index from 1
                     do (push (cons (format "%s %d %s" name index key)
                                    (tuned-keystroke-latency--press key))
                              rows)))
        (set-buffer-modified-p nil)
        (kill-buffer (current-buffer))))
    (nreverse rows)))

(let* ((out (or (getenv "TUNED_LATENCY_OUT")
                (error "TUNED_LATENCY_OUT is not set")))
       (root (make-temp-file "tuned-keystroke-" t))
       (rows nil))
  (unwind-protect
      (dolist (scenario tuned-keystroke-latency-scenarios)
        (setq rows (append rows (tuned-keystroke-latency--run-scenario
                                 (car scenario)
                                 (cdr scenario)
                                 root))))
    (delete-directory root t))
  (with-temp-file out
    (dolist (row rows)
      (insert (format "%s\t%.3f\n" (car row) (cdr row))))))

;;; tuned-keystroke-latency-sample.el ends here
