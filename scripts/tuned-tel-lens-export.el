;;; tuned-tel-lens-export.el --- generate the Lean table of a tel file -*- lexical-binding: t; -*-

;; Usage: emacs -Q --batch -L TEL/lisp -l tuned-tel-lens-export.el -- \
;;          INPUT LEAN-OUTPUT TABLE-OUTPUT ORIGINS-OUTPUT
;;
;; INPUT is a copy of an Emacs Lisp file with tel forms.  This writes the
;; Lean source `tel emit' would make, runs the Lean lens export on it, and
;; writes a map from each Lean line to the tel item and source position it
;; came from.  The map is a JSON array; each line is null or
;; [POS EXACT ITEM-POS KIND NAME THEOREM].

;;; Code:

(require 'json)
(require 'subr-x)
(require 'cl-lib)
(require 'tel-read)

(defun tuned-tel-lens-export--fail (format-string &rest args)
  "Print a failure and exit non-zero."
  (princ (apply #'format format-string args))
  (princ "\n")
  (kill-emacs 1))

(defun tuned-tel-lens-export--origin (origin)
  "Return the JSON-ready description of ORIGIN, or nil."
  (when (and origin (tel-item-p (nth 0 origin)))
    (let* ((item (nth 0 origin))
           (kind (tel-item-kind item))
           (kind-name (and kind (symbol-name kind))))
      (vector (nth 1 origin)
              (nth 2 origin)
              (tel-item-pos item)
              kind-name
              (and (tel-item-name item) (symbol-name (tel-item-name item)))
              (and (eq kind 'theorem) t)))))

(defun tuned-tel-lens-export--run (input lean-output table-output map-output)
  "Export INPUT to LEAN-OUTPUT, run Lean into TABLE-OUTPUT, map to MAP-OUTPUT."
  (let* ((program (tel-read-file input))
         (errors (tel-program-errors program)))
    (when errors
      (dolist (error errors)
        (let ((pos (car error)))
          (with-current-buffer (tel-program-buffer program)
            (goto-char pos)
            (princ (format "%s:%d:%d: %s\n" input
                           (line-number-at-pos)
                           (1+ (- (point) (line-beginning-position)))
                           (cdr error))))))
      (kill-emacs 1))
    (pcase-let* ((`(,text . ,origins) (tel-generate program))
                 (lens-script
                  (expand-file-name "tuned-lean-lens-export.lean"
                                    (file-name-directory
                                     (or load-file-name buffer-file-name))))
                 (tel-root
                  (file-name-directory
                   (directory-file-name
                    (file-name-directory
                     (file-truename (locate-library "tel-read"))))))
                 (lean-root (expand-file-name "lean" tel-root))
                 (lake (or (executable-find "lake")
                           (expand-file-name "~/.elan/bin/lake")))
                 (err (make-temp-file "tel-lens-err")))
      (unless (file-executable-p lake)
        (tuned-tel-lens-export--fail "No `lake' program found"))
      (let ((coding-system-for-write 'utf-8-unix))
        (with-temp-file lean-output (insert text)))
      (let ((lines (vconcat
                    (mapcar #'tuned-tel-lens-export--origin origins))))
        (with-temp-file map-output
          (let ((coding-system-for-write 'utf-8-unix))
            (insert (json-encode lines))
            (insert "\n"))))
      (unwind-protect
          (let* ((default-directory (file-name-as-directory lean-root))
                 (output
                  (with-temp-buffer
                    (let ((status
                           (call-process lake nil (list t err) nil
                                        "env" "lean" "--run"
                                        lens-script lean-output table-output)))
                      (when (not (eql status 0))
                        (insert-file-contents err)
                        (tuned-tel-lens-export--fail "%s" (string-trim (buffer-string))))
                      status))))
            (ignore output))
        (ignore-errors (delete-file err))))))

(let ((args (if (equal (car command-line-args-left) "--")
                (cdr command-line-args-left)
              command-line-args-left)))
  (if (/= (length args) 4)
      (tuned-tel-lens-export--fail
       "usage: INPUT LEAN-OUTPUT TABLE-OUTPUT ORIGINS-OUTPUT")
    (apply #'tuned-tel-lens-export--run args)))

;;; tuned-tel-lens-export.el ends here
