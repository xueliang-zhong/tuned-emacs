;;; tuned-parity.el --- do two configurations behave the same? -*- lexical-binding: t; -*-

;; Author: Xueliang Zhong
;; Version: 0.1.0
;; Package-Requires: ((emacs "30.1"))
;; Keywords: convenience

;;; Commentary:
;; Two configurations are each written down as a table from (CONTEXT . KEY)
;; to what KEY does there.  `tuned-parity-check' says where the tables differ
;; without a listed reason, and which listed reasons nothing needs any more.
;; It is a pure function; lean/Tuned/Parity.lean proves what an empty answer
;; means, and tests/tuned-config-parity-tests.el runs it on the two real
;; configurations.
;;
;; A key a table does not list is unbound there, written "-".

;;; Code:

(require 'seq)

(defun tuned-parity--table (entries)
  "ENTRIES, ((CONTEXT . KEY) . VALUE) pairs, as a hash table.
The first entry of a key wins, as in an alist."
  (let ((table (make-hash-table :test #'equal)))
    (dolist (entry entries)
      (unless (gethash (car entry) table)
        (puthash (car entry) (cdr entry) table)))
    table))

(defun tuned-parity-check (first second allowed)
  "Compare the tables FIRST and SECOND, given the ALLOWED differences.
Both are lists of ((CONTEXT . KEY) . VALUE).  ALLOWED lists the pairs
\(VALUE-IN-FIRST . VALUE-IN-SECOND) that may differ, wherever they occur.
Return (UNEXPLAINED . STALE): the (CONTEXT . KEY) places that differ with no
allowed pair, in the order first seen, and the allowed pairs no place needs."
  (let ((one (tuned-parity--table first))
        (two (tuned-parity--table second))
        (seen (make-hash-table :test #'equal))
        (used (make-hash-table :test #'equal))
        unexplained)
    (dolist (entry (append first second))
      (let ((place (car entry)))
        (unless (gethash place seen)
          (puthash place t seen)
          (let ((a (gethash place one "-"))
                (b (gethash place two "-")))
            (unless (equal a b)
              (if (member (cons a b) allowed)
                  (puthash (cons a b) t used)
                (push place unexplained)))))))
    (cons (nreverse unexplained)
          (seq-remove (lambda (pair) (gethash pair used)) allowed))))

(provide 'tuned-parity)
;;; tuned-parity.el ends here
