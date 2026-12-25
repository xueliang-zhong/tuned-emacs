;;; owner.el --- No operation copies the heap  -*- lexical-binding: t -*-
;; lemacs -Q --batch -l tests/owner.el
;; A primitive that keeps a second reference to the heap while it changes it copies all of it: right, but
;; slow.  So each operation is timed with a small and with a large heap.  Steps of the collector take part.
(defvar slow 0)
(defmacro us (form) `(let ((t0 (%mono))) (dotimes (_ 300) ,form) (/ (- (%mono) t0) 300000.0)))
(defvar big nil)
(let* ((b1 (generate-new-buffer "b1")) (b2 (generate-new-buffer "b2")) (m (make-marker)) (ct (make-char-table 'x)) (h (make-hash-table :test 'equal)) (v (make-vector 10 0)) (s (make-string 5 ?a)) (i 0) (st (make-syntax-table)) (o nil)
  (fs (list (cons 'marker (lambda () (set-marker m 1 b1) (set-marker m 1 b2) (set-marker m nil))) (cons 'copy-marker (lambda () (copy-marker 1))) (cons 'insert (lambda () (insert "a"))) (cons 'props (lambda () (insert (propertize "a" 'face 'b)))) (cons 'delete (lambda () (insert "ab") (delete-region 1 2)))
   (cons 'erase (lambda () (insert "a") (erase-buffer))) (cons 'replace (lambda () (erase-buffer) (insert "foo bar") (goto-char 1) (re-search-forward "o+") (replace-match "x"))) (cons 'put-prop (lambda () (put-text-property 1 2 'a i))) (cons 'charset (lambda () (set-char-table-range ct '(65 . 90) i) (aset ct 70 i))) (cons 'search-fail (lambda () (condition-case nil (search-forward "zzz") (error nil)) (search-forward "zzz" nil t)))
   (cons 'hash (lambda () (puthash (setq i (1+ i)) i h) (gethash i h) (remhash i h))) (cons 'aset (lambda () (aset v 3 i) (aset s 1 ?b))) (cons 'syntax (lambda () (modify-syntax-entry ?a "_" st))) (cons 'overlay (lambda () (setq o (make-overlay 1 2)) (move-overlay o 1 1) (overlay-put o 'a 1) (delete-overlay o))) (cons 'buffer (lambda () (set-buffer b1) (set-buffer b2))) (cons 'narrow (lambda () (narrow-to-region 1 2) (widen)))
   (cons 'excursion (lambda () (save-excursion (goto-char 1)) (save-restriction (widen)))) (cons 'local (lambda () (setq-local zzl i))) (cons 'intern (lambda () (intern (format "zz%d" (setq i (1+ i)))))) (cons 'undo (lambda () (undo-boundary) (insert "x"))) (cons 'match (lambda () (string-match "\\(a\\)" "ba") (match-data) (set-match-data '(1 2)))) (cons 'signal (lambda () (condition-case nil (signal 'error '(1)) (error nil)) (condition-case nil (car 1) (error nil)))) (cons 'case (lambda () (upcase-region 1 3))) (cons 'plist (lambda () (put 'zzq 'a i))) (cons 'close (lambda () (let ((x i)) (lambda () (setq x (1+ x)))))) (cons 'sort (lambda () (sort (list 3 1 2) #'<))) (cons 'read (lambda () (read "(a b #1=(c #1#))"))) (cons 'eval (lambda () (eval '(let ((q 1)) q) t))) (cons 'gc (lambda () (%collect 5))) (cons 'mode (lambda () (kill-all-local-variables))) (cons 'swap (lambda () (with-temp-buffer (insert "a") (buffer-string)))))))
 (set-buffer b2) (buffer-enable-undo) (insert "hello world\n")
 (let ((before (mapcar (lambda (f) (erase-buffer) (insert "hello world\n") (goto-char 1) (us (funcall (cdr f)))) fs)))
  (setq big (let (r) (dotimes (k 1500000) (setq r (cons k r))) r))
  (cl-mapc (lambda (f a) (set-buffer b2) (erase-buffer) (insert "hello world\n") (goto-char 1) (let ((b (us (funcall (cdr f))))) (when (> b (+ 1000 (* 10 a))) (setq slow (1+ slow)) (princ (format "%-12s %8.1f us, large heap %8.1f us\n" (car f) a b))))) fs before)))
(princ (format "owner: %d operations copy the heap\n" slow))
