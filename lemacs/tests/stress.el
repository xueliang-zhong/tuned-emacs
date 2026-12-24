;;; -*- lexical-binding: t -*-
;; Cycles, shared structure and mutation during marking; every value is checked at the end.
(gc-tune :slice 7 :effort 2 :threshold 50)
(let ((keep (make-vector 200 nil)) (h (make-hash-table :test 'equal)) (bad 0))
  (dotimes (i 60000)
    (let* ((k (% (* i 7919) 200)) (c (list i (number-to-string i) (vector i (cons i i)))))
      (setcdr (last c) c)                       ; a cycle
      (aset keep k c)
      (puthash (number-to-string (% i 500)) (lambda () (+ i 1)) h)
      (when (= 0 (% i 3)) (remhash (number-to-string (% (* i 31) 500)) h))))
  (dotimes (k 200)
    (let ((c (aref keep k)))
      (unless (and (equal (nth 1 c) (number-to-string (car c))) (eq (nth 3 c) (car c)) (equal (aref (nth 2 c) 1) (cons (car c) (car c)))) (setq bad (1+ bad)))))
  (maphash (lambda (k f) (unless (= (% (1- (funcall f)) 500) (string-to-number k)) (setq bad (1+ bad)))) h)
  (princ (format "bad %d, table %d, %S\n" bad (hash-table-count h) (gc-status))))
(let ((before (car (%gc-stats)))) (garbage-collect) (princ (format "live %d -> %d\n" before (car (%gc-stats)))))
