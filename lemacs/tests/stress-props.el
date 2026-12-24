;;; -*- lexical-binding: t -*-
(gc-tune :slice 3 :effort 2 :threshold 50)
(let ((keep (make-vector 50 nil)) (bad 0))
  (dotimes (i 20000) (aset keep (% i 50) (concat "x" (propertize (number-to-string i) 'n (list i i)))))
  (dotimes (k 50) (let ((s (aref keep k))) (unless (equal (get-text-property 1 'n s) (let ((n (string-to-number (substring s 1)))) (list n n))) (setq bad (1+ bad)))))
  (princ (format "bad %d %S\n" bad (gc-status))))
