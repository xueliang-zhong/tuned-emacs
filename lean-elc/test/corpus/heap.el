;;; -*- lexical-binding: t; -*-
(defun heap-write-then-read (cell other v)
  (setcar cell v)
  (car other))
