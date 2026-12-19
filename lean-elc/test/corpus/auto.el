;;; -*- lexical-binding: t; -*-
(defun auto-arith (a b)
  (+ (* a b) (- a b)))
(defun auto-mix (a b c)
  (max (+ a b) (- (* a c) b)))
(defun auto-nested (a b c)
  (* (+ a (max b c)) (- (min a b) c)))
