;;; tuned-tel.el --- tel's forms, empty when tel is not installed -*- lexical-binding: t; -*-
(unless (require 'tuned-el-lean nil t)
  (defmacro tel-declare (&rest _) nil)
  (defmacro tel-theorem (&rest _) nil)
  (defmacro tel-type (&rest _) nil)
  (defmacro tel-relation (&rest _) nil)
  (defmacro tel-lean (&rest _) nil))
(provide 'tuned-tel)
