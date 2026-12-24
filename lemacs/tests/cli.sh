#!/bin/bash
# Give the same command lines to Emacs and to lemacs: standard output and exit status must agree.
cd "$(dirname "$0")/.." || exit 2
bin=$PWD/.lake/build/bin/lemacs
emacs=${EMACS:-emacs}
d=$(mktemp -d); cd "$d" || exit 2
mkdir sub
echo ';;; -*- lexical-binding: t -*-
(princ (format "args %S\n" command-line-args-left)) (setq command-line-args-left nil)' > args.el
printf '#!/usr/bin/env emacs -x\n;;; -*- lexical-binding: t -*-\n(princ (format "%%S %%s\\n" (funcall (let ((x 1)) (lambda () x))) (file-name-nondirectory load-file-name)))\n(kill-emacs 4)\n' > exit4.el
echo '(setq y 5) (defun show () (princ y)) (princ (let ((y 6)) (show) (condition-case nil (funcall (let ((zz 1)) (lambda () zz))) (error "dynamic"))))' > dyn.el
echo ';;; -*- lexical-binding: t -*-
(provide (quote mylib)) (defun mylib-f () "from lib")' > sub/mylib.el
echo ';;; -*- lexical-binding: t -*-
(error "Boom %d" 7)' > boom.el
printf 'first\nsecond\n' > text.txt
n=0; bad=0
t() {
  n=$((n+1))
  local e l es ls
  "$emacs" "$@" >e.out 2>e.err </dev/null & local p=$!
  "$bin" "$@" >l.out 2>l.err </dev/null; ls=$?
  wait $p; es=$?
  # Emacs prints a backtrace after an error; it is not part of the output of the program.
  perl -0pi -e 's/\n?\nError: [\w-]+ .*//s' e.out
  if [ $es != $ls ] || ! cmp -s e.out l.out; then
    bad=$((bad+1)); echo "DIFFER: $*"; echo "  Emacs  $es: $(head -c 300 e.out)"; echo "  lemacs $ls: $(head -c 300 l.out) $(head -c 200 l.err)"
  fi
}
t -Q --batch --eval '(princ 1)'
t -Q -batch -eval '(princ 1)'
t -Q --batch --eval='(princ (+ 1 2))' --execute '(princ 4)'
t --batch -q --no-site-file --no-splash --eval '(princ noninteractive)'
t -Q --batch -l args.el a b --c -d
t -Q --script args.el a b
t -Q --script exit4.el
t -x "$d/exit4.el"
t -Q --batch -l dyn.el
t -Q --batch -L sub -l mylib --eval '(princ (mylib-f))'
t -Q --batch --directory=sub --eval "(progn (require 'mylib) (princ (mylib-f)))"
t -Q --batch -L sub --eval '(princ (file-name-nondirectory (directory-file-name (car load-path))))'
t -Q --batch --chdir sub --eval '(princ (file-exists-p "mylib.el"))'
t -Q --batch -l sub/mylib.el -f mylib-f --eval '(princ "x")'
t -Q --batch --funcall emacs-version --eval '(princ "x")'
t -Q --batch text.txt --eval '(princ (buffer-string))'
t -Q --batch +2 text.txt --eval '(princ (list (point) (buffer-name)))'
t -Q --batch +2:3 text.txt --eval '(princ (point))'
t -Q --batch --insert text.txt --eval '(princ (buffer-string))'
t -Q --batch --visit text.txt --eval '(princ (buffer-name))'
t -Q --batch --eval '(car 1)'
t -Q --batch --eval '(car'
t -Q --batch --eval '(princ 1) 2'
t -Q --batch -l boom.el
t -Q --batch -l nonexistent
t -Q --batch --bogus-option
t -Q --batch --eval '(kill-emacs 3)' --eval '(princ 1)'
t -Q --batch --eval '(princ 1)' --kill --eval '(princ 2)'
t -Q --batch --eval "(throw 'a 1)"
t -Q --batch --eval '(progn (princ "a") (kill-emacs))'
t -Q --batch --eval '(message "to stderr")'
t -Q --batch --eval '(princ (list major-mode (buffer-name) emacs-major-version))'
t -Q --batch --eval '(print (list lexical-binding (let ((x 1)) (funcall (lambda () x)))))'
t -Q --batch --eval '(progn (defvar h nil) (add-hook (quote kill-emacs-hook) (lambda () (princ "bye"))))'
t -Q --batch --eval '(princ (unwind-protect 1 (princ 2)))'
t --quick --batch --ev '(princ 5)'
t -nw -Q --batch -T title --eval '(princ 5)'
t -Q --batch --eval '(princ argv)' --
t --batch -Q --eval '(princ (read-from-minibuffer "prompt> "))'
cd / && rm -rf "$d"
echo "command line: $((n-bad)) of $n agree"
[ $bad = 0 ]
