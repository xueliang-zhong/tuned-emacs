#!/bin/sh
# comment
foo() { local x="a $y ${z:-1}"; echo 'b' `ls` ; }
if [ -n "$1" ]; then cat <<EOF
text $1
EOF
fi
case $x in a) exit 1;; esac
