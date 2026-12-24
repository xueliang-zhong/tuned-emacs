#!/bin/bash
# Run the ERT tests of this repository with Emacs and with lemacs, and compare test by test.
# Tests of windows, processes and packages cannot run without a display; they are counted apart.
cd "$(dirname "$0")/../.." || exit 2
emacs=${EMACS:-emacs}; bin=${BIN:-$PWD/lemacs/.lake/build/bin/lemacs}; out=${OUT:-$(mktemp -d)}; mkdir -p "$out/home"
# A fresh HOME would make elan download Lean again, several gigabytes of it.
export ELAN_HOME=${ELAN_HOME:-$HOME/.elan}
lib=$("$emacs" -Q --batch --eval '(princ (mapconcat (function identity) (seq-filter (function file-directory-p) load-path) ":"))' 2>/dev/null)
export HOME=$out/home LC_ALL=en_US.UTF-8
# Emacs handles SIGALRM itself, so the time limit has to come from outside.
limit() { perl -e 'my $t = shift; my $p = fork // die; if (!$p) { setpgrp; exec @ARGV } $SIG{ALRM} = sub { kill 9, -$p, $p }; alarm $t; waitpid $p, 0; exit($? >> 8)' "$@"; }
one() { # program name file
  limit ${LIMIT:-40} "$1" -Q --batch --eval '(setq native-comp-jit-compilation nil load-prefer-newer t)' \
    -L lisp -L tests -l "$3" -l lemacs/tests/diff/ert.el >"$out/$(basename "$3" .el).$2" 2>"$out/$(basename "$3" .el).$2.err" </dev/null
}
for f in ${*:-tests/*-tests.el}; do
  one "$emacs" emacs "$f" &
  EMACSLOADPATH=$lib one "$bin" lemacs "$f"
  wait
done
rm -rf "$out/home"
perl -e '
  my ($out, @f) = @ARGV; my ($both, $pass, $bad, $unloaded) = (0, 0, 0, 0);
  for my $f (@f) { (my $b = $f) =~ s!.*/|\.el$!!g; my (%e, %l);
    for (["emacs", \%e], ["lemacs", \%l]) { open my $h, "<", "$out/$b.$_->[0]"; while (my $x = <$h>) { $_->[1]{$2} = [$1, $3] if $x =~ /^(pass|fail|skip|quit) (\S+) (.*)/ } }
    my @p = grep { $e{$_}[0] eq "pass" } sort keys %e; next unless @p; $pass += @p;
    if (!%l) { $unloaded += @p; my $m = `tail -1 "$out/$b.lemacs.err"`; chomp $m; print "  $b: not loaded: ", substr($m, 0, 110), "\n"; next }
    my @g = grep { ($l{$_}[0] // "") eq "pass" } @p; $both += @g;
    printf "  %s: %d of %d\n", $b, scalar @g, scalar @p; if ($ENV{SHOW}) { for (@p) { print "      $_: $l{$_}[1]\n" if ($l{$_}[0] // "") ne "pass" } } }
  print "ERT: of $pass tests that pass in Emacs, $both pass in lemacs; $unloaded are in files that do not load\n"' "$out" ${*:-tests/*-tests.el}

[ -n "$OUT" ] || rm -rf "$out"
