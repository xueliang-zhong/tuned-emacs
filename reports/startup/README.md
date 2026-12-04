# Startup measurements

`bash bin/tuned bench startup --runs 5` starts the profile in batch
Emacs five times and writes a median/p95 report here
(`startup-report.md`, plus one `run-*.json` per start; both are
git-ignored). CI runs the same command measure-only on Linux and
Windows and uploads this directory as an artefact.

Each run records its pinned state — Emacs version, native-comp and
eln-cache state, commit, the `crafted.lock` pin, cache label — so
numbers stay comparable. Two metrics are reported:

- **Init**: `before-init-time` to the bench harness running, the
  batch equivalent of the home screen's startup interval.
- **Time-to-first-edit**: open a fixture, insert, save a temp copy.

The report also lists the longest load stretches from the record
`tuned-early` already keeps. Cache state is labelled honestly: CI
numbers are `post-setup` (the profile was just installed and
byte-compiled), not cold starts.

## Budgets

`budgets.json` maps metric names to warn budgets in milliseconds,
for example `{"init_ms": 500, "first_edit_ms": 50}`. It starts
empty: Phase A is measure-only while variance is learned. A
regression counts only when both the median and the p95 exceed the
budget. Raising a budget needs a note in `reports/` explaining what
got slower and why the trade is worth it, reviewed like code.
