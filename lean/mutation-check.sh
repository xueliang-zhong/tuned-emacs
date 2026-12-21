#!/usr/bin/env bash
# Break the Lisp in ways the models should notice; see mutation_check.py.
exec python3 "$(dirname "${BASH_SOURCE[0]}")/mutation_check.py" "$@"
