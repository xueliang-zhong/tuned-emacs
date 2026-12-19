#!/usr/bin/env python3
"""Deterministic cases for the straight-line auto-lifted functions."""
import json
import sys

out = sys.argv[1] if len(sys.argv) > 1 else "build/test/auto.cases.json"
cases = []


def i(n):
    return ["i", str(n)]


def add(name, args):
    cases.append({"function": name, "args": [i(a) for a in args]})


add("auto-arith", (0, 0))
for a, b in [(1, 2), (2, 1), (-3, 5), (5, -3), (1000000, -7),
             (2305843009213693951, 3)]:
    add("auto-arith", (a, b))
for a, b, c in [(1, 2, 3), (-1, 4, -2), (10, 2, 5), (0, -7, 7)]:
    add("auto-mix", (a, b, c))
    add("auto-nested", (a, b, c))

for a in [0, 1, -10, 2305843009213693950]:
    add("auto-const", (a,))
for a, b in [(0, 0), (7, 8), (-3, 9)]:
    add("auto-const2", (a, b))
for a, b in [(0, 0), (1, 2), (-3, 5), (5, -3), (7, 7)]:
    add("auto-stackset", (a, b))

for a, b in [(-5, -5), (-5, 0), (0, -5), (3, 3), (4, -2), (-2, 4)]:
    add("auto-compare", (a, b))
    add("auto-compare2", (a, b))
    add("auto-compare3", (a, b))
    add("auto-or", (a, b))
    add("auto-chain", (a, b))

json.dump({"format": "lean-elc-cases", "version": 1, "objects": [],
           "cases": cases}, open(out, "w"), separators=(",", ":"))
print(f"wrote {len(cases)} cases to {out}")
