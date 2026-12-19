#!/usr/bin/env python3
"""Deterministic cases for the straight-line auto-lifted functions."""
import json
import sys

out = sys.argv[1] if len(sys.argv) > 1 else "build/test/auto.cases.json"
cases = []


def i(n):
    return ["i", str(n)]


cases.append({"function": "auto-arith", "args": [i(0), i(0)]})
for a, b in [(1, 2), (2, 1), (-3, 5), (5, -3), (1000000, -7),
             (2305843009213693951, 3)]:
    cases.append({"function": "auto-arith", "args": [i(a), i(b)]})
for a, b, c in [(1, 2, 3), (-1, 4, -2), (10, 2, 5), (0, -7, 7)]:
    cases.append({"function": "auto-mix", "args": [i(a), i(b), i(c)]})
    cases.append({"function": "auto-nested", "args": [i(a), i(b), i(c)]})
json.dump({"format": "lean-elc-cases", "version": 1, "objects": [],
           "cases": cases}, open(out, "w"), separators=(",", ":"))
print(f"wrote {len(cases)} cases to {out}")
