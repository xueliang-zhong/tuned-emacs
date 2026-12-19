#!/usr/bin/env python3
"""Deterministic cases for the heap-tier setcar/car bytecode example."""
import json
import sys

out = sys.argv[1] if len(sys.argv) > 1 else "build/test/heap.cases.json"
objs = []
cases = []


def add(o):
    objs.append(o)
    return ["r", len(objs) - 1]


def s(name):
    return ["s", name]


def i(n):
    return ["i", str(n)]


def cons(a, d):
    return add(["cons", a, d])


def cell(value):
    return cons(value, s("nil"))


def case(p, q, v):
    cases.append({"function": "heap-write-then-read", "args": [p, q, v]})


for old, other, v in [(1, 2, 9), (0, -5, 7), (-3, 11, 0),
                      (100, 200, -300), (1, 2, s("tag"))]:
    case(cell(i(old)), cell(i(other)), i(v) if isinstance(v, int) else v)

# Aliased cells: writing and reading the same cell observes the update.
for old, v in [(1, 9), (5, -2)]:
    c = cell(i(old))
    case(c, c, i(v))

json.dump({"format": "lean-elc-cases", "version": 1, "objects": objs,
           "cases": cases}, open(out, "w"), separators=(",", ":"))
print(f"wrote {len(cases)} cases, {len(objs)} objects to {out}")
