#!/usr/bin/env python3
"""Generate the deterministic input cases for test/corpus/m1.el."""
import json
import sys

out = sys.argv[1] if len(sys.argv) > 1 else "build/test/m1.cases.json"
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


def lst(items, tail=None):
    cur = s("nil") if tail is None else tail
    for x in reversed(items):
        cur = cons(x, cur)
    return cur


def strv(text, mb=False):
    b = text.encode("utf-8").hex() if mb else text.encode("latin1").hex()
    return add(["str", b, mb])


def vec(items):
    return add(["vec", items])


def case(fn, *args):
    cases.append({"function": fn, "args": list(args)})


a, b, c, d, e, nil = (s("a"), s("b"), s("c"), s("d"), s("e"), s("nil"))
for xs in [[], [i(1)], [i(1), i(2), i(3)], [a, b, c, d, e]]:
    case("t-mylen", lst(xs))
case("t-mylen", i(42))
for pairs in [[], [("a", 1)], [("a", 1), ("b", 2), ("c", 3)]]:
    al = nil
    for k, v in reversed(pairs):
        al = cons(cons(s(k), i(v)), al)
    for key in ["a", "b", "z"]:
        case("t-myassq", s(key), al)
for xs in [[], [i(1)], [i(1), i(2), i(3)]]:
    case("t-rev", lst(xs), nil)
    case("t-rev", lst(xs), lst([i(9)]))
for xs in [[], [i(0)], [i(1), i(2), i(3)], [i(-5), i(10), i(-2)],
           [i(2305843009213693951), i(1)]]:
    case("t-sum", lst(xs))
for x, y in [(0, 0), (1, 2), (2, 1), (-5, 3), (3, -5),
             (2305843009213693951, 2305843009213693951)]:
    case("t-cmp", i(x), i(y))
for x, y in [(0, 1), (5, 3), (-7, 2), (2, -9), (100, 0),
             (2305843009213693951, 1)]:
    case("t-arith", i(x), i(y))
for v in [nil, s("t"), s("foo"), i(7), lst([i(1), i(2)]), strv("hi"), vec([i(1)])]:
    case("t-preds", v)
for x, l in [(a, lst([a, b, c])), (i(1), lst([i(1), i(2), i(3)])),
             (i(9), lst([i(1), i(2)]))]:
    case("t-listops", x, l)
for j, items in enumerate([[i(10), i(20), i(30)], [i(1)]]):
    for idx in range(len(items)):
        case("t-vec", vec(items[:]), i(idx), i(100 + j * 10 + idx))
for x, y in [("abc", "abc"), ("abc", "abd"), ("abd", "abc"), ("", "a"),
             ("héllo", "héllo")]:
    mb = any(ord(ch) > 127 for ch in x + y)
    case("t-string", strv(x, mb), strv(y, mb))
for x in [0, 1, -5, 42]:
    case("t-closure", i(x))
for v in [a, b, c, d, i(1), i(2)]:
    case("t-pcase", v)
shared_list = lst([i(1), i(2)])
case("t-eq", shared_list, shared_list)
case("t-eq", lst([i(1), i(2)]), lst([i(1), i(2)]))
case("t-eq", i(5), i(5))
case("t-eq", s("x"), s("x"))
sh = strv("abc")
case("t-eq", sh, sh)
case("t-eq", strv("abc"), strv("abc"))
json.dump({"format": "lean-elc-cases", "version": 1, "objects": objs,
           "cases": cases}, open(out, "w"), separators=(",", ":"))
print(f"wrote {len(cases)} cases, {len(objs)} objects to {out}")
