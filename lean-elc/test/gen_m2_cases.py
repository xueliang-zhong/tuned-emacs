#!/usr/bin/env python3
"""Generate deterministic input cases for test/corpus/m2.el."""
import json
import sys

out = sys.argv[1] if len(sys.argv) > 1 else "build/test/m2.cases.json"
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


nil, boom, err, sig, other = s("nil"), s("boom"), s("err"), s("sig"), s("other")
# dynamic binding
for x in [0, 5, -3]:
    case("t-dyn", i(x))
# catch/throw
for tag in [boom, s("other-tag")]:
    for v in [i(1), lst([i(1), i(2)])]:
        case("t-catch", tag, v)
# condition-case
for x in [err, sig, s("ok"), other, i(5)]:
    case("t-cond", x)
# unwind-protect
for x in [err, s("ok"), i(5), s("x")]:
    case("t-unwind", x)
# setcar/setcdr
for xs in [[i(1), i(2), i(3)], [i(1)], []]:
    case("t-setcar", lst(xs))
# sequence ops
for xs in [[], [i(1)], [i(1), i(2), i(3)], [i(5), i(2), i(7)]]:
    case("t-seq", lst(xs))
# strings
for text in ["hello", "world", "abc"]:
    case("t-str", strv(text, False))
case("t-str", strv("héllo", True))
# equal
case("t-equal", lst([i(1), i(2)]), lst([i(1), i(2)]))
case("t-equal", lst([i(1)]), lst([i(2)]))
case("t-equal", i(1), i(1))
case("t-equal", strv("abc", False), strv("abc", False))
# optional/rest args
case("t-opt", i(1))
case("t-opt", i(1), i(2))
case("t-opt", i(1), i(2), i(3))
case("t-rest", i(1))
case("t-rest", i(1), i(2), i(3))
case("t-optrest", i(1))
case("t-optrest", i(1), i(2))
case("t-optrest", i(1), i(2), i(3), i(4))
# apply/funcall
for fnname, args in [("t-opt", [i(1), i(2)]), ("list", [i(1), i(2), i(3)])]:
    case("t-callrest", s(fnname), *args)
case("t-funcall", s("car"), lst([i(7), i(8)]))
case("t-funcall", s("cdr"), lst([i(7), i(8)]))
case("t-funcall", s("not"), nil)
for x, y, z in [(1, 2, 3), (10, 20, 30), (-1, 0, 5)]:
    case("t-use-clo", i(x), i(y), i(z))
case("t-apply80", s("list"), lst([i(3), i(4)]))
# destructive ops and symbol cells
for xs in [[i(1), i(2), i(3)], [i(5)], []]:
    case("t-nrev", lst(xs))
for a, b in [([i(1), i(2)], [i(3), i(4)]), ([], [i(3), i(4)]),
             ([i(1)], []), ([], [])]:
    case("t-nconc", lst(a), lst(b))
for name in ["foo-a", "foo-b"]:
    case("t-setv", s(name), lst([i(1), i(2)]))
case("t-setv", s("foo-n"), i(42))
for name in ["fn-x", "fn-y"]:
    case("t-fsetget", s(name))
for name in ["prop-x", "prop-y"]:
    case("t-putget", s(name), lst([i(9)]))
for a, b in [(nil, i(1)), (i(1), i(2)), (nil, nil),
             (lst([i(1)]), nil), (lst([i(1)]), i(5))]:
    case("t-or", a, b)
    case("t-and", a, b)
for a, b in [(i(1), i(2)), (nil, i(2))]:
    case("t-prog1", a, b)
for v in [i(1), i(2), i(99), strv("a", False), strv("b", False), nil]:
    case("t-switch2", v)
# error paths
for key in ["car", "cdr", "len", "aref", "aset", "nth", "memq", "arith",
            "sub", "cv", "cf", "cfun", "plus", "add1", "str=", "elt",
            "neg", "nthcdr0", "nthcdrbig", "assq", "zzz"]:
    case("t-err", s(key))
json.dump({"format": "lean-elc-cases", "version": 1, "objects": objs,
           "cases": cases}, open(out, "w"), separators=(",", ":"))
print(f"wrote {len(cases)} cases, {len(objs)} objects to {out}")
