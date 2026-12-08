"""Replay binary parsing, packed operand transfers, and the Lean register schedules."""

from fractions import Fraction
from itertools import zip_longest
from pathlib import Path
import re

from verify_native_parser import form, parse, random_form
from verify_ground_evaluation import add, mul, num

kernel = (Path(__file__).parents[1] / "IsohedralPolycube/GroundKernel.lean").read_text()
schedules = kernel.split("def schedule (", 1)[1].split("theorem schedule_result", 1)[0]
pair_source = kernel.split("def pair (", 1)[1].split("def schedule", 1)[0]
pair_assign = re.findall(r"\.assign \.(\w+) (\w+) (\w+) (\w+)", pair_source)
assert len(pair_assign) == 3
clear = list(map(int, re.search(r"let finish := \(\[([^]]+)\]", schedules)[1].split(",")))
stats = {"lines": 0, "ticks": 0, "peak_mass": 0}


def schedule(op):
    body = re.search(r"\| \." + op + r"(?: eq)? => ([^\n]+)", schedules)[1]
    lines = []
    for ins in re.finditer(r"pair [\d ]+|\.assign (?:\.mul|\(\.compare eq\)) [\d ]+|\.clear \d+", body):
        fields = ins[0].strip().split()
        if fields[0] == "pair":
            names = dict(zip(["out", "a", "b", "c", "d"], fields[1:]))
            lines.extend((p, *(int(names.get(z, z)) for z in args)) for p, *args in pair_assign)
        elif fields[0] == ".clear":
            lines.append(("clear", int(fields[1])))
        else:
            lines.append(("compare" if ".compare" in fields[1] else "mul", *map(int, fields[-3:])))
    return lines + [("clear", i) for i in clear]


def product_ticks(x, y):
    rounds = sum(9*y + 6*i + 8 for i in range(1, x+1))
    return 3*x + 1 + 9*y + 4 + rounds + 3*y + 6*(x+y) + 6


def primitive(op, x, y, eq):
    a, b, m = len(x), len(y), max(len(x), len(y))
    if op == "mul":
        z, ticks = mul(x, y), product_ticks(a, b)
        assert num(z) == num(x)*num(y) and len(z) == a+b
    elif op == "add":
        z, ticks = add(x, y), 6*m + 3 + 3*b + 8
        assert num(z) == num(x)+num(y) and len(z) == m+1
    else:
        order = 0
        for u, v in zip_longest(x, y, fillvalue=0):
            if u != v:
                order = u-v
        z, ticks = [order == 0 if eq else order <= 0], 6*m + 3*b + 8
        assert z == [num(x) == num(y) if eq else num(x) <= num(y)]
    assert ticks <= 100*(a+b+1)**2
    return z, ticks


def arithmetic(op, eq, x, y):
    regs = list(x) + list(y) + [[] for _ in range(14)]
    initial = max(map(len, x)) + max(map(len, y))
    total = budget = 0
    for word, dst, *operands in schedule(op):
        bound = max(map(len, regs))
        if word == "clear":
            ticks = 3*len(regs[dst])
            regs[dst] = []
        else:
            l, r = (regs[i] for i in operands)
            fresh, work = primitive(word, l, r, eq)
            ticks = 6*len(l)+1 + 6*len(r)+1 + work + 3*len(regs[dst]) + 6*len(fresh)+1 + 4
            regs[dst] = fresh
        assert ticks <= 1000*(bound+1)**2
        assert max(map(len, regs)) <= 2*bound+1
        total += ticks+1
        budget = 1001+4*budget
        stats["lines"] += 1
    assert total <= budget*(initial+1)**2
    stats["ticks"] += total
    assert not any(regs[:6] + regs[9:])
    return regs[6:9]


def refterm(t):
    op, *a = t
    if op == "var":
        return Fraction(0)
    if op == "rat":
        return a[0]
    l, r = map(refterm, a)
    return l+r if op == "add" else l*r


def reference(f):
    op, *a = f
    if op in ("bot", "ex"):
        return False
    if op in ("eq", "le"):
        l, r = map(refterm, a)
        return l == r if op == "eq" else l <= r
    if op == "neg":
        return not reference(a[0])
    l, r = map(reference, a)
    return l and r if op == "conj" else l or r


def process(f):
    raw, _ = form(f)
    tape = parse(raw)
    fields = [[], [], []]
    levels, payload, bools = [], [], []

    def push(words):
        for bank, w in zip(fields, words):
            bank[:0] = w + [None]
        levels.insert(0, bool(levels))

    def pop():
        levels.pop(0)
        words = []
        for bank in fields:
            i = bank.index(None)
            words.append(bank[:i])
            del bank[:i+1]
        return words

    def mass():
        lens = []
        for bank in fields:
            rows, k = [], 0
            for item in bank:
                if item is None:
                    rows.append(k)
                    k = 0
                else:
                    k += 1
            assert len(rows) == len(levels) and k == 0
            lens.append(rows)
        return len(payload) + len(bools) + sum(max(row)+1 for row in zip(*lens))

    m = 0
    for tag, *args in reversed(tape):
        if tag == "bit":
            payload.append(args[0])
        elif tag == "rat":
            def field():
                k = 0
                while payload.pop():
                    k += 1
                return [payload.pop() for _ in range(k)]
            sign = payload.pop()
            mag, den = field(), field()
            assert not payload
            push([[], mag, den] if sign else [mag, [], den])
        elif tag == "var":
            push([[], [], [1]])
        elif tag in ("add", "mul", "atom"):
            assert levels[0]
            op = {"add": "plus", "mul": "times", "atom": "test"}[tag]
            result = arithmetic(op, args[0] if args else False, pop(), pop())
            if tag == "atom":
                assert result[1:] == [[], []] and len(result[0]) == 1
                bools.append(result[0][0])
            else:
                push(result)
        elif tag == "bot":
            bools.append(False)
        elif tag == "ex":
            bools[-1] = False
        elif tag == "neg":
            bools[-1] = not bools[-1]
        elif tag in ("conj", "disj"):
            l, r = bools.pop(), bools.pop()
            bools.append(l and r if tag == "conj" else l or r)
        new = mass()
        assert new <= m+3
        stats["peak_mass"] = max(stats["peak_mass"], new)
        m = new
    assert not any(fields) and not levels and not payload
    assert bools == [reference(f)]
    return len(raw)


if __name__ == "__main__":
    samples = [random_form(5) for _ in range(600)]
    q = Fraction(-2**64+17, 2**48+1)
    a, b = ("rat", q), ("rat", -q)
    samples += [("eq", ("add", a, b), ("rat", Fraction(0))),
                ("le", ("mul", a, b), a), ("le", a, ("mul", a, b))]
    src = sum(process(f) for f in samples)
    print(f"{len(samples)} binary formulas, {src:,} bits, {stats['lines']:,} register instructions, "
          f"{stats['ticks']:,} arithmetic stack transitions, peak interpreter mass {stats['peak_mass']}")
