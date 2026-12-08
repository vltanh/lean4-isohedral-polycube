"""Replay the native parser and innermost-binder splitter on binary source formulas."""

from fractions import Fraction
from random import Random

rng = Random(0xC0B3)
TAGS = ["bot", "eq", "le", "neg", "conj", "disj", "ex"]
INDICES = [0, 1, 17, 595, 596, 597, 598, 1024, 2**200 + 1]


def nat(n):
    bits = [(n >> i) & 1 for i in range(n.bit_length())]
    return [1] * len(bits) + [0] + bits


def index(i):
    return i if i < 597 else None


def term(t):
    op, *args = t
    if op == "var":
        return [0, 0] + nat(args[0]), [("var", index(args[0]))]
    if op == "rat":
        q, = args
        bits = [q < 0] + nat(abs(q.numerator)) + nat(q.denominator)
        return [0, 1] + bits, [("rat",)] + [("bit", b) for b in bits]
    a, b = map(term, args)
    return [1, op == "mul"] + a[0] + b[0], [(op,)] + a[1] + b[1]


def form(f):
    op, *args = f
    head = nat(TAGS.index(op))
    if op == "bot":
        return head, [(op,)]
    if op in ("eq", "le"):
        a, b = map(term, args)
        return head + a[0] + b[0], [("atom", op == "eq")] + a[1] + [("between",)] + b[1] + [("endAtom",)]
    if op == "ex":
        i, child = args
        raw, toks = form(child)
        return head + nat(i) + raw, [(op, index(i))] + toks + [("endEx",)]
    children = list(map(form, args))
    return head + sum((c[0] for c in children), []), [(op,)] + sum((c[1] for c in children), [])


def parse(raw):
    jobs, output = [("form",)], []
    at = ticks = value = power = steps = 0
    pc = ("run",)

    def read():
        nonlocal at
        b = raw[at]
        at += 1
        return b

    while jobs or pc != ("run",):
        steps += 1
        phase, *args = pc
        if phase == "run":
            job, *fields = jobs.pop()
            if job == "form":
                pc = ("width", "tag")
            elif job == "field":
                pc = ("width", *fields)
            elif job == "emit":
                output.append((fields[0],))
            elif job == "sign":
                output.append(("bit", read()))
            else:
                assert job == "term"
                pc = ("second", read())
        elif phase == "second":
            first, = args
            b = read()
            if not (first or b):
                pc = ("width", "var")
            else:
                pc = ("run",)
                if first:
                    output.append(("mul" if b else "add",))
                    jobs.extend([("term",), ("term",)])
                else:
                    output.append(("rat",))
                    jobs.extend([("field", "literal"), ("field", "literal"), ("sign",)])
        elif phase == "width":
            field, = args
            b = read()
            if field == "literal":
                output.append(("bit", b))
            if b:
                ticks += 1
            else:
                value, power, pc = 0, 1, ("payload", field)
        else:
            assert phase == "payload"
            field, = args
            if ticks:
                b = read()
                ticks -= 1
                value, power = min(597, value + b * power), min(597, 2 * power)
                if field == "literal":
                    output.append(("bit", b))
            else:
                pc = ("run",)
                if field in ("var", "binder"):
                    output.append(("var" if field == "var" else "ex", index(value)))
                elif field == "tag":
                    op = TAGS[value]
                    if op in ("eq", "le"):
                        output.append(("atom", op == "eq"))
                        jobs.extend([("emit", "endAtom"), ("term",), ("emit", "between"), ("term",)])
                    elif op == "ex":
                        jobs.extend([("emit", "endEx"), ("form",), ("field", "binder")])
                    else:
                        output.append((op,))
                        jobs.extend([("form",)] * {"bot": 0, "neg": 1, "conj": 2, "disj": 2}[op])
    assert at == len(raw) and ticks == 0 and steps <= 30 * len(raw)
    return output


def split(toks):
    upcoming, suffix, chunks = False, [], []
    for t in reversed(toks):
        suffix.append(upcoming)
        if t[0] in ("endEx", "ex"):
            upcoming = t[0] == "endEx"
    active = None
    for t, close in zip(toks, reversed(suffix)):
        if active is not None:
            if t[0] == "endEx":
                chunks.append(active)
                active = None
            else:
                active.append(t)
        elif t[0] == "ex" and close:
            active = [t, ("zero",)]
        else:
            chunks.append([("pad",), ("pad",), t])
    assert active is None
    return chunks


def structural_chunks(f):
    op, *args = f
    if op in ("bot", "eq", "le"):
        return [[("pad",), ("pad",), t] for t in form(f)[1]]
    if op == "ex":
        i, sub = args
        body = form(sub)[1]
        start = ("ex", index(i))
        if not any(t[0] == "ex" for t in body):
            return [[start, ("zero",)] + body]
        return [[("pad",), ("pad",), start]] + structural_chunks(sub) + [[("pad",), ("pad",), ("endEx",)]]
    return [[("pad",), ("pad",), (op,)]] + sum(map(structural_chunks, args), [])


def random_term(depth):
    if depth and rng.randrange(3) == 0:
        return rng.choice(["add", "mul"]), random_term(depth - 1), random_term(depth - 1)
    if rng.randrange(2):
        return "var", rng.choice(INDICES)
    return "rat", Fraction(rng.randrange(-100, 101), rng.randrange(1, 101))


def random_form(depth):
    op = rng.choice(TAGS if depth else TAGS[:3])
    if op == "bot":
        return (op,)
    if op in ("eq", "le"):
        return op, random_term(4), random_term(4)
    if op == "ex":
        return op, rng.choice(INDICES), random_form(depth - 1)
    if op == "neg":
        return op, random_form(depth - 1)
    return op, random_form(depth - 1), random_form(depth - 1)


def main():
    huge = Fraction(-(2**513 + 17), 2**381 + 1)
    terms = [("var", i) for i in INDICES] + [("rat", q) for q in (huge, Fraction(0), Fraction(-1, 3))]
    cases = [("eq", a, b) for a in terms for b in terms]
    cases += [("ex", i, ("le", ("var", i), ("rat", huge))) for i in INDICES]
    cases += [random_form(5) for _ in range(1000)]
    bits = 0
    for f in cases:
        raw, want = form(f)
        got = parse(raw)
        assert got == want and split(got) == structural_chunks(f)
        bits += len(raw)
    print(f"{len(cases)} formulas, {bits} source bits; parser, splitter and clock replayed")


if __name__ == "__main__":
    main()
