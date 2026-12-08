"""Exact replay of the one-coordinate Sturm projection using only Python's standard library.

The independently enumerated cells include rational roots and the two roots
of x²−2. Integer-pair signs give exact comparisons in Q(√2).
"""
from fractions import Fraction as Q
from itertools import product
from random import Random

ZERO, ONE, X = (), (Q(1),), (Q(0), Q(1))


def trim(a):
    a = list(a)
    while a and not a[-1]:
        a.pop()
    return tuple(a)


def add(a, b):
    return trim((a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)
                for i in range(max(len(a), len(b))))


def scale(a, c):
    return trim(c * x for x in a)


def mul(a, b):
    if not a or not b:
        return ZERO
    vals = [Q(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            vals[i + j] += x * y
    return trim(vals)


def remainder(p, q):
    while len(p) >= len(q):
        p = add(p, (Q(0),) * (len(p) - len(q)) + scale(q, -p[-1] / q[-1]))
    return p


def shift(p, k):
    out = ZERO
    for c in reversed(p):
        out = add(mul(out, (k, Q(1))), (c,))
    return out


def probe(p):
    dp = trim(i * p[i] for i in range(1, len(p)))
    return mul(mul(mul(mul(X, p), dp or ONE), shift(p, 1)), shift(p, -1))


def sign(x):
    return (x > 0) - (x < 0)


def value(p, x):
    out = 0
    for c in reversed(p):
        out = x * out + c
    return out


def variations(seq, x):
    signs = [s for p in seq if (s := sign(value(p, x)))]
    return sum(a != b for a, b in zip(signs, signs[1:]))


def sturm(p, g):
    b = 1 + max((abs(a) for a in p[:-1]), default=0) / abs(p[-1])
    a, q = p, mul(g, trim(i * p[i] for i in range(1, len(p))))
    seq = []
    while a:
        seq.append(a)
        a, q = q, scale(remainder(a, q), -1) if q else ZERO
    return variations(seq, -b) - variations(seq, b)


def table(f, ps):
    op, *args = f
    if op in ('le', 'eq'):
        p = ps[args[0]]
        return ([(ONE, Q(1)), (p, Q(-1, 2)), (mul(p,p), Q(-1, 2))] if op == 'le'
                else [(ONE, Q(1)), (mul(p,p), Q(-1))])
    flip = lambda a: [(ONE, Q(1))] + [(p, -c) for p, c in a]
    both = lambda a, b: [(mul(p, q), x*y) for (p, x), (q, y) in product(a, b)]
    a = table(args[0], ps)
    if op == 'not':
        return flip(a)
    b = table(args[1], ps)
    return both(a,b) if op == 'and' else flip(both(flip(a), flip(b)))


def truth(f, s):
    op, *a = f
    if op == 'le': return s[a[0]] <= 0
    if op == 'eq': return s[a[0]] == 0
    if op == 'not': return not truth(a[0], s)
    if op == 'and': return truth(a[0], s) and truth(a[1], s)
    return truth(a[0], s) or truth(a[1], s)


def surd_sign(a, b):
    if not a or not b or sign(a) == sign(b):
        return sign(a) or sign(b)
    return sign(a) * sign(a*a - 2*b*b)


def at_surd(p, x):
    a, b = 0, 0
    for c in reversed(p):
        a, b = 2*x*b+c, x*a
    return surd_sign(a,b)


def run():
    rng = Random(7291)
    roots = [-2, -1, 0, 1, 2]
    factors = [((-Q(r), Q(1)), r) for r in roots]
    factors.append(((-Q(2), Q(0), Q(1)), 'surd'))
    trials = 224
    for it in range(trials):
        ps, included = [], set()
        for _ in range(2):
            p = trim([Q(rng.randint(-2, 2))])
            for _ in range(rng.randrange(3)):
                fac, root = rng.choice(factors)
                p = mul(p, fac)
                if p: included.add(root)
            ps.append(p)
        # Every interval cut by any allowed boundary has a listed rational interior sample.
        samples = [Q(i, 4) for i in range(-12, 13)]
        signs = [[sign(value(p, x)) for p in ps] for x in samples]
        signs += [[at_surd(p, x) for p in ps] for x in (-1, 1)]
        a = (rng.choice(('eq','le')), 0)
        b = (rng.choice(('eq','le')), 1)
        if it & 1: a = ('not',a)
        if it & 2: b = ('not',b)
        f = (rng.choice(('and','or')),a,b)
        if it & 4: f = ('not',f)
        carrier = mul(ps[0] or ONE, ps[1] or ONE)
        p = probe(carrier)
        observed = sum(c*sturm(p,g) for g,c in table(f,ps))
        assert observed.denominator == 1 and observed >= 0
        assert (observed > 0) == any(truth(f,s) for s in signs), (it, ps, f)
    print(f"{trials} exact Sturm decisions agreed with independent rational and quadratic-irrational samples")


if __name__ == '__main__':
    run()
