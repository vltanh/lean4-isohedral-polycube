"""Independently replay root-index sampling and the binder-frame layout.

Polynomials are products of known rational linear factors, including repeats,
plus factors with no real roots. Dense interpolation recovers the coefficients
only from integer evaluations. Boolean trees use the same comparisons at every
sample. A separate token scanner is checked against recursive binder selection.
"""
from fractions import Fraction as Q
from random import Random
from verify_sturm_projection import ZERO, ONE, add, mul, scale, value

rng = Random(41023)


def interpolate(vals):
    out = ZERO
    for i, y in enumerate(vals):
        basis = ONE
        for j in range(len(vals)):
            if i != j:
                basis = scale(mul(basis, (-Q(j), Q(1))), Q(1, i-j))
        out = add(out, scale(basis, y))
    return out


def polynomial():
    if rng.randrange(8) == 0:
        return ZERO, []
    roots = [Q(rng.randrange(-4, 5), rng.randrange(1, 4)) for _ in range(rng.randrange(4))]
    p = (Q(rng.choice([-2, -1, 1, 3])),)
    for x in roots:
        p = mul(p, (-x, Q(1)))
    if rng.randrange(3) == 0:
        p = mul(p, (Q(1), Q(0), Q(1)))
    return p, sorted(set(roots))


def sample_check():
    labels = [polynomial() for _ in range(rng.randrange(1, 6))]
    d = max(0, max(len(p)-1 for p, _ in labels))
    for p, _ in labels:
        assert interpolate([value(p, Q(i)) for i in range(d+1)]) == p
    ranked = [Q(0)]
    for _, roots in labels:
        ranked.extend(roots[k] if k < len(roots) else Q(0) for k in range(d+1))
    candidates = {Q(0), *ranked, *(x-1 for x in ranked), *(x+1 for x in ranked)}
    candidates.update((a+b)/2 for a in ranked for b in ranked)
    roots = sorted({r for _, rr in labels for r in rr})
    reference = set(roots)
    if roots:
        reference.update([roots[0]-1, roots[-1]+1])
        reference.update((a+b)/2 for a, b in zip(roots, roots[1:]))
    else:
        reference.add(Q(0))

    def signvec(x):
        values = [value(p, x) for p, _ in labels]
        return tuple((v > 0)-(v < 0) for v in values)

    assert {signvec(x) for x in candidates} == {signvec(x) for x in reference}
    return 5*(1+len(labels))**2*(d+1)**2


def tree(h):
    if h == 0:
        return ('atom',)
    k = rng.choice(['atom', 'not', 'and', 'or', 'ex'])
    if k == 'atom':
        return (k,)
    if k in ['and', 'or']:
        return k, tree(h-1), tree(h-1)
    return k, tree(h-1)


def tokens(t):
    k, *children = t
    return [k, *(s for c in children for s in tokens(c)), *(['end'] if k == 'ex' else [])]


def blocks(t):
    k, *children = t
    if k == 'ex' and 'ex' not in tokens(children[0]):
        return [('bind', tuple(tokens(children[0])))]
    return [('copy', k), *(s for c in children for s in blocks(c)),
            *([('copy', 'end')] if k == 'ex' else [])]


def scan(ts):
    following, close = [], False
    for tok in reversed(ts):
        following.append(close)
        if tok in ['ex', 'end']:
            close = tok == 'end'
    out, inside = [], None
    for tok, next_close in zip(ts, reversed(following)):
        if inside is not None:
            if tok == 'end':
                out.append(('bind', tuple(inside)))
                inside = None
            else:
                inside.append(tok)
        elif tok == 'ex' and next_close:
            inside = []
        else:
            out.append(('copy', tok))
    assert inside is None
    return out


if __name__ == '__main__':
    candidates = sum(sample_check() for _ in range(600))
    for _ in range(10000):
        t = tree(7)
        assert scan(tokens(t)) == blocks(t)
    print(f'600 rational polynomial systems, {candidates:,} indexed sample sites, 10,000 binder trees')
