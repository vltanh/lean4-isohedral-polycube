"""Compare guarded affine projection to exact interval intersection, independently of Lean."""

from fractions import Fraction as Rat
from itertools import product
from random import Random


def truth(formula, values):
    if isinstance(formula, int):
        return values[formula]
    op, *args = formula
    if op == "not":
        return not truth(args[0], values)
    left, right = (truth(arg, values) for arg in args)
    return left and right if op == "and" else left or right


def interval_nonempty(rows, pattern):
    low, high = None, None
    low_closed = high_closed = True
    for (a, b), weak in zip(rows, pattern, strict=True):
        if not a:
            if (b <= 0) != weak:
                return False
            continue
        crossing = Rat(-b, a)
        if (a < 0) == weak:
            if low is None or crossing > low:
                low, low_closed = crossing, weak
            elif crossing == low:
                low_closed &= weak
        elif high is None or crossing < high:
            high, high_closed = crossing, weak
        elif crossing == high:
            high_closed &= weak
    return low is None or high is None or low < high or low == high and low_closed and high_closed


def projected_patterns(rows):
    roots = [(-a * b, a * a) for a, b in rows]
    samples = [(0, 1), *roots]
    samples.extend((n + s * d, d) for n, d in roots for s in (-1, 1))
    samples.extend((n * e + m * d, 2 * d * e) for n, d in roots for m, e in roots)
    return {tuple(d * b + a * n <= 0 for a, b in rows) for n, d in samples if d > 0}


def run():
    rng = Random(8271)
    assignments = list(product(range(-2, 3), repeat=2))
    checked = 0
    for _ in range(160):
        # Slopes can be identically zero or vanish at selected parameter values.
        parameters = [[rng.randrange(-2, 3) for _ in range(6)] for _ in range(rng.randrange(1, 7))]
        indices = list(range(len(parameters)))
        formula = indices[0]
        for j in indices[1:]:
            formula = (rng.choice(["and", "or"]), ("not", formula), j)
        for p, q in assignments:
            rows = [(a + b*p + c*p*q, x + y*q + z*p*p) for a,b,c,x,y,z in parameters]
            exact = {bits for bits in product((False, True), repeat=len(rows))
                     if interval_nonempty(rows, bits)}
            got = projected_patterns(rows)
            assert got == exact, (rows, got ^ exact)
            assert any(truth(formula, bits) for bits in got) == any(truth(formula, bits) for bits in exact)
            checked += 1
    print(f"{checked:,} rational parameter assignments matched every realizable sign pattern")


if __name__ == "__main__":
    run()
