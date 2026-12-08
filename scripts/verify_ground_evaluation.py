"""Check signed three-word arithmetic and right-to-left native formula evaluation.

Reference values use fractions.Fraction. The replay uses only unsigned digit
columns, keeps both partial numerators, and retains the specified word widths.
"""
from fractions import Fraction
from itertools import zip_longest
from random import Random


def bits(n):
    return [(n >> i) & 1 for i in range(n.bit_length())]


def add(x, y):
    out, carry = [], 0
    for a, b in zip_longest(x, y, fillvalue=0):
        a = a+b+carry
        out.append(a % 2)
        carry = a // 2
    return out + [carry]


def mul(x, y):
    out = [0]*len(y)
    for width, b in enumerate(reversed(x), start=1):
        out = add(y if b else [0]*len(y), [0]+out)[:width+len(y)]
    return out


def num(w):
    return sum(b << i for i, b in enumerate(w))


def lit(q):
    return bits(max(0, q.numerator)), bits(max(0, -q.numerator)), bits(q.denominator)


def binary(op, u, v):
    a, b, c = u
    x, y, z = v
    if op == 'add':
        p, n = add(mul(a, z), mul(x, c)), add(mul(b, z), mul(y, c))
    else:
        p, n = add(mul(a, x), mul(b, y)), add(mul(b, x), mul(a, y))
    out = p, n, mul(c, z)
    assert max(map(len, out)) <= max(map(len, u)) + max(map(len, v)) + 1
    return out


def comparison(eq, u, v):
    a, b, c = u
    x, y, z = v
    left, right = add(mul(a, z), mul(y, c)), add(mul(b, z), mul(x, c))
    order = 0
    for i, j in zip_longest(left, right, fillvalue=0):
        if i != j:
            order = i-j
    return order == 0 if eq else order <= 0


def field(n):
    w = bits(n)
    return [1]*len(w) + [0] + w


def term(r, d):
    if not d or r.randrange(3) == 0:
        if r.randrange(7) == 0:
            return ['var'], Fraction(0)
        q = Fraction(r.randrange(-11, 12), r.randrange(1, 13))
        raw = [q < 0]+field(abs(q.numerator))+field(q.denominator)
        return ['rat', *(('bit', b) for b in raw)], q
    a, x = term(r, d-1)
    b, y = term(r, d-1)
    return (['add']+a+b, x+y) if r.randrange(2) else (['mul']+a+b, x*y)


def formula(r, d):
    if not d or r.randrange(4) == 0:
        if r.randrange(8) == 0:
            return ['bot'], False
        a, x = term(r, 3)
        b, y = term(r, 3)
        eq = bool(r.randrange(2))
        return [('atom', eq), *a, 'between', *b, 'end'], x == y if eq else x <= y
    a, x = formula(r, d-1)
    if r.randrange(3) == 0:
        return ['not']+a, not x
    b, y = formula(r, d-1)
    return (['and']+a+b, x and y) if r.randrange(2) else (['or']+a+b, x or y)


def run(w):
    nums, bools, raw = [], [], []
    for tok in reversed(w):
        if isinstance(tok, tuple):
            tag, arg = tok
            if tag == 'bit':
                raw.append(arg)
            else:
                bools.append(comparison(arg, nums.pop(), nums.pop()))
        elif tok == 'rat':
            stream = iter(reversed(raw))
            negative = next(stream)

            def take():
                width = 0
                while next(stream):
                    width += 1
                return [next(stream) for _ in range(width)]

            mag, den = take(), take()
            assert next(stream, None) is None
            nums.append(([], mag, den) if negative else (mag, [], den))
            raw.clear()
        elif tok == 'var':
            nums.append(lit(Fraction(0)))
        elif tok in ('add', 'mul'):
            nums.append(binary(tok, nums.pop(), nums.pop()))
        elif tok == 'not':
            bools.append(not bools.pop())
        elif tok == 'bot':
            bools.append(False)
        elif tok in ('and', 'or'):
            x, y = bools.pop(), bools.pop()
            bools.append((x and y) if tok == 'and' else (x or y))
    assert not raw and not nums and len(bools) == 1
    return bools[0]


if __name__ == '__main__':
    r = Random(3301)
    total = 0
    for _ in range(1200):
        word, reference = formula(r, 4)
        assert run(word) == reference
        total += len(word)
    for i in range(101):
        a, b = r.getrandbits(i), r.getrandbits(127-i)
        assert num(mul(bits(a), bits(b))) == a*b
    print(f'1,200 formula trees; {total:,} native tokens; 101 wide binary products')
