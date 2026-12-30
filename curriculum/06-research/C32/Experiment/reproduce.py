"""Integer and rational experiments from C32. Python 3.10+, no packages."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
import json


def chain(scale, blocks):
    values = [scale]
    for _ in range(blocks):
        b = values[-1]
        c = b*b
        assert c-b*b == 0 and (c-1)-b*b < 0
        values.append(c)
    assert values[-1] == scale**(2**blocks)
    return dict(scale=scale, blocks=blocks, numerator=values,
                bit_lengths=[n.bit_length() for n in values])


def gram():
    def form(t, u, v, w):
        return u*u + 2*t*u*w + (2-2*t)*v*v + w*w

    grid = [Q(k, 4) for k in range(-8, 9)]
    samples = []
    for t in grid:
        for x in grid:
            assert form(t, 1, x, x*x) == (1+x*x)**2
        tests = [form(t, 1, 0, 1), form(t, 1, 0, -1), form(t, 0, 1, 0)]
        assert (min(tests) >= 0) == (-1 <= t <= 1)
        samples.append(dict(t=str(t), directions=list(map(str, tests))))
    return dict(monomial_checks=len(grid)**2, pencil=samples)


def motzkin():
    grid = [Q(k, 4) for k in range(-8, 9)]
    zeros, exceptional = [], []
    for x, y in product(grid, repeat=2):
        r = x*x + y*y
        m = 1+x**4*y*y+x*x*y**4-3*x*x*y*y
        a, b, c = x*y*(r-2), x*(y*y-1), y*(x*x-1)
        assert r*m == a*a + b*b + c*c
        if r == 0:
            exceptional.append([str(x), str(y), str(m)])
            assert m == 1
        assert m >= 0
        assert (m == 0) == (x*x == y*y == 1)
        if m == 0:
            zeros.append([str(x), str(y)])
    return dict(grid_size=len(grid)**2, zeros=zeros, at_zero_multiplier=exceptional)


def crossing(x, r):
    i, j, k = r
    return int(x[i] != x[j]) + int(x[j] != x[k]) + int(x[k] != x[i])


def weight(bits):
    return -1 if len(set(bits)) == 1 else 3


def signed():
    worlds = list(product(range(2), repeat=3))
    def read(f):
        return sum(weight(x)*f(x) for x in worlds)

    count = 0
    for a, b, c, d in product(range(-3, 4), repeat=4):
        direct = read(lambda x: (a+b*x[0]+c*x[1]+d*x[2])**2)
        residuals = (b-c)**2 + (c-d)**2 + (d-b)**2
        factor = 4*(2*a+b+c+d)**2 + 2*residuals
        assert direct == factor >= 0
        count += 1
    score = lambda x: crossing(x, (0, 1, 2))
    mass = read(lambda _: 1)
    value = read(score)
    second = read(lambda x: (2-score(x))**2)
    assert (mass, value, second) == (16, 36, -8)
    return dict(worlds=[dict(bits=x, weight=weight(x), cut=score(x)) for x in worlds],
                mass=mass, value=value, normalized=str(Q(value, mass)),
                affine_checks=count, quadratic_root_energy=second)


def clusters():
    colors = (0, 1, 2, 2, 1, 0)
    triples = [(0, 1, 2), (0, 1, 3), (0, 4, 3), (5, 4, 3)]
    assert all(tuple(colors[i] for i in r) == (0, 1, 2) for r in triples)
    score = lambda x: sum(crossing(x, r) for r in triples)
    counts = Counter(score(x) for x in product(range(2), repeat=len(colors)))
    lift = lambda y: tuple(y[i] for i in colors)
    value = sum(weight(y)*score(lift(y)) for y in product(range(2), repeat=3))
    witness = lift((1, 0, 0))
    assert max(counts) == score(witness) == 2*len(triples)
    assert value == 36*len(triples)
    return dict(colors=colors, triples=triples, histogram=dict(sorted(counts.items())),
                level_one=str(Q(value, 16)), witness=witness, actual=max(counts))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to keep the checks enabled")
    print(json.dumps(dict(chain=chain(3, 6), gram=gram(), motzkin=motzkin(),
                          signed=signed(), clusters=clusters()), indent=2))
