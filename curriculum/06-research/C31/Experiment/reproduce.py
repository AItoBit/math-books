"""Exact calculations for First-Order Methods, Chapters 62–67.

Run with Python 3.10 or newer. No third-party dependencies. Fractions
are printed as strings. A pair [a,b] represents a + b sqrt(2).
"""
from fractions import Fraction as F
from itertools import product
import json


def sample(x, left, right):
    slope = min(right, max(-left, x))
    return slope * x - slope**2 / 2, slope


def trajectory(steps, left, right):
    x = F(1)
    path = []
    for step in (*steps, None):
        value, slope = sample(x, F(left), F(right))
        path.append(dict(x=str(x), value=str(value), gradient=str(slope)))
        if step is not None:
            x -= step * slope
    return path


def certificate(x, h, left, right):
    f, a = sample(x, left, right)
    y = x - h * a
    g, b = sample(y, left, right)
    A = a * x - f - a**2 / 2
    D = b * y - g - b**2 / 2
    B = f - g - h * b * a - (a - b)**2 / 2
    c = 1 + 2 * h
    square = (x - c * (a + b) / 2)**2
    remainder = c * (4 - c) * (a - b)**2 / 4
    assert min(A, D, B, square, remainder) >= 0
    assert x**2 - 2 * c * g == c * (A + D + B) + square + remainder
    return x**2 == 2 * c * g


def grid():
    # Distinct data sets can produce identical one-step transcripts.
    starts = [F(i, 4) for i in range(-8, 9)]
    steps = [F(i, 4) for i in range(7)]
    widths = [F(i, 4) for i in range(1, 5)]
    outcomes = [certificate(*data) for data in product(starts, steps, widths, widths)]
    return dict(cases=len(outcomes), equalities=sum(outcomes))


def mul(u, v):
    a, b = u
    c, d = v
    return a*c + 2*b*d, a*d + b*c


def power(k):
    z = (1, 0)
    base = (1, 1) if k >= 0 else (-1, 1)
    for _ in range(abs(k)):
        z = mul(z, base)
    return z


def silver(levels):
    steps = [(0, 1)]
    for k in range(1, levels + 1):
        total = (sum(a for a, _ in steps), sum(b for _, b in steps))
        x = (1, 0)
        for a, b in steps:
            x = mul(x, (1-a, -b))
        u, v = power(k-1)
        spike = mul(x, (-u, -v))
        assert len(steps) + 1 == 2**k
        assert (1+total[0], total[1]) == power(k)
        assert mul(x, (-1, 0)) == power(-k)
        assert spike == power(-1)
        yield dict(k=k, length=len(steps), total=total, endpoint=x, next_point=spike)
        steps = steps + [(1+u, v)] + steps


def main():
    cases = [
        ("quadratic", (F(3, 2),), 2, 2, "1/8"),
        ("threshold_one_quarter", (F(3, 2),), F(1, 4), F(1, 4), "1/8"),
        ("symmetric_13", (1, 3), F(1, 3), F(1, 3), "1/18"),
        ("symmetric_31", (3, 1), F(1, 3), F(1, 3), "0"),
        ("asymmetric_13", (1, 3), F(2, 3), 1, "0"),
        ("asymmetric_31", (3, 1), F(2, 3), 1, "2/3"),
    ]
    paths = {}
    for name, steps, left, right, expected in cases:
        paths[name] = trajectory(steps, left, right)
        assert paths[name][-1]["value"] == expected
    print(json.dumps(dict(paths=paths, certificate_grid=grid(), silver=list(silver(8))),
                     indent=2))


if __name__ == "__main__":
    main()
