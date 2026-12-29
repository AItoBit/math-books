"""Exact probe census for C26, Chapters 46, 49, 51 and 58–60.
Python 3.10+, standard library only. Prints deterministic JSON to stdout.
"""
from fractions import Fraction as F
from itertools import product
from collections import Counter
import json


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def describe(samples):
    mean = F(sum(samples), len(samples))
    variance = sum((value-mean)**2 for value in samples) / len(samples)
    return {"count": len(samples), "mean": str(mean), "variance": str(variance),
            "histogram": {str(k): v for k, v in sorted(Counter(samples).items())}}


def census(u):
    # The operator is I + uuᵀ. Each probe has norm squared n.
    n = len(u)
    energy = dot(u, u)
    assert energy > 0
    samples = {name: [] for name in
               ("sign", "coordinate", "axis", "leading", "control")}
    for z in product((-1, 1), repeat=n):
        inner = dot(u, z)
        y = tuple(a+b*inner for a, b in zip(z, u, strict=True))
        raw = dot(z, y)
        samples["sign"].append(raw)
        # Deflate e₁. Its exact part is 1 + u₁².
        samples["axis"].append(1+u[0]**2+n-1+dot(u[1:], z[1:])**2)
        # Deflate u. Leftover is the orthogonal complement of its span.
        samples["leading"].append(1+energy+n-F(inner**2, energy))
        # An exact rank-one control variate with known trace.
        samples["control"].append(raw-inner**2+energy)
    samples["coordinate"] = [n*(1+a*a) for a in u]
    stats = {k: describe(v) for k, v in samples.items()}
    assert all(F(d["mean"]) == n+energy for d in stats.values())
    predicted = 4*sum(u[i]**2*u[j]**2 for i in range(n) for j in range(i+1,n))
    assert F(stats["sign"]["variance"]) == predicted
    assert F(stats["leading"]["variance"]) == F(predicted, energy**2)
    return stats


def omitted_column():
    probes = list(product((-1, 1), repeat=2))
    estimates = []
    for x, y in product(probes, repeat=2):
        a = 1 + dot(y,y) - F(dot(x,y)**2,dot(x,x))
        b = 1 + dot(x,x) - F(dot(y,x)**2,dot(y,y))
        assert a == b and (a-2)**2 == 1
        estimates.append((a+b)/2)
    return describe(estimates)


def allocation(budget):
    # Two pilot widths and their exact variances from the census.
    options = {"plain": (0,196), "axis": (1,16), "leading": (2,1)}
    risks = {key: F(var,budget-cost) for key,(cost,var) in options.items()
             if budget > cost}
    return {k: str(v) for k,v in risks.items()}


def main():
    data = {"mixed": census((3,2,1,0)), "diagonal": census((1,0,0,0)),
            "leave_one_out": omitted_column(),
            "allocation": {str(b):allocation(b) for b in range(1,7)}}
    assert data["mixed"]["sign"]["variance"] == "196"
    assert data["mixed"]["axis"]["variance"] == "16"
    assert data["mixed"]["leading"]["variance"] == "1"
    print(json.dumps(data, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
