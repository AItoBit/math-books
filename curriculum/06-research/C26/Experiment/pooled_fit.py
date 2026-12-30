"""Exercises 23.3 and 23.4. Sum the exact probability mass over all sample words."""
from fractions import Fraction as Q
from itertools import product
from math import comb
import json


def weighted_fit(word, p):
    # The first response is +1, the second is -1 in the same units.
    weights = [1/(2*(p if sign == 1 else 1-p)) for sign in word]
    curvature = sum(weights) / len(word)
    tilt = sum(w*y for w, y in zip(weights, word)) / len(word)
    return curvature, tilt, tilt/curvature


def moments(size, p):
    q = 1-p
    runs = 0
    total = gram = slope = pooled = separate = squared = balanced = 0
    for word in product((1, -1), repeat=size):
        k = word.count(1)
        mass = p**k * q**(size-k)
        curvature, tilt, estimate = weighted_fit(word, p)
        if estimate != (k*q - (size-k)*p)/(k*q + (size-k)*p):
            raise ArithmeticError("Pooled normal equation")
        total += mass
        gram += mass * curvature
        slope += mass * tilt
        pooled += mass * estimate
        separate += mass * Q(sum(word), size)
        squared += mass * estimate**2
        if estimate**2 <= Q(1, 4):
            balanced += mass
        runs += 1
    if (total, gram, slope, separate) != (1, 1, 0, 2*p-1):
        raise ArithmeticError("First moments")
    if size == 2 and pooled != (2*p-1)*(1-2*p*q):
        raise ArithmeticError("Pooled bias at two draws")
    if p == q:
        probabilities = sum(comb(size,k) for k in range(size+1) if size <= 4*k <= 3*size)
        if pooled != 0 or squared != Q(1, size) or balanced != Q(probabilities, 2**size):
            raise ArithmeticError("Uniform balance")
    return dict(rows=size, words=runs, first_row_probability=str(p),
                mean_curvature=str(gram), mean_slope=str(slope),
                mean_local_fit=str(separate), mean_pooled_fit=str(pooled),
                mean_squared_displacement=str(squared), within_half=str(balanced))


def adaptive():
    words = list(product((1, -1), repeat=2))
    chosen = [tuple(-a for a in w) if w == (-1,-1) else w for w in words]
    estimates = [weighted_fit(w, Q(1, 2))[2] for w in chosen]
    return dict(original=words, chosen=chosen,
                mean_fit=str(sum(estimates)/4),
                mean_square=str(sum(x*x for x in estimates)/4),
                left_positive=sum(w[0] == 1 for w in chosen),
                right_positive=sum(w[1] == 1 for w in chosen),
                both_positive=chosen.count((1,1)))


if __name__ == "__main__":
    results = [moments(n,p) for p in (Q(1,2), Q(3,4)) for n in (1,2,3,4,8,10)]
    print(json.dumps(dict(fixed=results, adaptive=adaptive()),indent=2))
