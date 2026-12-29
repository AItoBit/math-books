"""Count lower-tail events on the entire sample space of short sign rows."""
from collections import Counter
from fractions import Fraction
from itertools import product
import json
from math import comb


def distribution(coefficients, rows):
    energies = Counter(
        sum(x*z for x, z in zip(coefficients, signs))**2
        for signs in product((-1, 1), repeat=len(coefficients))
    )
    totals = Counter({0: 1})
    for _ in range(rows):
        updated = Counter()
        for v, n in totals.items():
            for w, k in energies.items():
                updated[v+w] += n*k
        totals = updated
    runs = 2**(len(coefficients)*rows)
    reference = sum(x*x for x in coefficients) * rows
    if sum(totals.values()) != runs or sum(s*f for s, f in totals.items()) != runs*reference:
        raise ArithmeticError("Incorrect count or first moment")
    strict = sum(f for s, f in totals.items() if 2*s < reference)
    ties = sum(f for s, f in totals.items() if 2*s == reference)
    return dict(input=coefficients, rows=rows, sign_arrays=runs,
                row_energy_counts=dict(sorted(energies.items())),
                sum_energy_counts=dict(sorted(totals.items())),
                strictly_below_half=str(Fraction(strict, runs)),
                exactly_half=str(Fraction(ties, runs)),
                at_most_half=str(Fraction(strict+ties, runs)))


if __name__ == "__main__":
    cases = [distribution(xs, 12) for xs in [(1, 0), (1, 1), (3, 4)]]
    pair = cases[1]
    expected = {4*k: 2**12*comb(12, k) for k in range(13)}
    if pair["sum_energy_counts"] != expected:
        raise ArithmeticError("The pair law disagrees with the independent binomial count")
    if pair["strictly_below_half"] != "79/4096" or pair["at_most_half"] != "299/4096":
        raise ArithmeticError("The two thresholds disagree with Binary.twelve")
    print(json.dumps(cases, indent=2))
