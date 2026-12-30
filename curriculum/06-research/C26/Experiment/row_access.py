"""Reproduce Exercise 1.3 by enumerating actual query histories."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
import json
from math import comb


def run(ticket, fallback, hidden, sign):
    """Each query learns zero or the signed response and stops at a hit."""
    history = []
    for index in ticket:
        history.append(index)
        reply = sign if index == hidden else 0
        if reply:
            return tuple(history), reply
    return tuple(history), fallback


def census(n=15, k=12):
    if not 0 < k <= n:
        raise ValueError("Require 1 ≤ k ≤ n")
    tickets = list(combinations(range(n), k))
    seeds = 2 * len(tickets)
    calls = Counter()
    successes = Counter()
    fixed = Counter()
    for hidden, sign in product(range(n), (-1, 1)):
        good = hits = fixed_good = 0
        for ticket, fallback in product(tickets, (-1, 1)):
            path, estimate = run(ticket, fallback, hidden, sign)
            if len(path) != len(set(path)) or len(path) > k:
                raise ValueError("Invalid scan")
            hits += hidden in path
            win = 1 + (estimate - sign)**2 < 2
            good += win
            if fallback == 1:
                fixed_good += win
            calls[len(path)] += 1
        if hits != 2 * comb(n-1, k-1) or good != comb(n, k) + hits // 2:
            raise ValueError("Mismatch with Design.lottery_score")
        successes[good] += 1
        fixed[fixed_good] += 1
    runs = sum(calls.values())
    return dict(positions=n, budget=k, tickets=len(tickets), seeds=seeds, runs=runs,
                inputs_by_successes=dict(successes),
                inputs_by_successes_with_positive_fallback_only=dict(fixed),
                worst_success_probability=str(Fraction(min(successes), seeds)),
                worst_with_positive_fallback_only=str(Fraction(min(fixed), len(tickets))),
                calls_histogram=dict(sorted(calls.items())),
                mean_calls=str(Fraction(sum(x * y for x, y in calls.items()), runs)))


if __name__ == "__main__":
    result = census()
    if result["worst_success_probability"] != "9/10" or result["runs"] != 27300:
        raise ValueError("Exercise 1.3 failed")
    print(json.dumps(result, indent=2))
