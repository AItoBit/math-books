"""Reproduce the exact finite experiments in X13 using Python 3.10+."""
from itertools import product
import json


def rank_census():
    """Check the inclusive tail and the deletion interface at every budget."""
    checked = tight = zero = 0
    for s in product(range(3), repeat=4):
        for w in product(range(3), repeat=4):
            rank = [sum(w[j] for j in range(4) if s[j] >= s[i]) for i in range(4)]
            for i, r in enumerate(rank):
                cal = [j for j in range(4) if i != j]
                assert r == w[i] + sum(w[j] for j in cal if s[j] >= s[i])
            for b in range(sum(w) + 1):
                loss = sum(z for z, r in zip(w, rank) if r <= b)
                assert loss <= b
                checked += 1
                tight += loss == b
                zero += sum(w) == 0
    return dict(checks=checked, tight=tight, zero_total=zero)


def transport():
    """Compare the universal correction with exhaustive event maximization."""
    vectors = list(product(range(3), repeat=3))
    events = list(product([False, True], repeat=3))
    checked = 0
    for v, w, k in product(vectors, vectors, range(4)):
        deltas = [x - k*y for x, y in zip(v, w)]
        correction = sum(max(0, d) for d in deltas)
        costs = [sum(d for flag, d in zip(p, deltas) if flag) for p in events]
        assert max(costs) == correction
        checked += 1
    return dict(weight_pairs_and_multipliers=checked, events_per_case=len(events))


def loss(i, t):
    return int((t != 0) == i)


def defect(k):
    """Delete each row independently. Pay a cap of one on the missing row."""
    rows = (False, True)
    grid = (0, 1)
    traces = []
    for i in rows:
        tries = []
        chosen = None
        for t in grid:
            cost = k + k*loss(not i, t)
            tries.append(dict(setting=t, cost=cost))
            if cost <= k:
                chosen = t
                break
        assert chosen is not None
        assert chosen == (int(i) if k > 0 else 0)
        traces.append(dict(hidden=i, trials=tries, returned=chosen,
                           held_out_loss=loss(i, chosen)))
    columns = [sum(k*loss(i, t) for i in rows) for t in grid]
    diagonal = sum(k*r["held_out_loss"] for r in traces)
    charge = sum(k*max(loss(i, b)-loss(i, a) for a in grid for b in grid if a <= b)
                 for i in rows)
    assert columns == [k, k] and charge == k and diagonal == k+charge
    return dict(scale=k, budget=k, searches=traces, columns=columns,
                selected_cost=diagonal, defect_charge=charge)


def feedback(ranks, a=1, d=3):
    z = a
    states = [z]
    misses = []
    for r in ranks:
        e = (0 < z) and (d <= z or r <= z)
        z += a - d*int(e)
        misses.append(e)
        states.append(z)
        assert a-d <= z <= a+d
    for i, start in enumerate(states):
        for j in range(i, len(states)):
            gap = d*sum(misses[i:j]) - a*(j-i)
            assert gap == start - states[j]
            assert abs(gap) <= (d if i == 0 else 2*d)
    return dict(ranks=ranks, states=states, misses=misses)


def main():
    if not __debug__:
        raise RuntimeError("Run without -O so the verification checks are active.")
    cycle = feedback([3]*6)
    assert cycle["misses"] == [False, False, True]*2
    report = dict(rank_census=rank_census(), transport=transport(),
                  feedback=[cycle, feedback([1, 0, 9, -1, 1, 1, 3, 4])],
                  broken_nesting=[defect(k) for k in (0, 1, 2, 17, 1000001)])
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
