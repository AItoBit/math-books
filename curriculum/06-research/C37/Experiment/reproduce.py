"""Exact experiments for C37. Run with Python 3.10 or later and no packages."""
from fractions import Fraction as Q
from itertools import product
import json


HALF = Q(1, 2)
GAINS = tuple(Q(i, 8) for i in range(-8, 9))
COINS = tuple(Q(i, 16) for i in range(17))


def repair():
    """Chapter 8. Work backwards in the number of shifts still available."""
    fast = slow = Q(0)
    rows = [dict(shifts=0, fast=fast, slow=slow, slow_action=None)]
    for n in range(1, 11):
        keep, fix = 1+slow, (fast+slow)/2
        action = "produce" if keep >= fix else "repair"
        assert (action == "produce") == (fast-slow <= 2) == (n == 1)
        fast, slow = fast+4, max(keep, fix)
        assert fast == 4*n and 3 <= fast-slow <= 8
        assert fast-slow == 8-Q(5, 2**(n-1))
        rows.append(dict(shifts=n, fast=fast, slow=slow, slow_action=action,
                         production_score=keep, repair_score=fix))
    assert rows[2]["slow"] == Q(5, 2)
    return rows


def trap(t, charge):
    """Chapters 29-30. Solve triangular value and discounted flow systems."""
    v_trap = -charge/(1-HALF)
    v_home = (1+HALF*t*v_trap)/(1-HALF*(1-t))
    home = 1/(1-HALF*(1-t))
    away = HALF*t*home/(1-HALF)
    assert home == 2/(1+t) and away == t*home and home+away == 2
    assert home == 1+HALF*(1-t)*home and away == HALF*(t*home+away)
    assert v_trap == -charge+HALF*v_trap
    assert v_home == 1+HALF*((1-t)*v_home+t*v_trap)
    assert v_home == home-charge*away == home*(1-t*charge)
    assert (v_home >= 0) == (t*charge <= 1)
    # The incumbent's discounted weights on H and T are two and zero.
    surrogate = 2*Q(1) - 0*charge
    if t == Q(1, 8) and charge == 16:
        assert surrogate == 2 and v_home == -Q(16, 9)
    return dict(trap_chance=t, charge=charge, incumbent_value=Q(0),
                past_weighted_advantage=surrogate, visits_H=home,
                surrogate_excess=surrogate-v_home,
                visits_T=away, deployed_H=v_home, deployed_T=v_trap)


def scaled_traps():
    """Chapter 30. Price the trap for a chosen negative deployment gain."""
    t = Q(1, 8)
    rows = []
    for budget in (Q(0), Q(1), Q(16, 9), Q(50)):
        charge = (1+(1+t)*budget/2)/t
        case = trap(t, charge)
        assert case["deployed_H"] == -budget and case["surrogate_excess"] == 2+budget
        rows.append(dict(budget=budget, **case))
    return rows


def passage():
    """Chapter 34. Compare the stopping mixture and the trace scan."""
    rewards = [Q(1), Q(-2)]
    predictions = [Q(2), Q(4), Q(8)]
    g = lam = HALF
    targets, errors, traces = [], [], []
    trace = backward = Q(0)
    for j, r in enumerate(rewards):
        value = predictions[-1]
        for k in range(len(rewards)-1, j-1, -1):
            value = rewards[k]+g*((1-lam)*predictions[k+1]+lam*value)
        targets.append(value)
        delta = r+g*predictions[j+1]-predictions[j]
        errors.append(delta)
        trace = 1+g*lam*trace
        traces.append(trace)
        backward += trace*delta
    forward = sum(v-p for v, p in zip(targets, predictions))
    assert targets == [Q(5, 2), 2] and traces == [1, Q(5, 4)]
    assert errors == [1, -2] and forward == backward == -Q(3, 2)
    return dict(predictions=predictions, rewards=rewards, targets=targets,
                errors=errors, traces=traces, forward=forward, backward=backward)


def selection(m, h):
    """Chapter 38. Read scores on the same ticket and on a fresh ticket."""
    tickets = [(m+h, m-h), (m-h, m+h)]
    actions = [int(left <= right) for left, right in tickets]
    means = [sum(pair)/2 for pair in zip(*tickets)]
    same = [ticket[a] for ticket, a in zip(tickets, actions)]
    fresh = [ticket[a] for a, ticket in product(actions, tickets)]
    assert means == [m, m] and sum(same)/2 == m+h
    assert sum(fresh)/4 == m
    return dict(tickets=tickets, action_means=means, chosen=actions,
                same_ticket_mean=sum(same)/2, fresh_ticket_mean=sum(fresh)/4)


def replay():
    """Chapter 44. The second write reads the first write's new score."""
    scores = [Q(6), Q(6)]
    rows = []
    for n in range(11):
        bound = 2+Q(3, 4)**n*4
        assert scores == [bound, bound]
        rows.append(dict(blocks=n, scores=scores.copy(), radius=bound))
        if n < 10:
            for i in (0, 1):
                target = 1+HALF*max(scores)
                scores[i] = HALF*scores[i]+HALF*target
    assert rows[2]["radius"] == Q(17, 4)
    return rows


def tie(e):
    """Chapter 45. Exact equality in the two-radius loss estimate."""
    reference, learned = (2*e, Q(0)), (e, e)
    action = int(learned[0] <= learned[1])
    loss = max(reference)-reference[action]
    assert max(abs(x-y) for x, y in zip(reference, learned)) == e
    assert loss == 2*e and action == 1
    return dict(radius=e, reference=reference, learned=learned,
                action=action, loss=loss)


def rare():
    """Chapter 51. One success ticket out of eight equally likely tickets."""
    p = Q(1, 8)
    rows = []
    for c in (1, 2, 8):
        payments = [Q(c)]+[Q(0)]*7
        mean = sum(payments)/8
        risk = sum((x-1)**2 for x in payments)/8
        assert risk == (mean-1)**2+p*(1-p)*c*c
        rows.append(dict(success_payment=c, mean=mean, squared_error_risk=risk))
    assert [r["squared_error_risk"] for r in rows] == [Q(7, 8), 1, 7]
    return rows


def river():
    """Chapter 58. Keep the unknown river return shared across rules."""
    old, new = (HALF, HALF, Q(0)), (Q(0), HALF, HALF)
    rows = []
    for z in (Q(0), Q(1)):
        payoff = (Q(0), z, Q(1))
        a, b = [sum(p*r for p, r in zip(law, payoff)) for law in (old, new)]
        assert a == z/2 and b-a == HALF
        rows.append(dict(river=z, old=a, new=b, gain=b-a))
    mixed = rows[0]["new"]-rows[1]["old"]
    assert mixed == 0
    return dict(worlds=rows, comparing_different_worlds=mixed)


def pick(lower, upper):
    """Chapter 62. Independent deployment coin and minimax price."""
    assert lower <= upper
    if lower >= 0:
        return Q(1), Q(0)
    if upper <= 0:
        return Q(0), Q(0)
    a = upper/(upper-lower)
    return a, -lower*a


def loss(a, gain):
    return max(0, gain)-a*gain


def coin_grid():
    """Chapters 60-62. Exhaust the grid, including each interior gain."""
    intervals = tests = world_tests = crossing = tight = strict = 0
    exact_matches = grid_ties = gaps = 0
    worst = None
    for i, lower in enumerate(GAINS):
        for j in range(i, len(GAINS)):
            upper = GAINS[j]
            gains = GAINS[i:j+1]
            a, price = pick(lower, upper)
            assert 0 <= a <= 1 and max(loss(a, z) for z in gains) == price
            intervals += 1
            scores = []
            for c in COINS:
                observed = max(loss(c, z) for z in gains)
                assert observed == max(-c*lower, (1-c)*upper)
                assert observed >= price
                if lower < 0 < upper:
                    assert (observed == price) == (a == c)
                    assert upper*loss(c, lower)-lower*loss(c, upper) == -lower*upper
                scores.append(observed)
                tests += 1
                world_tests += len(gains)
                exact_matches += int(observed == price)
            if lower < 0 < upper:
                crossing += 1
                assert loss(a, lower) == price == loss(a, upper)
                tight += int(a in COINS)
            strict += int(price < min(scores[0], scores[-1]))
            best = min(scores)
            grid_ties += int(scores.count(best) > 1)
            gaps += int(price < best)
            if worst is None or best-price > worst["gap"]:
                worst = dict(lower=lower, upper=upper, coin=a, price=price,
                             best_grid_price=best, gap=best-price)
    assert intervals == 153 and tests == intervals*17
    assert crossing == strict == 64 and gaps+tight == crossing
    assert (world_tests, tight, grid_ties, exact_matches) == (16473, 16, 1, 121)
    assert worst["gap"] == Q(49, 1920)
    return dict(intervals=intervals, grid_coin_tests=tests,
                grid_coin_world_tests=world_tests, crossing_intervals=crossing,
                exact_matches_by_grid_coins=exact_matches,
                crossings_with_optimal_grid_coin=tight,
                intervals_with_multiple_best_grid_coins=grid_ties,
                improvements_over_both_pure_rules=strict,
                improvements_over_best_grid_coin=gaps, largest_grid_gap=worst)


def inspect(s, t):
    """Chapters 63-65. Observe the payoff with coefficient s first."""
    rows = []
    for x in GAINS:
        a, budget = pick(s*x-t, s*x+t)
        realized = max(loss(a, s*x+t*y) for y in GAINS)
        assert realized == budget <= t/2
        rows.append(dict(observed=x, coin=a, worst_loss=realized))
    peak = max(r["worst_loss"] for r in rows)
    assert peak == t/2 and rows[8]["worst_loss"] == peak
    return dict(observed_coefficient=s, hidden_coefficient=t,
                peak=peak, decisions=rows)


def audits():
    s, t = Q(1, 2), Q(1, 4)
    x_first, y_first = inspect(s, t), inspect(t, s)
    a, before = pick(-s-t, s+t)
    assert max(loss(a, s*x+t*y) for x, y in product(GAINS, repeat=2)) == before
    assert (x_first["peak"], y_first["peak"], before) == (Q(1, 8), Q(1, 4), Q(3, 8))
    return dict(no_audit=before, inspect_x=x_first, inspect_y=y_first)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to keep the checks enabled")
    cases = [trap(Q(k, 8), Q(16)) for k in range(9)]
    results = dict(repair=repair(), trap=cases, scaled_traps=scaled_traps(),
                   passage=passage(),
                   selection=selection(Q(3), Q(2)), replay=replay(), tie=tie(HALF),
                   rare=rare(), river=river(), coin_grid=coin_grid(), audits=audits())
    print(json.dumps(results, indent=2, default=str))
