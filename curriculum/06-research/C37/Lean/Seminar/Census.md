# Accounting for every possible interval

[Lean source](Census.lean) · [Restricted-coin certificate](Coins.md) · [Independent experiment](../../Experiment/reproduce.py)

## Why there are three counts

The signed grid runs from −1 to 1 in eighths. Index its points from 0 through 16. A world with index i has gain (i−8)/8. A second grid governs the operator's choice. Index k gives deployment probability k/16.

For each upper endpoint j, enumerate lower endpoints from zero through j. This visits precisely the pairs i ≤ j ≤ 16, without repetitions. There are 153 pairs. Each can be tested with 17 coins, producing 2,601 comparisons against intervals. The inner loop of the independent experiment tests j−i+1 worlds for each comparison, for 16,473 visits in all. The declarations `indices`, `no_duplicates`, `coin_indices`, `coin_distinct`, `intervals` and `world_tests` check the enumeration and these counts. The world count sums the lengths of the inclusive ranges. It does not require each visit to have a distinct pair of coin and world.

## Two ways of pricing a coin

In the first method choose the larger of the two losses at each attainable world and take the largest answer. In the second method use the two endpoints alone. Chapter 59 proves their equivalence for the stated interval model. In particular the worlds that certify the lower bound can be reused for every coin. One endpoint bill may be negative. If so the other is nonnegative, so clipping either bill at zero preserves the maximum.

For lower index i and upper index j put d = max(8−i,0) and u = max(j−8,0). One score unit is 1/128. The two nonnegative bills in these units are dk and u(16−k). The theorem `units` proves the budget equivalence for arbitrary rational endpoints and every legal setting. The value `best` starts from the legal coin zero and folds the minimum over all seventeen scores. By induction the updated value is at most the initial score and every score encountered, and equals one of them. This is the invariant in `scan`. The theorem `best_spec` removes the initial score from the statement by using the fact that its coin is in the grid.

For positive d+u the unrestricted optimum in score units is 16du/(d+u). For a crossing interval this follows by equalizing the two bills. The theorem `scaled_price` clears the denominator in the formula from Chapter 60. If only one side is nonzero, the corresponding pure choice costs zero. When both sides vanish the interval is the singleton zero, so every choice costs zero.

## A certificate for the largest gap

Write B for the best grid score on one interval. For any grid coin the score dominates both bills. Multiply the first comparison by u, the second by d, and add. The result is that the score times d+u is at least 16du. The theorem `lower` checks this inequality. It ensures that the natural-number subtraction in

    excess = (d+u) B − 16du

cannot truncate a negative answer. When d+u is positive, the excess in original reward units is this integer divided by 128(d+u). On the zero singleton define the gap to be zero.

The finite check `largest` establishes 15 times the excess at most 49(d+u) on every interval. The theorem `gap_bound` gives this comparison for an arbitrary member of the list. Thus the largest loss of accuracy is at most 49/1920. Indices 0 and 15 attain equality, with B equal to 63 and d+u equal to 15. The direct two-case proof in [Coins](Coins.md) explains the optimum 7/16 on that interval without enumerating the remaining worlds.

## Reading the census

Of the 64 intervals strictly crossing zero, 16 admit an exact balancing coin on the restricted grid. The other 48 pay a strictly positive price for the restriction. Across the entire experiment, 121 interval and coin pairs realize the unrestricted price. Only the singleton zero has several best grid settings. The six results `crossing`, `attainable`, `strict`, `matches_total`, `both_pure` and `tied` use Lean's ordinary decision procedure for finite propositions. The finite calculation is independent of the Python enumeration. Neither program infers the behavior of an unobserved population from a finite log.
