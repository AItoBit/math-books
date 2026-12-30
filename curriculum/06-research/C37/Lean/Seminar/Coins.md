# When the deployment coin is regulated

A dispatcher in Chapter 66 must choose an episode-level switching probability from a finite menu. How many worlds must the dispatcher exhibit to convince an auditor that a selected coin is optimal? Two suffice, even when neither pure policy is permitted. The calculation uses the same two tables for every competitor.

[Lean source](Coins.lean)

## A menu with an exact certificate

Let the signed contrast be d and the feasible returns form the box of Chapter 55. In a table x take the low endpoint where d is nonnegative and the high endpoint elsewhere. Reverse those choices for a table y. Write L and U for the gains in x and y. Both tables fit the box. Every feasible gain z satisfies L ≤ z ≤ U by the signed comparison of Chapter 56.

A legal coin a uses the new policy with probability a, chosen once for the episode. Its losses against the two pure policies in a world of gain z are −az and (1−a)z. The first is largest at L and the second at U because both a and 1−a are nonnegative. Therefore the least feasible budget is

**S(a) = max{−aL, (1−a)U}.**

This also gives the auditor a lower bound. Testing the old comparator in x requires a budget at least −aL. Testing the new comparator in y requires at least (1−a)U. A proposed smaller price fails in one of these same two worlds. See `exact_budget` and `two_worlds`.

Specify a nonempty menu by its first fraction and the list of remaining fractions. Every entry must lie in the closed unit interval. For a singleton return its only entry. Otherwise solve the remaining list, then compare the first score with the score returned from that list. Choose the first entry when its score is no larger. By induction the retained entry belongs to the menu and its score is at most that of each competitor. Ordering and duplicates do not affect this guarantee.

The program `decideMenu` returns the selected fraction together with x and y. The theorem `menu_witnesses` certifies that this fraction is legal, both tables are admissible, and the announced score suffices in all worlds. Any competitor passing even the two indicated tests must pay at least this score. The argument has no grid of possible returns to refine.

## When the menu changes the price

If 0 ≤ L ≤ U and U is positive, then −aL ≤ 0 and (1−a)U ≥ 0. The score is (1−a)U, so the program selects the largest permitted fraction. If the menu forbids switching with certainty, the price is strictly positive because both 1−a and U are positive. This is `positive_shortfall`. If L and U are both zero, Chapter 61 gives zero budget for every legal choice.

If L = −d and U = u with d and u positive, the unrestricted optimum is unique. If the menu contains the fraction u/(d+u), the selected score cannot exceed its feasible price. Conversely, if the menu price equals the unrestricted price, uniqueness in Chapter 61 forces the selected fraction to be that very coin. The unrestricted lower bound then gives the strict price increase exactly when this coin is absent. These comparisons are `largest_permitted` and `crossing_gap`.

## A calculation in sixteenths

For gains from −1 to 7/8, the balancing coin is 7/15 and the unavoidable budget is 7/15. Restrict the menu to k/16 for the integers k from 0 through 16. Every permitted coin a lies in one of two groups.

* If k ≤ 7, then the missed upside is at least (1−7/16)(7/8) = 63/128.
* If k ≥ 8, the downside is at least 1/2, strictly larger than 63/128.

All seventeen fractions are legal because 0 ≤ k ≤ 16. The coin 7/16 belongs to the menu. Its downside is 7/16 and its missed upside is 63/128. These two tests prove its feasibility. Any equally good coin in the first group must be at least 7/16 by its missed upside, so equality forces this same coin. For any ordering of the menu, the scan can do at least as well as 7/16. Uniqueness therefore forces it to return 7/16, as verified in `grid_selection`.

The best permitted price exceeds the unrestricted price by 63/128 − 7/15 = 49/1920. This proof uses adjacent probabilities and covers every rational gain in the interval. The independent finite experiment in the book tests only selected gains.
