# A laboratory for trajectories and policy changes

These calculations supplement Chapters 23–45 and their exercises in Chapter 66. The names in parentheses identify declarations in the Lean namespace C37.Paths. The calculations use the book’s rational models directly. The separate Python program is an independent implementation.

## The price of moving into the trap

At home the new policy earns one. In the trap it pays L every period. The old policy remains at home and gives the one-unit advantage a discounted weight of two. Its report U therefore stays at two however large L becomes.

For a transition probability t, the new discounted weights are z = 2/(1+t) and tz. Its gain is G = z(1−tL). Multiply the difference U−G by 1+t to obtain

(1+t)(U−G) = 2t(1+L).

This calculation explains why a reward cap changes the example. If 0 ≤ L ≤ C, the right side is nonnegative and at most (1+t)(1+C), since 2t ≤ 1+t. Divide by the positive factor 1+t. The report can exaggerate the gain by at most 1+C. Choosing t = 1 and L = C attains that bound. At the opposite endpoint t = 0, the trap has value −2L for a robot placed there, but zero weight from home. The gain is two. (`overstatement`, `capped`, `cap_attained`, `unreachable`)

At L = 16 the following rows separate a change in where visits occur from its effect on the report. The first two columns of weights sum to two. (`eighths`)

| t | Home weight | Trap weight | G | U−G |
| --- | --- | --- | --- | --- |
| 0 | 2 | 0 | 2 | 0 |
| 1/8 | 16/9 | 2/9 | −16/9 | 34/9 |
| 1/4 | 8/5 | 2/5 | −24/5 | 34/5 |
| 3/8 | 16/11 | 6/11 | −80/11 | 102/11 |
| 1/2 | 4/3 | 2/3 | −28/3 | 34/3 |
| 5/8 | 16/13 | 10/13 | −144/13 | 170/13 |
| 3/4 | 8/7 | 6/7 | −88/7 | 102/7 |
| 7/8 | 16/15 | 14/15 | −208/15 | 238/15 |
| 1 | 1 | 1 | −15 | 17 |

Now set t = 1/8 and prescribe a shortfall B ≥ 0. The equation −B = (16/9)(1−L/8) gives L = 8 + 9B/2. For shortfalls 0, 1, 16/9 and 50 the prices are 8, 25/2, 16 and 233 respectively. Every report overstates the gain by 2+B. (`price_at_eighth`, `four_prices`)

## A trajectory read twice

Set both the discount and the continuation probability to one half. With rewards 1 and −2 and predictions 2, 4 and 8, the one-step errors are 1 and −2. The final target is 2. At the entrance the one-step and full targets are 3 and 2, giving the average 5/2.

Let the first feature be one and the second feature be w. The forward correction is

(5/2−2) + w(2−4) = 1/2−2w.

The trace after the first row is one. At the next row it is w+1/4, so the backward correction is

1 − 2(w+1/4) = 1/2−2w.

Both procedures give −3/2 for w = 1 and 1/2 for w = 0. A zero feature still leaves the quarter of the old trace. (`two_features`, `passage_values`, `missing_feature`)

For an online experiment retain the first error but change the next row’s starting prediction to 4+a. Leave its endpoint at 8 and both features at one. The second error becomes −2−a and carries trace 5/4. Relative to the original forward correction the discrepancy is −5a/4. It vanishes exactly for a = 0. The two rows have ceased to share a common prediction at their boundary when a differs from zero. (`revised_error`)

A separate test removes both rewards, uses intermediate prediction four and ends at prediction zero. Early stopping gives two while continuing gives zero. Their average is one, although the return closed at zero vanishes. (`zero_rewards`)

## What the learner selects

For three independent fair signs with weights one third, the unanimous signs give square one and the other six outcomes give square one ninth. The two events have probabilities 1/4 and 3/4, and the energy is 1/3. (`alarm_values`)

Take the two action tickets (5,1) and (1,5). Maximization chooses false on the first and true on the second. Reading the selected entries on the same tickets gives five. Reusing each chosen action on both fresh tickets gives four readings, 5, 1, 1 and 5. Their average is three. (`tickets`)

A tie permits a different diagnostic. Take learned scores (E,E) and reference scores (2E,0) with E positive. The false choice costs zero against the reference. The true choice costs 2E, exactly the loss under the book’s tie convention. (`both_losses`)

## Inspecting the middle of a replay block

A scan consisting entirely of zero gains leaves the starting table unchanged. For a sound log, a single write of gain at least a to a given cell makes its retained fraction at most 1−a. All other matching factors lie between zero and one. A permutation preserves this product, since exchanging adjacent factors leaves it unchanged. This reasoning concerns the retained fraction. Intermediate targets still use the evolving table. (`zero_step`, `one_visit`, `reorder`)

In the two-write experiment start from the constant score 2+D with D nonnegative. The first update gives the false cell 2+3D/4. The true cell stays at 2+D and still supplies the maximum. The second update therefore brings the true cell to precisely the same score as the first. (`first_row`)

Starting at six, let rₙ = 2 + 4(3/4)ⁿ. After n whole blocks the two scores are both rₙ. One more row gives (rₙ₊₁,rₙ). Thus the maximum holds steady for that row. At a complete block boundary the smallest radius about the zero table is exactly rₙ. The first three radii are 6, 5 and 17/4. At the tenth block the radius is 583337/262144. The calculation uses the same zero reference throughout. (`replay`, `replay_values`)
