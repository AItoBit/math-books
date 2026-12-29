## Recovering the probabilities from a reader

Suppose the transition law is hidden inside a program. We may submit any rational table and ask for its reading. Is there a probability vector that would give exactly the same answers? Assume we have a list J containing every state exactly once. A reader obeys the four rules of a law if and only if there are nonnegative rational weights w(i) with sum one over J such that every table f has reading

L(f) = ∑ over i in J of w(i)f(i).

To recover the weights, submit the table that pays one at i and zero everywhere else. Call this table hᵢ and set w(i) = L(hᵢ). The zero table lies below hᵢ, so monotonicity and the constant rule give w(i) ≥ 0.

Now hide the entries of f outside a sublist by setting them to zero. An empty list leaves the zero table, whose reading is zero. When a new state i is added to the list, the table gains exactly f(i)hᵢ. The absence of repetitions matters here. A second copy of i would charge for an entry already restored. By additivity and scaling the reading changes by the signed amount f(i)w(i). Induction gives the weighted sum on the sublist. On the entire list no entry is hidden. This proves the formula. Applying it to the table of ones shows that the recovered weights sum to one.

Conversely, form the indicated sum with any such weights. A constant comes out unchanged because the weights sum to one. Distributing over addition and pulling out a rational multiplier give both linearity rules. Finally, multiplying each pointwise comparison by its nonnegative weight and adding proves order preservation.
