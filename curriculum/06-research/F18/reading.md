# Reading the formal arguments

## 1. What is being inducted on?

The constructor called join carries two kinds of evidence. Its first argument verifies convexity of the new piece. Its second argument is a shorter presentation of everything already assembled. The induction in trace_pieces supplies an induction hypothesis only for the second argument. Trying to use that hypothesis on the new piece confuses a single interval with an entire union.

In convex_settles the witness a has a different job from the later witness k. The former is fixed before j is introduced. The latter is chosen in response to j. A useful way to check this proof is to cover each line below the first appearance of j and read off everything already fixed. The threshold must be among those earlier objects.

## 2. Two independent numerical checks

Look at the occurrence of unit_height in the proof of height_power. Its first use controls the original point. Its second use controls a new pair obtained by exponentiation. To justify the second call Lean needs fresh evidence that the powered pair is reduced. The earlier coprimality condition is therefore doing more work than simply choosing a name for a rational parameter.

The final comparison in the proof is different. After reduction the only remaining variable is a positive integer denominator. The lemma about powers in the exponent needs the lower bound of one on that base. The two inequalities involving p and q have already been consumed. This is why a proof about fractions can end with an inequality involving no numerator.

When reading the square cutoff, identify which direction begins with a power inequality. That is the direction where an alleged denominator above the root is excluded by the strict upper endpoint of the square-root specification. The converse needs only monotonicity and the lower endpoint.

## 3. Three different tests of correctness

The membership theorem answers a question about a proposed result. It cannot tell whether the program emits the same answer twice. The list proof using Nodup rules out the same pair appearing twice. The uniqueness argument about reduced fractions then rules out two distinct pairs naming one rational number.

These tests have different failure modes. A program which appends an extra copy of a correct list preserves its membership predicate. A program which enumerates fractions before reduction may have no repeated pair while still representing a parameter more than once. Read the three proofs with these two possible errors in mind. Each invariant eliminates a different one.

## 4. Finding the witness before estimating the count

The fourth-root exercise gives the adversary two choices, C and B. A useful scratch calculation starts with the height written as a fourth power. Its square root is then a square. The lower bound contains a square in the free variable while the proposed upper bound is linear in it.

In the formal proof the variable s is chosen after both inputs have been introduced. Its definition ensures two unrelated comparisons at once. A large value defeats the coefficient, and an even larger value is harmless when meeting the starting threshold. Look for the two separate appearances of this information before the final arithmetic tactic.

## 5. From a filter to a mathematical predicate

The expression involving decide converts a comparison into the Boolean required by the list filter. The direction back to mathematics is visible in the first line of powerSearch_exact. After the simplification the input list, the filter and the Boolean conversion have all been replaced by propositions. Only then does the proof split into directions.

The forward direction discards evidence. An accepted element already has the desired small power. In reverse, one must recover an extra piece of information, membership in the original list. That is where the bound on the denominator itself is used. Dropping this step would leave a proof of the filter condition with no assurance that the program ever examined the candidate.

## 6. How to read a reversed inclusion

Write the input and output exponents on opposite sides of the implication in powerSearch_degree_anti. The larger exponent belongs on the input side. The point with the potentially larger height is already known to qualify. Reversing the implication would ask for precisely the conclusion that the one-third example refutes.

Two arrows occur in this code. Applying the forward direction of the membership equivalence exposes a reduced pair and an upper bound. Applying its reverse direction puts those facts back into a search. Between them the proof changes the inequality while carrying the same reduced pair. This gives a useful practical test for a proposed generalization. If the reduced parameter itself changes, one must establish a new reduction invariant before applying the same pattern.

The comparison at height eight concerns two searches with different exponents evaluated at one height. Chapter 7 holds a denominator fixed and changes the height instead. These comparisons answer different questions even when the outputs happen to coincide.

## 7. A proof that avoids expanding a list

Imagine evaluating the original enumerator at a large perfect power. The first stage would construct many rows before the filter discards almost all of them. In checkpoint_unit, rewriting by the checkpoint theorem changes the goal before any enumeration is attempted. Rewriting by mem_rows then removes the smaller list as well.

The remaining expression is a nested conjunction. The first copy of hn establishes positivity of the denominator. The second proves that the numerator one lies inside the interval. This coincidence of proof terms depends on the chosen numerator. For a general numerator one needs an independent inequality and a separate proof of coprimality.

At zero the correct calculation is also a rewrite. The denominator bound is zero, so the recursive definition gives an empty list at once. Attempting to prove the parameter is reduced at zero would attack a false intermediate goal.

## 8. What a finite maximum buys

At the induction step two stabilization times are available. The larger of them need not be the original time chosen for either test when the proof is iterated. This creates a small logical task. The formal conclusion compares the value at j with the value at the new threshold, while the individual hypotheses compare each with an older threshold.

The equivalence is obtained by passing through that older value. One direction of the equivalence is reversed before composing. That symmetry step explains how a statement about many old thresholds becomes a statement about one common threshold. The countable example shows why taking successively larger maxima cannot be justified by finite induction.

## 9. Two uses of distribution

First keep the left piece fixed while decomposing the right side. The new convexity proof uses one piece from each side. In the second induction the entire right presentation is available at every step. What must be combined now are two finite presentations, hence the need for a merging argument.

The interval drawing shows why this construction is an upper bound on work. Several candidate pairs contribute nothing. Even nonempty intersections could meet or overlap. A request for the smallest possible number of pieces would call for an additional normalization argument.

## 10. Checking a factorization by changing the row order

Each factor detects equality of a pair of arguments. Knowing these zeros helps discover the factorization. Expansion fixes the scalar and its sign.

For the nonvanishing proof the order of the factors is irrelevant. What matters is the independent evidence that each factor is nonzero. The nested uses of the integer product lemma combine three such facts. The computation on zero, two and five tests orientation separately. Swapping the last two entries leaves nonvanishing intact, so a test checking only whether the result is zero would miss the sign error.

Keep this row order when clearing denominators in Chapter 17.

## 11. Deciding which side is empty

A point outside a convex piece can be separated from it by order alone. The proof looks for a visit on the left, including the observation time itself. In the branch with a visit, a second visit on the right would force the point into the piece. The branch without a left visit supplies the other disjunct directly.

When the set is empty both disjuncts hold. A proof that claimed exactly one side was empty would fail on this example. The formal conclusion uses an inclusive disjunction, which is all that the later decomposition needs.

## 12. Witnesses and the order of operations

Read the second component of the pair produced by shadow_and. The witness appearing there is the very same variable as in the first component. Once the conclusion is stated as a conjunction of two existential claims, however, that shared origin is no longer present in its type. A subsequent user of the conclusion is free to unpack the two claims with unrelated witnesses.

The strip calculation recovers a common witness in a different way. For the discrete order it gives an explicit selection, the successor of the lower bound. For a dense order it calls the density assumption. The latter proof does not request addition, division or completeness. The arithmetic mean is one implementation of that assumption on the reals.

An instructive place to pause is just after the forward direction in dense_strip. Transitivity has been used, but none of the ability to insert points has been consumed. That separation is a useful guide to the correct general statement.

## 13. Why the list keeps repeated values

An attempted implementation might deduplicate each fiber as it is built. That would require a comparison operation on values. Neither the membership specification nor the desired upper bound requires a decision procedure for equality on the target type. The absence marker, by contrast, can always be inspected because it is part of the data.

At the nonempty step of fiber_exact the proof performs a case distinction on the evaluation of the first graph at this one base point. It does not split the entire base into regions where the graph is defined and undefined. This makes the same induction work for all base points without choosing a global partition.

There is a sharp boundary between this calculation and the geometric theorem. Producing the finite list in the first place is the job of cell decomposition. Once it is supplied, the proof of the bound needs no topology at all. A successful evaluation of the list is therefore evidence about the chosen presentation, with no claim that an arbitrary definable family has already been decomposed by the program.

## 14. Identifying a genuine reversal

Compare reverse_trace with the first induction in the book. Two pairs of arguments are exchanged. The inequalities must be presented in the order required by convexity, and the membership witnesses must refer to the matching endpoints. Swapping only one pair leaves a mismatch of positions.

The second difficulty is a change of clock. In shift_back the time j is measured from the original start, but the available hypothesis accepts time measured from b. Natural subtraction saturates at zero. The lower bound on j ensures that the conversion can be undone. This is the reason for introducing the threshold before simplifying the subtraction.

There is no assumption of a speed, a metric or convergence of the sampled path. In particular, allowing pauses does not weaken the argument. What matters after the warm-up is the direction of each comparison.

## 15. Keeping the cancellation visible

In cross_balance every expression is a natural number. Instead of introducing signed excesses, the proof moves terms across an equality. This is more than a typographical choice. On natural numbers subtraction can erase information when a difference would be negative.

The formal proof reserves a unit in each strict inequality before multiplication. The equality for cross_balance now matches the large terms in the two expanded inequalities. The remaining comparison is linear in those terms. This explains why a linear arithmetic tactic can finish an argument that initially contains products of several variables.

## 16. A small certificate for a large search

The predicate Cutoff records two facts and stores no proposed list. In cutoff_unique the same equivalence is used twice, once for each proposed endpoint. The value plugged into it is the endpoint from the other certificate. Antisymmetry then proves equality.

Observe that cutoff_iff itself has no positivity hypothesis on the degree. Its premise already includes the two incompatible inequalities that a zero degree would have to satisfy. The proof of certified_rows does ask for a positive degree because it invokes the graph-height formula. These are different interfaces to the same calculation.

Finally compare the two proofs inside compare_small. The interval where the searches agree uses the shared certificate. The single witness separating the searches is tested directly. The former argument is reusable at much larger inputs, while evaluation is particularly convenient for a small explicit discrepancy.

## 17. The significance of a signed answer

The row representing a reduced parameter has integer entries. It is the projective row that is being factored. The affine triangle appears only after dividing by the three scale factors. Keeping these steps separate avoids losing a power of a denominator or accidentally using unsigned area instead of signed double area.

The example has been chosen so that all three cross differences equal one. In the general nonvanishing result the differences may be negative. That is why integer multiplication, rather than truncated subtraction on natural numbers, is used throughout this chapter.

## 18. Locating the strict comparison

A bound at the endpoint is often sufficient in a compactness argument. Here the entire conclusion depends on avoiding a single integer, namely one. The equality example makes the difference between a strict and a weak inequality visible without any limiting argument.

The parameter scale in integer_squeeze can be read independently of the triangle. To apply the result elsewhere one must establish the smallness estimate and a strict gap for the same scale. Confusing their respective denominators could make the two accepted inequalities refer to different quantities.

## 19. Reading the exponent from the matrix

The denominator cost increases with the number of rows. On the analytic side, each new row in Newton interpolation contributes more differences than the preceding one. The reason higher degree helps is that these differences enter as a product. The row count therefore appears quadratically in the exponent of the interval length but only linearly in the denominator cost.

The computation of 3160 columns is a warning about quantifiers. Once the target exponent is chosen, the degree and derivative order may be very large. They must nevertheless be fixed before T is varied. Repeating the proof at larger heights with a new derivative order each time would produce constants with uncontrolled dependence on T.

The formal identity for the column count avoids rational division. The simplification of the covering exponent divides by a positive degree in the paper argument. The identity remains true at degree zero while the division would no longer be justified.

## 20. Separating two uniform bounds

In the proof of the plane estimate, the first bound controls how many equations are needed and the second controls how many surviving points one equation can carry. The second bound must apply to every equation produced by the first step. It cannot depend on the particular coefficients selected on a short interval.

The concatenation proof at the end uses only the final combinatorial information. In its application, the indices represent equations, and bounding the full length before removing duplicates gives a safe upper estimate.

## 21. Why the order is a useful height bound

The equivalence in kills_iff can be read as a translation rule. A geometric condition on a residue class has become divisibility of one integer by another. The least positive killing integer is convenient, but order_bound only needs some positive killing integer. That extra freedom is what makes the result easy to apply to each coordinate of a tuple.

The tuple with denominators two and three tests a common misunderstanding. The maximum of the two denominators measures the size of the largest coordinate description. An integer acting on the tuple must work in both coordinates at the same time. The formal test with an arbitrary n distinguishes these two requirements.

In a counting argument an upper bound on the height is sufficient to put the lifts of every conjugate in the same search. An equality of height with order would give no advantage for this step.

## 22. Which hypotheses matter for reduction?

In reduced_form_bound the sign of the middle coefficient has already disappeared. The only remaining information is its absolute value and its square. The proof needs the lower bound on the leading coefficient in the final passage from a product to a bound for c alone.

The leading coefficient reappears in the denominator of the real part. The two examples with absolute discriminant 23 therefore show what was lost in passing from a form to a single invariant. Comparing only the discriminants would not locate the representatives in the diagram.

## 23. Tracing the same point through induction

Track an original rational point through three operations. It is assigned to an auxiliary hypersurface, then to a cell of that hypersurface, then projected to free coordinates. The last map is injective on the chosen cell, which makes it suitable for an upper bound. No assertion of injectivity between different cells is needed.

Now start instead with a connected semialgebraic witness in the projected set. It travels in the opposite direction. Its lift is used to obtain a contradiction and does not need rational coordinates. An attempted proof that asked for a rational inverse would add an unnecessary obstacle.

Finally, check the position of the polynomial coefficients in the induction. The lower-dimensional family is chosen once, with the coefficients as parameters. The uniform bound on that family can then be applied after an equation has been selected at a particular height.

## 24. Two kinds of normalization

When clearing denominators in Chapter 19, any sufficiently divisible multiplier is useful. In this chapter the scale of a polynomial is itself part of the quantity being measured. Allowing arbitrary integer rescaling would therefore obscure the meaning of the height.

The proof of rescale_iff isolates one exact requirement on the multiplier. In the direction from an old zero to a new zero, zero itself would be an acceptable multiplier. Only the reverse direction invokes the hypothesis that it is nonzero.

## 25. Where integrality ends

The calculation in imaginary_numerator has no division. All the terms involving the real part cancel in pairs. In the upper half-plane argument one then divides by a squared modulus. This second operation requires an independent argument that the denominator is nonzero, which is where the positivity of the imaginary part and the determinant enter.

An integer specialization of the numerator calculation does not itself establish that the transformation acts on complex points. When extending this proof to a field, separate the identity from the order argument before choosing the coefficient type.

## 26. Checking a claimed application

Underline each constant in the orbit comparison and record which object was fixed when that constant was chosen. A bound depending on the family and the selected exponent is harmless. A bound depending on a particular high-complexity point can make the argument circular.

Two separate tests close the chapter. The equal-exponent model preserves the uniform constant while removing the positive gap. The moving-constant model keeps the gap while changing the constant. Both tests are needed because a failure of either condition prevents the final cancellation from giving a uniform numerical conclusion.
