# Studies in proof and computation

## 1. Recovering a set from a record of visits

Suppose all we have from an experiment is a row of colored observations. The observer did move in the positive direction, but the positions were lost. What can the sequence tell us about the original set? Look at thirteen observations, starting at time zero. Times 2, 3, 4, 7 and 8 are marked. The other eight are unmarked. This is the record in the first illustration.

If the set consisted of just one interval, its visits would form a convex subset of the observation times. In particular a visit at 4 followed by a visit at 7 would force visits at 5 and 6. That does not happen. At least two pieces are necessary. They suffice for an explanation. Place the observer at integer n at time n, and take the two closed intervals from 2 to 4 and from 7 to 8.

Changing the speed of the observer does not change the obstruction. Let the positions now be the squares of the observation times. The intervals from 4 to 16 and from 49 to 64 give precisely the same record. We have recovered information about the minimum number of pieces without recovering their lengths, their endpoints or the speed of motion.

### What the finite record misses

Insert as many tiny open intervals as desired between positions 25 and 36 of the second observer. None is ever sampled. A decomposition of the visited times therefore gives no upper bound on the number of components of the original set. Even an observer who continues forever can miss what lies between two of its positions.

There is a second limitation. Continue the first record by marking every time from 100 onward. The entire infinite record still comes from three intervals, with a final unbounded ray. Continue it instead by marking the even times from 100 onward and leaving the odd times unmarked. If this record came from a finite union of convex sets, eventual constancy would give a threshold. Past both that threshold and 100 we can find two consecutive times with opposite colors. This contradicts the conclusion of sampled_tail.

Thus two extensions of the same finite evidence have different mathematical status. The proof supplies a reason to reject the second infinite record. It supplies no finite time at which a long run of one color licenses a prediction about all future visits.

### Where the order enters the code

In trace_pieces the observer supplies two comparisons. They transport a relation between three indices to a relation between three positions. The induction on the union does not inspect the observer at all. In convex_settles the position space has disappeared. The remaining order is the order on time itself. This separation lets the first argument work for positions that are not numbers.

For example, let the positions be subsets of a fixed universe ordered by inclusion. Imagine an increasing log of facts acquired during a computation. The condition that fact a has been acquired while fact b is still absent is convex along this log. Indeed, at an intermediate position the earlier inclusion preserves a and the later inclusion prohibits b. The positions of two unrelated computations need not be comparable. Comparability of arbitrary positions plays no role in this particular deduction.

In this reading an unmarked observation might mean either that a has yet to be learned or that b is already known. The binary record does not say which. The persistence of information is the hypothesis that makes each visit interval possible. Erasing a learned fact could produce another visit to the same condition. This is the precise analogue of the backwards movement in Exercise 1.5.

## 2. A height that sees both ends of the number line

The unit interval has a useful but potentially misleading feature. In a reduced fraction on this interval the denominator always dominates the numerator. A reader meeting height for the first time might therefore expect the height of a rational number to be just its denominator. Consider what would happen to the integers. Every integer in lowest terms has denominator one. A denominator bound of one would leave an infinite search.

The maximum of the absolute numerator and the positive denominator avoids that defect. At height at most T there are at most 2T plus one possible signed numerators and T possible denominators when T is a positive integer. These two finite ranges already prove finiteness. Removing noncoprime pairs and imposing a sign convention on the denominator turn the ranges into a unique enumeration.

### An exact census on the entire line

Set T equal to three. With denominator one the allowed numerators run from minus three to three. There are seven. With denominator two the numerator must be odd, leaving four. With denominator three the allowed numerators are minus two, minus one, one and two, again four. The entire line therefore contributes fifteen rational numbers of height at most three.

One can recover this count from the five reduced parameters in the closed unit interval at denominator cutoff three. Of these five, three are strictly between zero and one. Negation and reciprocation produce four distinct numbers from each of the three interior parameters. For a positive number strictly below one the four positions are separated by sign and by whether the absolute value exceeds one. None can coincide with an image of another interior parameter, because taking the absolute value and then the smaller of a number and its reciprocal recovers the original parameter.

The three remaining numbers are zero, one and minus one. Zero must be handled separately because reciprocation is unavailable. The number one is fixed by reciprocation and has just its two signed versions. We obtain twelve plus three, agreeing with the direct search.

### What reciprocation preserves

Write a nonzero reduced fraction as p/q. For its reciprocal, exchanging the two entries leaves the common divisors unchanged. If the new denominator is negative, change both signs. The two absolute entries have been exchanged, and their maximum is unchanged. This is the arithmetic reason that the bounded-box reduction of Chapter 23 can keep the same height threshold.

For instance, the parameter minus seven thirds lies outside the unit interval even after changing its sign. Reciprocating gives minus three sevenths, of the same height seven. Its square is nine forty-ninths. The original square is forty-nine ninths. Both have height 49. No approximation to the original point is involved in moving into a bounded coordinate range.

A translation behaves differently. Adding one to seven thirds produces ten thirds, of height ten instead of seven. The two maps are equally elementary algebraically. Only one of them preserves the particular height used here exactly.

## 3. A census at height 144

An exact search can answer more than a question about its last row. We will use one to distinguish three sources of error in a count. Fix the closed unit parabola and set T equal to 144. The square cutoff gives denominator at most twelve. We first enumerate the unreduced candidates, then check how many names collapse to the same parameter, and finally compare the surviving points with the picture on the cover.

For each q from one to twelve there are q plus one numerator choices if we include both endpoints. Their total is 78 plus 12, which is 90. A calculation that stops here has counted presentations. For instance, one half already has six presentations, with denominators 2, 4, 6, 8, 10 and 12. The parameter zero has twelve.

### The rows that survive

At denominator one we keep both endpoints. At two we keep only one half. The first four row sizes are 2, 1, 2 and 2. The next four are 4, 2, 6 and 4. The last four are 6, 4, 10 and 4. The totals after these groups are 7, 23 and 47. Every point on the cover belongs to this list.

Two of the rows explain why the visible jumps need not increase with the denominator. Eleven is prime, so each integer from 1 to 10 is coprime to it. At twelve an allowed positive numerator below twelve can be divisible by neither two nor three. The only choices are 1, 5, 7 and 11. Increasing the cutoff from ten to eleven adds ten points. Increasing it once more adds just four.

We can check the total from a different direction. A fraction in its reduced form with denominator q occurs in the unreduced search exactly once for each multiple of q at most twelve. To see this, compare any other name with the reduced name by cross multiplication. Euclid's lemma makes the reduced denominator divide the other denominator. Cancelling the common factor then determines the numerator. Conversely, multiplying both entries by the same positive integer gives one such name whenever the new denominator is small enough.

Weight the two endpoint names in the first row by twelve, the single name in the second by six and the two names in the third by four. The fourth row gets weight three. Rows five and six get weight two. Each later row gets weight one. The resulting contributions are 24, 6, 8, 6, 8, 4, 6, 4, 6, 4, 10 and 4. Their sum returns us to 90. This checks both the arithmetic of the rows and the treatment of zero.

### A different way for a count to go wrong

A second program returns exactly 47 entries. It contains two copies of one half and omits five twelfths. Suppose it stores its entries as reduced pairs and tests only whether the returned entries pass the height bound. Every one passes. Even comparison with the correct total fails to expose the mistake.

Follow the proof of search_exact in the direction from a reduced pair of small height to membership. For five twelfths, the height is 144, the cutoff test includes equality, and row twelve includes numerator five because it is coprime to twelve. The faulty program fails at this specific witness. Following the other direction would never reveal an omission.

The duplicated entry violates search_nodup. Changing the second copy to two fourths would repair literal duplication but would invalidate reducedness. This explains why the proof of search_unique carries the relation Same in its statement. It tells us why equality of values can be tested by equality of the canonical pairs once we know they came from the search.

### Looking only at a small window

Restrict attention to the open parameter interval between one third and one half. We can scan the same twelve rows by replacing the two comparisons with the integer inequalities q less than 3p and 2p less than q. The first success is two fifths. The next five reduced successes are three sevenths, three eighths, four ninths, four elevenths and five elevenths. At ten, the candidate four tenths is a repeat of two fifths. At twelve, five twelfths also qualifies.

In denominator order the seven reduced answers are therefore 2/5, 3/7, 3/8, 4/9, 4/11, 5/11 and 5/12. They occur in a different order along the arc. The first point discovered by the search is not the leftmost point of this small window. Chapter 15 explains how to find its denominator without scanning the preceding rows.

## 4. How many coprime pairs are enough?

The lower bound in Theorem 4.2 uses one numerator in each denominator row. It leaves most of the square of possible numerator and denominator pairs unused. We can recover a fixed positive fraction of that square without assuming any statistical law about coprimality.

Consider the ordered pairs of integers from one to N in each coordinate. A bad pair has a common divisor d at least two. For a fixed d there are exactly the square of the integer part of N/d such pairs. Adding these counts over d from two to N is an upper bound for the number of bad pairs. The pair (6, 6), for example, is counted under two, three and six. Overcounting is harmless in an upper bound.

### An elementary estimate for the discarded part

Replace each integer part by the corresponding quotient. After taking out the factor N² we need to estimate a finite sum of reciprocal squares beginning at two. The first term is one quarter. For d at least three, the reciprocal of d² is at most the reciprocal of d(d − 1). The latter is the difference between the reciprocals of d minus one and d. Adding these differences cancels every intermediate term and gives at most one half.

Thus at most three quarters of the square is discarded. At least N² divided by four ordered pairs are coprime. This estimate also holds for N equal to one, where there are no bad pairs at all.

Reflecting the square across its diagonal exchanges the coordinates and preserves coprimality. The only coprime diagonal pair is (1, 1). Hence at least half the coprime pairs lie on or below the diagonal where the numerator is at most the denominator. Including the parameter zero can only increase the count. We obtain the simple bound A(N) at least N² divided by eight.

### Returning to heights

At a square height T equal to N² this gives at least T divided by eight points. For a general integer T at least one, let N be its integer square root. The next square exceeds T. Since N is at least one, N plus one is at most twice N. Consequently T is less than four times N². Our count is therefore greater than T divided by 32. Together with the upper bound T plus one, this places the closed unit parabola count between two constant multiples of T.

The quality of the constant is secondary here. The proof explains the exponent. There are quadratically many possible coprime parameters in the denominator cutoff, and that cutoff is comparable to the square root of the height. This is substantially more information than was needed to refute a fourth-root prediction.

### Why no independence hypothesis was used

It is easy to phrase the problem as the probability that two uniformly chosen positive integers up to N are coprime. In that language the proof used only an upper bound for the probability of a union. It did not multiply probabilities for different divisors. Such a multiplication would be particularly dangerous for the events of divisibility by two and by four, since the second event already implies the first.

The price of the elementary union bound is a weak constant. The benefit is an estimate that holds for every N without a limit process. The named Lean proof count_bounds establishes the earlier elementary bounds. The stronger square argument here is a supplementary paper proof.

## 5. Designing a test for a height search

A search routine takes a degree and a height and returns a list of pairs. Before choosing test inputs, decide which failures the tests should distinguish. A program that checks only the inequality on the denominator can return nonreduced pairs. A program that insists on a strict height comparison can omit a whole row. A program that starts its numerator loop at one can lose zero. None of these mistakes is reliably exposed by an arbitrary large test.

Use degree three and heights 0, 1, 7, 8, 26 and 27. At zero there is no admissible positive denominator. At one both endpoints first appear. The list at seven must still consist of those two endpoints. At eight one half enters because two cubed is eight. At 26 nothing further has appeared. At 27 the new row contributes one third and two thirds.

### A failing program can get the count right

A routine returns the correct two endpoints at height seven in the order one, zero. Is this a defect? It depends on the specification. The membership statement and the absence of duplicates allow either order. A test for literal equality with the list produced by rows is stricter. A user who wants sorted output by rational value would also need to know that row order is not rational order.

The list returned at height 27 illustrates the difference. The second entry is one, followed by one half. If a consumer expects a list increasing in rational value, it cannot stop at the first parameter above a given threshold. It would miss later entries. The representation is optimized for checking denominator rows.

### A complete test at one cutoff

To certify one finite output independently of the implementation, construct the expected set by checking every pair in the finite rectangle of numerator and denominator choices permitted by the cutoff. Use cross multiplication for equality of values or reduce each pair before comparison. Check that every returned pair lies in this set, that every expected pair occurs and that the length equals the number of distinct elements.

At degree three and height 27 the rectangle can be limited to denominators one through three by the inequalities on consecutive cubes. The first row contains two entries, the second one and the third two. A literal line-by-line comparison of source code with the same algorithm in another language would be less informative if both contained the same incorrect boundary convention.

### Passing from examples to a theorem

The theorem powerSearch_exact works in two directions and for an arbitrary pair. In one direction the list filter supplies the power inequality and the original list supplies reducedness. In the other, the height formula supplies the power inequality, but the proof must also explain why the pair was examined at all. The denominator is at most its positive power and therefore at most the height threshold. This last argument is easy to forget when reading only the code for the filter.

## 6. Two experiments with the same height budget

Fix height 64 and let the degree vary. At degree one the full row cutoff is 64. At degrees two, three and four the cutoffs are 8, 4 and 2. The last conclusion uses 2⁴ equal to 16 while 3⁴ is 81. Degrees five and six still admit denominator two. At degree seven even two has become too large. Only the endpoints remain.

The count for the parabola at this height is 23, for the cubic it is 7, and for degrees four through six it is 3. One can see the middle plateau before computing a single numerator. Every reduced pair with denominator two passes all three tests and every pair with denominator at least three fails the weakest of the three. The program uses a list filter, but the proof computes an interval in the degree variable.

### What is nested?

The statements compare parameters. They do not assert containment of the corresponding point sets in the plane. At degree two the parameter one half gives the point with second coordinate one fourth. At degree three it gives the point with second coordinate one eighth. The parameter survives but the point moves. The implication in powerSearch_degree_anti is written for a pair representing a parameter for exactly this reason.

If we forget the first coordinate we can create the opposite problem. The ordinate one sixty-fourth is produced by the square of one eighth, the cube of one fourth and the sixth power of one half. Counting ordinates without recording the parameter and the degree can merge three observations from different searches into one. None of these observations is a duplicate within its own reduced search.

### Reversing the experiment

Now keep the number of visible parameters fixed. To see exactly the first four rows on the square graph we require heights from 16 through 24. On the cubic graph we require heights from 64 through 124. In both cases seven parameters are visible. Equality of counts here reflects equality of row cutoffs. It says nothing about the absolute height cost of obtaining those rows.

A comparison by row cutoff is often the more informative comparison between algorithms. For each of the two searches take the first height at which row four appears. The output parameter lists agree. The direct filters begin with rows through 16 and through 64 respectively, while the certified search of Chapter 16 constructs only the first four rows. The arithmetic height and the amount of intermediate work have been separated.

### A witness with a known location

Suppose the two cutoffs are four and eight. It would be possible to compare the entire output lists and retain the differences. For a proof of strict inclusion one witness is enough. The reduced parameter one fifth passes at cutoff eight and fails at cutoff four. It has square height 25 and cube height 125. At height 64 the contrast is immediate.

The useful feature of one fifth is its numerator. There is no separate search for an admissible numerator in the first missing row. The number one is coprime to every positive denominator. The checkpoint argument in Chapter 7 turns this observation into a way of testing a claimed inclusion at its boundary.

## 7. Designing a witness against a proposed estimate

A useful response to a false asymptotic statement is an explicit method of manufacturing a counterexample from the proposed constants. Compare that with a graph showing the first thousand values. A graph can suggest the right conjecture, but a claim restricted to heights above a freely chosen threshold can always begin just beyond the displayed range.

Take a proposed upper constant of five and a starting height of one thousand for a fourth-root estimate on the closed unit parabola. The choice in beats_fourth_root is safe but large. One can also make a much smaller witness by inspecting the two conditions on s separately. We need s strictly greater than five and s to the fourth power at least one thousand. The least positive integer satisfying both is six. Its fourth power is 1296.

### Certifying failure before enumerating

The row cutoff at this height is 36. Since the first row contributes two and each later row at least one, the search has at least 37 entries. The proposed ceiling is five times six, or 30. This already disproves the estimate. An exact count gives 397, far more than the proof needed.

The argument used very little about the actual distribution of coprime pairs. Positivity of each new contribution mattered, along with the square cutoff. If the selection rule were altered to allow only prime denominators, the proof of at least one contribution per row would fail. The numerical graph might still grow rapidly, but this particular counterargument would need to be replaced.

### Separating two kinds of optimization

The witness in the Lean proof uses addition to combine the starting threshold and the proposed constant. This requires just a few comparisons and a power monotonicity lemma. The smaller numerical witness uses a fourth-root calculation for the threshold. Its height is easier to enumerate, but its construction has more arithmetic to justify.

A proof of existence can deliberately favor the larger witness. A program built for finding small counterexamples might search upward from the first integer larger than the constant until the fourth-power test passes. Each iteration is exact, and the known larger witness supplies a finite stopping bound. Even this gives a least s satisfying the two sufficient tests, which need not give the least height at which the original inequality fails.

To see the distinction in a smaller case, take constant one and starting height one. The sufficient strict test on s asks for two, giving height 16. But at height one the two endpoints already outnumber the proposed ceiling of one. Sufficient conditions can produce decisive witnesses while missing earlier ones.

## 8. A simultaneous decision with missing observations

Consider three predicates on observation times. The first is true exactly at times five and later. The second is true exactly at times two, three and four. The third is true at zero and from eleven onward. The smallest time after which the entire vector of three truth values is fixed is eleven. Its eventual value is true, false, true.

Suppose the observations are stored in separate logs. The first log comes with a proof of stability from eight, the second from six and the third from fifteen. All three claims are valid. Combining the supplied witnesses gives stability from fifteen, later than the best possible time. The conclusion of finite_tests_settle is deliberately insensitive to this difference.

### Why the maximum is safe

For a finite family of tests choose a threshold for each. Any two times at or beyond the maximum are at or beyond each individual threshold. The truth values therefore agree coordinate by coordinate. This proves equality of the truth vectors and also stability of any fixed decision rule applied to those vectors.

The decision rule must be fixed. A device that returns the first input at even times and the second at odd times can oscillate even when the inputs have settled permanently to opposite values. The changing choice of coordinate is a new dependence on time. It cannot be treated as an ordinary Boolean combination of the settled predicates alone.

### Sampling only part of the log

Now retain observations at times 0, 3, 6, 9, 12 and so on. The original bound of fifteen gives a valid threshold of five in the new index, starting at index zero. The true stabilization of the sample occurs by index four, where the original time is twelve. In this example one can transport the bound because the observed times eventually pass fifteen.

A nondecreasing sample can also become stuck. Take the original time at index j to be the smaller of j and nine. The sampled third predicate is eventually false, even though the original third predicate is eventually true. Monotonicity is enough to secure eventual constancy in the finite-piece setting. Preserving the particular final value of the original log requires an additional condition guaranteeing that the sample eventually reaches the settled region.

### The empty family

With no tests at all the observation vector is always the empty vector. There is a common threshold of zero. This is the starting point of the finite induction. Asking instead for the last threshold among a list of tests would force us to decide what the last element of an empty list should mean. Stating the theorem as existence of a valid threshold avoids that unnecessary convention.

## 9. Choosing a threshold before the test

There are two ways to read a statement about infinitely many observations. The first names a test and asks when it settles. The second asks for a single time after which none of the tests changes. Confusing them can make a proof appear to give a much stronger result than its induction supports.

Imagine that for each nonnegative integer m a test lights up precisely when the observation time is m. The test indexed by 10 lights up once and stays dark from 11 onward. The same calculation for general m gives a threshold of m plus one. Every individual test therefore has the simplest possible convex presentation, just a singleton.

Choose a finite collection of these tests with indices 2, 5 and 19. A common threshold is 20. If we add the test with index 100, the old threshold no longer works. The correct proof does not promise that the old threshold works for the new collection. It combines the threshold 20 with the new threshold 101 by taking their maximum. In the Lean proof of finite_tests_settle, locate the line at which a witness for the previous finite collection becomes available. It comes from the induction hypothesis.

### Why an infinite table can mislead

Think of the tests as rows and the times as columns. A mark appears on the diagonal. Each row eventually becomes blank. No tail of the entire table is blank because every column still contains a mark. Nor does the column pattern stabilize. At any candidate time b the row with index b has a mark at time b and none at b plus one.

For this example the union of all the predicates is actually constant. It is true at every time. Thus observing just the union would lose the very obstruction we wanted to detect. Stabilization of a Boolean aggregate is weaker than simultaneous stabilization of all its inputs.

A different choice of infinitely many rows gives a second lesson. Keep only those indexed by even numbers. The union is now the set of even times. Each row remains a single convex piece, and every finite selection of rows has a finite convex presentation. If the full union had a finite presentation, the identity observer would eventually see a constant color. The even and odd times prevent this. The obstruction uses the same witness pattern as in Chapter 1.

### Intersections and the cost of a presentation

Now take two finite presentations whose pieces are the closed integer intervals from 0 to 5 and from 4 to 8 for the first set, and from 2 to 4 and from 3 to 6 for the second. The intersection construction produces four intervals. In order they are 2 through 4, 3 through 5, the singleton 4, and 4 through 6. The union of all four is the single interval from 2 to 6.

A computation that adds their lengths, counting integer positions and including endpoints, gives ten. The actual number of positions is five. The position 4 alone occurs four times. This is compatible with the intersection theorem. A presentation records enough information to decide the predicate. It does not promise a disjoint decomposition, minimal length, or a count of distinct positions.

We can turn the same example into a test of endpoint conventions. Shorten the first two intervals by retaining only the positions strictly below 4 in the first and strictly above 4 in the second. Their union now omits 4, and the intersection with the second set is the union of 2 through 3 and 5 through 6. Replacing that union by its outermost endpoints would silently restore the missing point.

### An experiment in the order of choices

Give the observer the freedom to name a finite selection of rows first. We can respond with a common time. Give the observer the freedom to add another row after hearing the time and we can no longer win by the same argument. The order of moves in this experiment is the order of the quantifiers.

In the counting theorem one is permitted to fix a definable family before choosing a constant. Choosing one fiber before choosing the constant would resemble fixing one row. The fact that every such choice has some answer would leave the main uniformity question unanswered. Exercise 23.6 gives a numerical version in which a moving parameter defeats every proposed constant.

## 10. Moving the origin of a determinant

The three integers zero, two and five give a determinant of 30 in the parabola calculation. If we translate all three inputs by one hundred, the evaluation rows now contain squares near ten thousand. Their determinant is still 30. The factored expression gives this immediately, since all three differences have stayed the same.

The invariance has a geometric explanation. A horizontal translation of the parameter by h changes the square from x² to x² plus 2hx plus h². In the evaluation matrix the second column gains h times the first, and the last column gains a linear combination of the original first and second columns. Perform the last column operation first to keep the original second column available. Both additions leave the determinant unchanged.

### Dilation behaves differently

Double each parameter instead. The second column doubles and the third is multiplied by four. The determinant is therefore multiplied by eight. The same factor arises in the three-difference product because each difference doubles. For the inputs zero, four and ten the answer is 240.

If the scale is negative, the factor is its signed cube. Multiplication of every input by minus one changes the orientation of the three sampled positions and the sign of the determinant. The Euclidean area remains the same. This example distinguishes a signed algebraic invariant from the nonnegative quantity used in the later analytic estimate.

### Why two distinct inputs are insufficient

One can use a line through any two distinct points of the parabola. At parameters a and b its slope is a plus b, by the difference of squares. Its intercept is minus ab. The difference between the parabola and the line at a new parameter x is therefore (x − a)(x − b). A third distinct point cannot lie on the same line.

Multiplying this vertical difference at c by the horizontal distance b minus a gives precisely the three factors in the determinant. This way of discovering the factorization uses interpolation instead of expanding the determinant. The first two points determine a simple model. The value at the third point measures the failure of that model.

Now let b approach a in a real calculation. The slope approaches twice a, giving the tangent line. The residual becomes (x − a)². The original three-row determinant vanishes when two rows agree, so taking a limit without first dividing by b minus a would lose this information. Divided differences in Chapter 19 retain it.

## 11. Removing an interval when one endpoint is missed

Let the observer visit the rational positions n/(n + 1), at nonnegative times n. These positions increase strictly. Cross multiplication of two consecutive terms gives a positive difference of one between the resulting integer products. Every position is below one, and positions can be taken arbitrarily close to one.

Choose the open interval from three fifths to four fifths. Membership requires both 5n greater than 3(n + 1) and 5n less than 4(n + 1). The first inequality says twice n is greater than three, and the second says n is below four. Only times two and three remain. The lower endpoint is never hit. At time four the observer does hit the upper endpoint, which the strict comparison excludes.

### Reading the complement from witnesses

For the set of visit times consisting of two and three, a left-free time has no visit at or below it. Those times are zero and one. A right-free time has no visit at or above it. Those times begin at four. The union of these two predicates describes every missed observation.

In this calculation the first and last visit can be read directly from a short list. The proof of outside_cut avoids constructing either endpoint. At a time that is neither left-free nor right-free, choose one visit at or below it and another at or above it. Convexity puts the time itself in the set. Nothing in this reasoning requires the two visits to be distinct.

This last point matters for a singleton. At its unique visit the same time supplies both witnesses. Replacing the weak comparisons by strict ones would leave that time uncovered by the argument. A one-point example is often a better diagnostic for this error than a long interval with an obvious interior.

### The empty and final intervals

If the observed set is empty, every time is both left-free and right-free. The two pieces overlap as much as possible, yet their union is still exactly the complement. If the observed set is every time from seven onward, there are no right-free times at all. The left-free predicate captures the entire complement. Both situations are covered by the same proof.

Return to the rational observer and replace the original interval by the open interval from four fifths to one. The new membership test asks for n greater than four. The upper comparison always holds. The sampled set is a final interval although the original interval is bounded in the real line. A claim that bounded spatial sets can only be visited at bounded times would require the observer to escape every bounded region.

## 12. Three eliminations of a real variable

The projection of a subset of a plane onto the horizontal axis asks whether some vertical coordinate is allowed. Even elementary examples benefit from writing down which variable is to disappear and which information about it must be preserved. We will carry out three eliminations by hand. Each illustrates a different behavior of a witness at a boundary.

### Two strict inequalities

Consider all real pairs with x² less than y and y less than 2x. Necessarily x² is less than 2x. Conversely if that comparison holds, the arithmetic mean of the two bounds is strictly between them. In fact subtracting the lower bound from the mean and subtracting the mean from the upper bound both give half their positive difference.

Factor the remaining inequality to get x times the quantity x minus two strictly negative. This requires x between zero and two. At either endpoint the lower and upper bounds agree. The strict inequalities then leave no place for a witness. Replacing both comparisons by weak ones closes the interval, with the unique witness zero at the first endpoint and four at the second.

If the vertical coordinate must instead be an integer, the existence of a real point between the bounds settles very little. At x equal to one the required integer would have to lie strictly between one and two. At x equal to three quarters the interval runs from nine sixteenths to three halves and contains one. Restricting a witness to a new domain changes the projection even where the two real bounds are well separated as functions.

The formal statements discrete_strip and dense_strip make this choice of domain explicit. Only the dense version can use the strict inequality between the bounds as the entire witness condition. In the discrete case a first admissible coordinate must still pass the upper test.

### An equation with two branches

Consider pairs satisfying y² equal to x and y strictly greater than x. A negative x cannot be a square. At zero the only possible y is zero and the strict inequality fails. For x positive the negative root is below x, leaving the positive root as the only candidate. As both sides are then positive, we can square the comparison without changing it. The resulting condition is x greater than x², equivalent to zero less than x less than one.

One can avoid choosing a square root in the first step. Substitute y² for x in the inequality y greater than x. We obtain y greater than y², so y lies strictly between zero and one. The squares of these y are precisely the numbers strictly between zero and one. The last assertion uses existence of a positive square root, which is a property of the real field. The first route used this property at the start. The second uses it when recovering all possible x.

Notice the danger of eliminating the two conditions separately. The equation has a solution at every nonnegative x, and the strict inequality has a solution at every x. Intersecting their projections would keep every nonnegative number. At x equal to four, for example, either square root works for the equation and five works for the inequality, but no single y performs both jobs. The witness in a conjunction must be shared.

### A leading coefficient that vanishes

For the last example require y positive and xy equal to x plus one. A mechanical division by x loses the fiber at zero. Inspect it first. The equation would read zero equal to one, so there is no solution. For x nonzero the only candidate is one plus the reciprocal of x. It is positive exactly when the numerator x plus one and denominator x have the same sign. This gives the two intervals below minus one and above zero.

There is a small but important difference between the excluded values minus one and zero. At minus one the equation still determines a unique y, and that y violates positivity. At zero the equation itself is inconsistent. If we now allow y to be zero, minus one returns while zero remains excluded.

Change only the right side of the equation to x. All nonzero x then admit exactly the witness one. At zero the equation has become an identity, and the fiber is the entire positive ray. A projection alone would give the full line and conceal the change in dimension of the fiber. A cylindrical decomposition has to remember it.

### What was eliminated?

In each example the answer is a Boolean combination of polynomial comparisons in x. The computations reveal three useful operations. Compare a pair of bounds, separate sign choices before squaring, and isolate the parameters at which a coefficient becomes zero. A general elimination theorem has to organize many such choices simultaneously. These examples establish the three particular projections. They do not by themselves prove closure under arbitrary projection.

## 13. Bounding roots without choosing a branch

Consider the family of equations y(y − x)(y + x) equal to zero. For every nonzero base coordinate x the roots are zero, x and minus x. At x equal to zero all three descriptions give the same value. A list of three total graphs therefore describes every fiber. At zero it contains three entries and only one distinct value.

To build a disjoint description, separate the base into the negative ray, the origin and the positive ray. Over the negative ray the order of the values is x, zero, minus x. Over the positive ray it is minus x, zero, x. At the origin keep only the root zero. This gives seven graph cells in all. The best uniform bound on the size of a fiber remains three.

### Three quantities to keep separate

The length of the original list of graph functions is three. The number of disjoint graph cells in the displayed decomposition is seven. The number of roots over the base point zero is one. Each of these numbers answers a different question. The graph list bounds all fibers at once. The cells also describe how the branches fit together. The fiber size counts actual points over the specified parameter.

In a proof concerned only with a uniform upper bound the repeated root does no harm. A proof that needs exact cardinalities must either remove repetitions or use disjoint branches. Over the reals, equality of arbitrary values is an extra issue for executable code. The list argument in fiber_bound can avoid that issue because it never asks whether two output values coincide.

### Turning off a graph

Now additionally require y to be strictly positive. The constant zero branch disappears. Of the other two branches exactly one contributes at every nonzero x and neither contributes at zero. This can be represented by a list of two partial graphs. One is defined for positive x and returns x. The other is defined for negative x and returns minus x.

This stack contains two candidate functions. The actual fiber size is at most one. In this case it is possible to merge the branches into the absolute value function on the punctured line. A single partial graph suffices. The bound from a presentation can improve when one exploits disjointness of the domains.

### What the finite list assumption excludes

It is instructive to try to describe the open region between zero and x over positive x by finitely many graphs. At the single base point one, the fiber contains every number strictly between zero and one. A list of length m would supply at most m values. The m plus one fractions with numerators from one through m plus one and common denominator m plus two are all distinct and lie in that interval. This contradicts the proposed list description. A band in the decomposition is essential.

## 14. A decomposition that respects two curves

Draw the line y equal to x and the parabola y equal to x² in the same coordinate plane. Each is the graph of a continuous function on the entire line. It is tempting to use just these two graphs as separate cells. They meet at two positions, and neither stays above the other throughout the common domain. A decomposition compatible with both has more work to do.

The difference between the second and first functions factors as x(x − 1). It vanishes at zero and one, is negative between them and positive on the two outer intervals. The base decomposition therefore has five pieces. In order these are the open ray below zero, the point zero, the open interval between zero and one, the point one, and the open ray above one.

### Counting cells without counting a crossing twice

Over each open base interval there are two distinct graph values. They divide the vertical line into five cells, the lower open ray, the lower graph point, the open interval between the points, the upper graph point and the upper open ray. As the base varies these produce three bands and two graphs. Over zero and one there is a single graph point and two open rays in each fiber.

This gives fifteen cells over the open base intervals and six over the two special base points. The total is twenty-one. This number counts a decomposition of the full plane compatible with both curves, including all the regions outside them. Counting only cells contained in the union of the two graphs gives six graph portions and the two intersection points.

We can check the dimensions separately. The nine bands over open intervals each have two free coordinates. There are six one-dimensional graph portions and four vertical rays over the exceptional base points. Finally there are two zero-dimensional points. These three counts add to twenty-one. The largest dimension attained by the union of the curves is one, even though the union projects onto the entire horizontal line.

### A different family over the same base

Take the closed strip consisting of points between the two graphs, with either ordering allowed. Over an open base interval the two graph cells and the middle band belong to the strip. At each exceptional base point only the single intersection point belongs. The same decomposition works for this set as well. The number of included cells is eleven. The presence of a band over an open interval raises the dimension to two.

If we require the two inequalities to be strict, all six graph portions and both exceptional points disappear. Three cells remain. Each projects onto a different open base interval. The resulting projection is the line with zero and one removed. Taking the closure in the plane puts back the boundary curves. Over either exceptional base point, approach along the midpoints of the shrinking vertical intervals to see the intersection point in the closure.

### Why the coordinate order matters

Viewed from the other axis the parabola is no longer a single graph. At a positive value of y it has one positive and one negative square root, while the line contributes the value y itself. At y equal to four there are three distinct horizontal positions, minus two, two and four. At y equal to one the positive square root coincides with the line. A decomposition performed in the reversed coordinate order will therefore have a different list of graph functions.

This flexibility is useful in a proof. Choose the parameters as initial coordinates when a uniform fiber bound is needed. Choose a direction in which the set is a graph when an injective projection is needed. The existence of a good coordinate order is not a license to change it halfway through a counting argument without tracking which projection and which parameters are then in force.

## 15. Filling an interval without scanning the rows

Return to the seven parameters of height at most 144 between one third and one half on the parabola. The global search builds all 47 reduced parameters and then discards the ones outside the window. A local search starts with the two ends of the window and asks whether the gap contains a new fraction. The answer includes the first possible denominator.

The endpoints have unit cross difference, since three times one exceeds one times two by one. Their mediant is two fifths. It lies strictly inside the window, and the denominator barrier excludes every denominator below five. The two new neighboring pairs have exactly the same unit cross difference property. We can therefore apply the argument again to each of them.

### Following both branches

On the left, one third and two fifths admit three eighths. This new fraction splits that interval into two gaps. The outer gap has denominator sum eleven and admits four elevenths. The inner gap has sum thirteen and is finished at our cutoff. The two gaps beside four elevenths have sums fourteen and nineteen, so neither contains any further fraction of denominator at most twelve.

On the right of two fifths, the interval ending at one half first admits three sevenths. Between two fifths and three sevenths the sum is twelve, just small enough. Insert five twelfths. Its new gaps have sums seventeen and nineteen. Between three sevenths and one half we must insert four ninths. The gap to its left now has sum sixteen. On its right the sum is eleven, so insert five elevenths. Both resulting sums exceed twelve.

Read the accepted fractions in increasing order by visiting the left branch first, then the new fraction, then the right branch. The list runs from four elevenths through three eighths and two fifths to five twelfths, three sevenths, four ninths and finally five elevenths. It contains the same entries as the row search in Chapter 3. Agreement on these entries is useful, but it is not the reason to trust the local stopping rule.

### A certificate for the whole window

Restore the two endpoints to the sorted list. Reading only the denominators now gives 3, 11, 8, 5, 12, 7, 9, 11 and 2. The adjacent sums are 14, 19, 13, 17, 19, 16, 20 and 13. All exceed twelve. Each adjacent pair has cross difference one, by the child identities of Corollary 15.3.

Suppose a reduced fraction of denominator at most twelve were missing. It would lie strictly inside one of these eight neighboring gaps. The denominator barrier applied to that pair would force a denominator of at least thirteen. This is impossible. Conversely, each recorded point is admissible. The denominators pass the cutoff, and the unit cross difference with a neighbor makes a common factor in its numerator and denominator impossible. This last observation is often a convenient substitute for a separate greatest common divisor calculation.

There is also a termination argument. Each child replaces one endpoint denominator by the sum of two positive denominators. Consequently the sum used to test the next child increases by at least one along any branch. Once the sum exceeds the cutoff the branch stops. At any stage there are at most two children, so bounded depth makes the entire search finite. This reasoning uses the positive denominators that the polynomial identity split_neighbors itself does not need.

### Reading the empty space

Two ordered neighbors with unit cross difference and denominators b and d are separated by exactly 1/(bd). The first gap above has length one thirty-third and the last has length one twenty-second. The smallest gap here, between four ninths and five elevenths, has length one ninety-ninth. Adding the eight gap lengths must recover one sixth, the length of the original window. The cancellation is simply the telescoping sum of successive differences.

It is the sum of the denominators that controls admission and their product that controls distance. The interval from three eighths to two fifths and the interval from five elevenths to one half each have denominator sum thirteen. They will both admit a new fraction at height 169, but the former has length one fortieth and the latter one twenty-second. Euclidean width alone does not determine the next jump of the rational point count.

## 16. Certifying a cutoff by bisection

The predicate Cutoff verifies a proposed row in two power comparisons. It does not prescribe how to find the row. To separate the search strategy from the certificate, take d equal to five and T equal to ten thousand. Begin with lower endpoint zero and upper endpoint sixteen. The lower endpoint passes the power test, while the upper endpoint fails.

The midpoint eight has fifth power 32768, too large. Retain the interval from zero to eight. At four the fifth power is 1024, so move the lower endpoint up to four. At six the fifth power is 7776 and at seven it is 16807. The final endpoints are six and seven. They differ by one, giving exactly the two inequalities required by the certificate.

### What remains invariant

At every stage the lower endpoint passes and the upper endpoint fails. If the endpoints differ by at least two, the integer part of their mean lies strictly between them. Its power either passes or fails, and replacing the corresponding endpoint preserves the two comparisons. The positive integer width strictly decreases, so the process stops with adjacent endpoints.

An initial failing endpoint always exists for a positive degree. The integer T plus one has positive power at least T plus one. At the other end zero has positive power zero, which passes even at height zero. These observations give a simple initialization without guessing an approximate root.

One may instead double a positive trial endpoint until it fails. Such an endpoint is eventually reached because the powers of two are unbounded. For instance two to the power j is at least j plus one by induction, so choosing j equal to T already suffices. The last passing and first failing trial endpoints give a potentially shorter starting interval for bisection.

### An inexpensive checker

Someone hands us the answer six along with a long transcript of intermediate tests. We can discard the transcript and check only the fifth powers of six and seven. The theorem cutoff_iff then supplies the comparison for every possible denominator. It is not necessary for the verifier to know whether the proposed value came from bisection, a table or a floating point approximation.

At this specific threshold the fifth-power graph contains the first six denominator rows, hence thirteen parameters. The same certificate works at every height from 7776 through 16806. At 16807 the new row has denominator seven and contributes six entries. The count jumps to nineteen. The certificate is sensitive to exactly the upper endpoint where membership changes.

The arithmetic in this discussion uses exact natural numbers. In a machine implementation with bounded integers an overflow during exponentiation could convert a rejection into an acceptance. A checker can compare successive products against a divided threshold before multiplying, but its own division and zero cases would then need an additional correctness argument.

## 17. Three points, three different areas

The first three parameters in the completed window, including its left endpoint, are one third, four elevenths and three eighths. Call them a, b and c in increasing order for this discussion. Their successive differences are one thirty-third and one eighty-eighth. The outer difference is one twenty-fourth. The determinant of the affine evaluation rows on the parabola is their product, one over 69696.

The same answer can be obtained by integral arithmetic. The three lifted rows have entries (9, 3, 1), (121, 44, 16) and (64, 24, 9). The three oriented cross differences in lift_factor are all one. Thus the lifted determinant is one. The product of the row multipliers is 9 times 121 times 64, or 69696. Dividing by that product recovers the affine determinant.

### The factor of two

The affine determinant is the signed area of a parallelogram. To see this, subtract the first row from each of the other two and expand in the first column. The two remaining rows are the displacement vectors from the first point. A triangle occupies half of this parallelogram. The Euclidean area of our triangle is consequently one over 139392.

The number one in the integral computation, the number one over 69696 in the affine computation and the number one over 139392 in the geometric computation express three different normalizations of the same configuration. A lower bound that is sharp for the first quantity cannot be used unchanged for the third.

### Why the middle point has this denominator

The middle parameter is the mediant of the outer ones. The outer cross difference is one and the outer denominators sum to eleven. The two child differences supplied by split_neighbors are therefore both one. We can see why the lifted determinant is minimal without expanding its nine entries.

The three factors also tell us what would change if we selected three other members of the same list. Take one third, three eighths and two fifths. The cross differences are again one for each pair, because three eighths is the mediant of the outer points. Here the product of the row multipliers is 9 times 64 times 25, or 14400. The lifted determinant is still one, but the Euclidean triangle is larger.

Taking one third, three eighths and one half instead changes the middle-to-right cross difference to two. The other two cross differences are one. Now the lifted determinant is two and the product of the row multipliers is 2304. The affine determinant is one over 1152. The three computations exhibit two independent causes of variation, the integer in the numerator and the product of the denominators.

### Conditioning a geometric calculation

A floating point evaluation of a small difference of products can be sensitive to rounding. If the three heights are known, one can often avoid this sensitivity by clearing denominators first. In the first of our examples the three numerators of the pairwise differences are unit integers. Their signs and nonvanishing can be checked before any division.

Clearing denominators always requires keeping track of the scaling. If two programs disagree by a large factor on a reported area, compare their row normalizations and their convention for triangle versus parallelogram before inspecting numerical precision. An exact integer computation can be completely correct for the wrong normalization.

In higher degree the same discipline is more important. The columns are monomials and a common row factor must clear them all. A determinant lower bound must account for the product of the factors used on the actual rows. Bounding each factor by a power of T is a deliberate loss of precision that makes the estimate uniform across all choices of points.

## 18. Choosing a short interval before seeing the points

Put a graph inside the unit square and assume the absolute value of its second derivative is at most six. Suppose the three rational points under consideration have common row denominators at most ten. How short must their interval be for Proposition 18.2 to force collinearity?

The cleared upper bound is three thousand times the cube of the interval length. For a length 1/K the condition is therefore K³ greater than 3000. Fourteen cubed is 2744 while fifteen cubed is 3375. A choice of fifteen suffices. The proof gives a bound of eight ninths on the absolute value of an integer. Zero is the only possibility.

### From triples to an equation for a whole piece

Partition the unit interval into fifteen equal pieces and assign shared endpoints to just one of the adjacent pieces. In a piece containing at least two distinct points of the graph, take the line through any two. Every further point is collinear with that pair because the determinant for the three points vanishes. Thus a single line contains the entire sample in that piece. An empty piece requires no line, and a singleton can be put on any line through it.

A graph has at most one point at a given abscissa. This ensures the two points used above determine a nonvertical line. The determinant criterion itself also handles vertical lines. When applying a graph estimate one must still know that the chosen triples arise from the same function on the interval where the derivative bound holds.

### Where the denominator ten came from

A bound of ten for each separate coordinate denominator would not justify a common denominator of ten. The point with coordinates one ninth and one tenth needs a common multiplier divisible by both nine and ten, hence at least ninety. The general product bound for separate denominators at most ten is one hundred.

Replacing the row bound ten by one hundred changes the strict test to K³ greater than three million. Since 144 cubed is 2985984 and 145 cubed is 3048625, the first sufficient integer K is now 145. A seemingly small ambiguity in the height convention has changed the number of intervals by nearly a factor of ten.

### When collinearity gives a count

If the graph is the parabola, each of the selected lines contains at most two points of the graph. Indeed substitution yields a quadratic with leading coefficient one. The first partition would therefore give at most thirty points under its stated hypotheses. The exact height search can do much better here, but the argument explains how an equation count becomes a point count.

If the graph contains a line segment, one chosen line can carry infinitely many real points and many rational points of bounded height. The determinant computation remains valid. It is the passage from a line to a uniformly bounded number of intersections that now fails. Removing the algebraic part in Chapter 20 addresses precisely this obstacle.

## 19. Watching the interpolation argument work

Before using thousands of columns, it helps to perform the matrix calculation with three. Take the functions one, x and x² at arguments 0, h and 2h with h positive. Subtract the first row from the other two. The remaining two by two determinant is h times 4h² minus 2h times h², which is 2h³.

In the Newton basis the three polynomials are one, x and x(x − h). At the sampling arguments their evaluation matrix is lower triangular. Its diagonal entries are one, h and 2h². To obtain the original third column add h times the second column to the new third column. That column operation leaves the determinant unchanged. The factor h³ now has a visible origin. It is the product of one difference in the second diagonal slot and two in the last.

### Altering only the last function

Replace x² by x³. The evaluation determinant becomes h times 8h³ minus 2h times h³, or 6h⁴. The leading coefficient of the quadratic interpolating the three cubic values must therefore be 3h. This conclusion follows by dividing by the previously computed determinant 2h³. We can check it without division by evaluating the polynomial 3h x² minus 2h² x at the three nodes.

The second derivative of x³ is 6x. Half of this derivative equals 3h at the middle node h. Rolle's theorem promised a point where the interpolation coefficient would be recovered. Symmetry of this particular choice of nodes lets us identify the point. The extra power of h in the determinant comes from the vanishing of the second derivative at zero.

For a translated interval this extra gain need not survive. Take nodes a, a plus h and a plus 2h. Write x as a plus t. The cubic expands as a constant, a term linear in t, the term 3a t² and the term t³. Subtracting the first two contributions does not change the determinant. The last two give 6a h³ plus 6h⁴. If a is fixed and positive, the cubic power of h is the leading order as h decreases. A bound intended to work uniformly across the interval must allow this behavior.

### Six columns and a hidden relation

At degree two the monomials in the plane can be ordered as one, x, y, x², xy and y². For points on the parabola the third and fourth columns agree. Every six-row minor vanishes, even on a very long interval. A coefficient vector with entries zero, zero, one, minus one, zero and zero displays a single relation valid on the whole graph.

What if we sample the curve with y equal to x³ instead? The columns become powers with exponents 0, 1, 3, 2, 4 and 6. They are linearly independent as functions on an open interval. Indeed a nontrivial linear combination gives a polynomial with at least one nonzero coefficient and cannot vanish throughout an interval. Therefore the full evaluation rows span a six-dimensional space. The selection argument in Lemma 19.1 gives some six arguments with a nonzero determinant.

This observation does not contradict the cover at degree two. The determinant argument examines only rational points of bounded height inside a short interval. Within that restricted sample there can be too few rows to detect the independence of the functions. Moreover, the resulting equation is allowed to vary between intervals. The cubic itself becomes an available global equation at degree three.

### A concrete degree calculation

For degree two there are six columns. The exponent of the interval length is fifteen. Each row multiplier is bounded by T⁴, making the product at most T raised to the power 24. Balancing the powers requires intervals of length proportional to T raised to the power −24/15. The covering exponent is eight fifths. This is a poor bound when compared with the much smaller exponents needed in the counting theorem.

At degree five there are 21 columns and 210 pairwise differences. The row cost is at most T raised to the power ten. The two exponents to balance are now both 210, giving a covering exponent of one. Degree six is the first positive degree for which the formula 8/(d + 3) is strictly below one. At that point it still requires 28 columns and derivatives through order 27.

The choice of degree therefore has two competing effects. A higher degree reduces the exponent in the final point count but asks more of the parameterization result. The required derivative order must be fixed before the height varies. The compactness of a parameter interval alone does not supply a uniform bound for derivatives of arbitrarily high order.

## 20. Deciding which part of a set to count

A statement about the transcendental part of a set invites a misleading question. How can a rational point, all of whose coordinates are algebraic, be in a transcendental part? The definition asks about the geometry available inside the set near a point. Testing the coordinates one at a time cannot answer that question.

Take the union of the open parabola arc with parameters strictly between zero and one and the three additional points (0, 0), (1, 1) and (2, 2). None of the three belongs to the open arc. The first two complete the closed parabola arc. The third remains isolated. A procedure that first deletes the open arc and then tests the three remaining points for isolation would retain all three. That is the wrong order of operations. Isolation must be tested in the original intersection when using Lemma 20.2.

### Adjoining a limit point

For the endpoint (0, 0), take the image of the half-open interval from zero inclusive to one exclusive under the parabola map. This is a connected positive-dimensional semialgebraic subset of the original set. It explicitly witnesses membership in the algebraic part. The other endpoint is handled by taking the opposite half-open interval.

The isolated point has a small ball around it containing no other point of the set. In any subset containing that point the singleton is relatively open. It is also relatively closed, as singletons are closed in Euclidean space. A connected subset containing the point must therefore consist of just that point. There can be no witness of positive dimension. This rational point belongs to the transcendental part.

Now delete the middle point (1/2, 1/4) from the closed arc. The two remaining pieces are still connected semialgebraic arcs individually. Their union need not be connected for the argument to work. Every one of its points belongs to at least one qualifying piece, which suffices. A definition requiring one connected witness for the entire algebraic part would have a different meaning.

### An irrational slope and one rational point

Consider the line segment from the origin to (1, √2). A point on it has coordinates t and √2 times t with t in the closed unit interval. If both coordinates were rational and t nonzero, their quotient would make √2 rational. To recall the contradiction, a reduced expression a/b for √2 would give a² equal to twice b². The numerator a must be even. Writing it as twice an integer shows that b is even as well, contrary to reduction.

Thus the only rational point on the segment is the origin. Nevertheless the entire segment belongs to its own algebraic part. The defining equation uses a real coefficient and is permitted by the definition. The algebraic part can remove a set even when it carries very few rational points.

Compare the three examples. The closed parabola contributes many rational points before removal. The irrational segment contributes one. The isolated rational point also contributes one, yet survives the removal. The classification is governed by the existence of semialgebraic witnesses inside the given set. It is not inferred from numerical density in a small search.

### Why a plane argument does not settle dimension three

The proof of Lemma 20.2 intersected a definable set with a plane polynomial curve. On a one-dimensional cell a single free coordinate describes the intersection. O-minimality then gives points and intervals. What if the polynomial in three variables is just the last coordinate? Its zero set contains an entire plane. Intersecting with that plane can leave an arbitrary definable plane set, with all the difficulties of the original two-dimensional problem.

The dimension of the ambient space has gone down by one, which is still real progress. What has disappeared is the immediate description by intervals. This example explains the choice of induction parameter in Chapter 23. It also explains why a plane proof built only from a uniform bound on isolated points would miss part of the problem in three dimensions.

## 21. The denominator of a periodic point

Consider real pairs with two pairs identified when both of their coordinate differences are integers. A class has a representative in the square where each coordinate is at least zero and strictly less than one. Subtract the floor of each coordinate to obtain it. Two representatives there cannot differ by a nonzero integer in either coordinate. This gives both existence and uniqueness.

Take the pair (5/12, 7/18). Multiplication by a positive integer n makes both coordinates integral precisely when twelve and eighteen both divide n. Their least common multiple is 36. The order of the class is therefore 36, while the height of this particular representative is eighteen. An attempt to identify order with height would fail by a factor of two even in this small example.

### Changing the representative

Add the integer vector (50, −20). The new pair is (605/12, −353/18). The denominator in each coordinate stays the same after reduction. For example a common divisor of 605 and 12 divides their difference after subtracting 50 times twelve, which is five. The height, however, is now 605. A claim that every lift of an order-36 point has height at most 36 is false.

The half-open box supplies two things simultaneously. It gives one lift per point and bounds the absolute numerators by the denominators. The order then bounds every coordinate height. A closed box still gives the second property but loses uniqueness on the boundary. An unrestricted choice of representatives loses both properties.

### Changing the lattice basis

Replace the coordinates in the box by their sum and the old second coordinate, reducing the sum modulo one. The inverse operation subtracts the second coordinate. Both operations respect integer equivalence. In the example the sum is 29/36, so the new representative is (29/36, 7/18). Its height is now 36. The order remains 36 because an integer kills both new coordinates exactly when it kills both old ones.

A proof depending on the equality of order and height would depend on a coordinate choice. The inequality used in the orbit argument is stable under this change. After every integral change of basis and return to the half-open box, a killing integer makes every coordinate integral, and the reduced denominators divide that integer.

### Losing information in projection

Project the original pair onto its first coordinate. Its image has order twelve. The three multiples of the original class by 0, 12 and 24 all project to zero, yet they are distinct. Their second coordinates modulo one are zero, two thirds and one third. A proof counting the first coordinates alone would have collapsed three different classes.

There are two ways in which a projection like this can still be useful. One can restrict it to a set where it is injective, as happens for a graph cell. Or one can give a uniform bound for the number of original points mapping to each image and pay that factor in the estimate. Without either form of control, a large orbit need not supply a large projected set.

This elementary square models only the choice of representatives and the action of integer multiplication. The inverse image of an algebraic subvariety under an analytic uniformization carries additional structure. Establishing definability on a fundamental region and analyzing the positive-dimensional semialgebraic parts there are the geometric tasks in the arithmetic application.

## 22. Locating all reduced triples at discriminant 23

The inequality in Lemma 22.2 allows a short exhaustive calculation. Work with integer triples (a, b, c), a positive, satisfying the weak reduction inequalities and 4ac minus b² equal to 23. Since a is at most c, the inequality 3ac at most 23 implies 3a² at most 23. Thus a is at most two. The possible middle coefficients must be odd because reducing the equation modulo four gives b² congruent to one.

For a equal to one the middle coefficient can only be one or minus one. Solving for c gives 24 divided by four, or six. For a equal to two the only odd choices allowed by the bound on the middle coefficient are again one and minus one. Now c is 24 divided by eight, or three. All four triples satisfy the weak inequalities, and all are primitive because the middle coefficient has absolute value one.

### A boundary identification

The two triples with leading coefficient one give real parts minus one half and plus one half. Their imaginary parts are both the positive square root of 23 divided by two. The two points differ by one. Translation by one is a modular transformation, so the vertical boundaries describe the same point of the quotient here.

The two triples with leading coefficient two have real parts minus one quarter and plus one quarter, and imaginary part the positive square root of 23 divided by four. Their squared modulus is three halves. They lie strictly inside both the circular and the vertical boundaries. The elementary enumeration gives four weakly reduced triples and three parameters after the described boundary identification. Identifying the resulting representatives with equivalence classes uses the fundamental domain theorem from T7.

One must refrain from identifying the two interior points merely because one is the reflection of the other across the imaginary axis. Reflection in that axis involves complex conjugation. The action defining the modular quotient is by holomorphic fractional transformations. The geometry of the standard fundamental domain makes the difference visible.

### Three heights in one example

The coefficient height of the quadratic parameter belonging to (1, 1, 6) is six. For (2, 1, 3) it is three. Their absolute discriminant is the same, and the imaginary parts of their upper roots differ by a factor of two. A calculation involving the vertical height of a point in the upper half-plane therefore measures a different quantity from the arithmetic height of its minimal polynomial.

The horizontal coordinates in these two examples are rational. Their denominators are two and four. The vertical coordinates involve the square root of 23 and are not rational. Applying a rational point counting theorem to the ordered pairs of real and imaginary coordinates would miss both points. A bounded-degree theorem is natural here.

For example the positive number √23 divided by four satisfies the polynomial 16X² minus 23. The polynomial is primitive, and a rational root would make √23 rational. Reduction of a purported fraction for that square root gives the same prime-divisor contradiction as for √2, now using the prime 23. The coefficient height of this vertical coordinate is therefore 23. The height of a coordinate and the coefficient height of the complex parameter must be kept separate when introducing a common counting threshold.

### What a numerical enumeration can certify

The bound on a, the parity test and the equation for c make the preceding list exhaustive without a search over all triples in a cube. For a new positive absolute discriminant D the same procedure first restricts a by 3a² at most D. It then tests integers b between minus a and a, asks whether D plus b² is divisible by 4a, and checks the computed c against a. A greatest common divisor test enforces primitivity when it is required.

Each rejection corresponds to a necessary condition. Each retained triple satisfies the defining equality and weak reduction inequalities by construction. Boundary conventions and equivalence testing are separate stages. The distinction parallels the earlier separation of membership, presentation and equality in a rational height search.

## 23. Reconstructing the constant in a two-step descent

A uniformity argument can become hard to follow when each stage introduces a fresh family and several constants. We will run the formal induction at order three through a depth-two example, keeping all the numbers visible. This will also show how the constants in the proof differ from the intermediate counts.

Assume the top family is dominated by a cover with piece count R satisfying the sixth-power estimate with constant nine. Thus for every parameter and positive integral height T, the sixth power of R is at most 9T. Suppose each child is controlled by a second cover whose piece count S satisfies the twelfth-power estimate with constant five. Assume every final piece contributes at most two points.

The cap two at the bottom gives a twelfth-power constant of 4096. Apply the product estimate to the second cover, asking for order six. The proof gives a constant of 4101, the sum of five and 4096. Apply the same estimate to the first cover, now asking for order three. The constant becomes 4110. We have obtained a single bound for the cube of the initial count, valid simultaneously for every member of the family.

### A numerical check at one height

Take T equal to 4096. The top piece count is at most five, since five to the sixth power is 15625 while six to the sixth is 46656 and 9T is 36864. The second piece count is at most two. Indeed two to the twelfth is 4096 and three to the twelfth is 531441, while 5T is 20480. With a final cap of two, at most twenty points survive.

The bound obtained from the formal induction is much larger. It says only that the cube of the count is at most 4110 times 4096. Even the cube of 256 lies below this ceiling. The loss comes in part from replacing a constant bound at the leaf level by a multiple of T. There is also a loss from bounding two unequal factors using the larger one in Lemma 23.4.

At this particular height direct rounding at each stage gives a more informative answer. The power estimate has another purpose. It packages the results into one inequality that can be used again at the next induction step without computing any real roots. The same packaging also lets the family of children change with the requested order.

### An empty child family

Suppose that for a certain parent the geometric construction produces no pieces at all. There is no maximum child count. A definition insisting on an index j for every parent would make it impossible to describe this perfectly good empty cover if the entire child type were empty.

The alternative in DominatedByCover allows a parent count of zero directly. The estimate then follows because a positive power of zero vanishes. If we tried to include order zero, zero to the zeroth power would be one under the conventions of the program. This explains the explicit positivity hypothesis even in the branch that appears to require no information about the exponent.

### Testing the induction against its intended application

Start with a geometric family and write down the parent count before introducing a polynomial. After choosing the desired order, write down the degree bound and the corresponding coefficient space. The number of covering equations is allowed to depend on the original parameter and height. The coefficient space and the finite set of coordinate choices must be fixed at this stage.

The domination step is now a statement about actual finite point counts. Select a cell carrying the largest projected count among those used. Its parameter includes the coefficients of the selected equation. That parameter may vary freely because the estimate on the child family was proved before it was selected. If the child constant were chosen only after selecting the polynomial, the entire argument would permit the constant to vary with height.

The proof therefore has two independent requirements. A single level needs a valid inequality comparing counts. Across levels the constants must have the right dependence. One can audit the first requirement on a finite example. Only the quantified argument addresses the second.

## 24. What a coefficient vector remembers

For a rational parameter p/q in lowest terms with q positive, the polynomial qX minus p is primitive with positive leading coefficient. Its maximum absolute coefficient agrees with the rational height. That agreement is a useful normalization check. It does not mean that finding an algebraic number from a coefficient vector works as it does for a rational number.

Take the two real roots of X² minus 2. They share exactly the same primitive irreducible polynomial. A coefficient vector can encode the pair, but it cannot say which real root we want. One remedy is to give an isolating interval. The positive root lies between one and two and the negative root between minus two and minus one. Another remedy, when working with all real roots of a fixed degree, is to attach the index in increasing order.

### The order of the roots is a finite choice

For a fixed nonzero polynomial of degree d there are at most d distinct real roots. To check this, divide by the linear factor belonging to a real root. The remainder is the value at that root and vanishes. Each other root must be a root of the quotient, because the removed linear factor is nonzero there. Repeat until a nonzero constant remains. This argument also explains why repeated roots cause no difficulty for an index of distinct roots.

For a family of real polynomials of bounded degree, the condition that x be the second distinct real root can be written using inequalities and quantifiers. Require the polynomial to vanish at x and require a root y strictly below x. Every root strictly below x must be equal to y. In particular the condition selects no root when there is only one. Replacing one lower root by a fixed finite increasing list gives the corresponding test for any prescribed index.

The word distinct is important at a collision. For the polynomial X² minus t, a positive t gives two ordered real roots. At zero there is one distinct root, with multiplicity two. The second-root condition becomes false. Below zero there are no real roots. The variation of the allowed indices is itself a definable condition. The fold in Chapter 13 is the picture of this change.

### A finite-fiber argument in the wrong direction

For each coefficient vector of a nonzero quadratic polynomial, at most two real numbers solve its equation. Suppose we take every vector of three integers with absolute entries at most T. Even after recognizing that each vector gives at most two roots, the elementary box estimate is twice the cube of 2T plus one. That has a fixed positive power of T. The target bound allows an arbitrarily small positive power for the relevant transcendental part.

There are two different sources of surplus in the box estimate. Several vectors can represent the same root. More seriously, the full coefficient box ignores the set whose points are being counted. Restricting the roots to an interval such as the unit interval still leaves many possibilities. But the entire interval is in its algebraic part. A bound on the number of roots alone has failed to detect that crucial geometric fact.

### Encoding two coordinates

Let the coordinates be √2 and √3. They both satisfy quadratic equations. The degree of the pair over the rationals is four. Here is a direct check. If √3 belonged to the field generated by √2, write it as a plus b√2 with rational a and b. This form describes the field because the inverse of a nonzero such expression is obtained using its conjugate.

Squaring gives a² plus twice b² plus 2ab√2 equal to three. Irrationality of √2 forces ab to vanish. If b vanishes we would have a rational square root of three. If a vanishes we would have a rational square root of three halves. Neither exists, since the exponent of the prime three in a nonzero rational square is even. The second square root therefore enlarges the degree-two field by a further factor of two.

A bound of two for each coordinate and a bound of two for the joint degree are thus different restrictions. In fixed ambient dimension one can pass from the former convention to a larger fixed joint bound by adjoining one coordinate at a time. The example reaches the product bound exactly.

## 25. A diagonal, a translation and an inversion

An equality between two values of the modular function does not force equality of the arguments. The diagonal in the plane of j-values therefore has a much richer inverse image in the product of two upper half-planes than a single copy of the diagonal.

Take a point z in the upper half-plane. The pairs (z, z), (z, z + 1) and (z, −1/z) all map to the same pair of j-values by modular invariance. For z equal to 2i the three second coordinates are 2i, one plus 2i and i divided by two. They are visibly distinct. Translation and inversion both come from matrices of determinant one.

### The test on the imaginary part

For inversion the matrix has first row zero and minus one, second row one and zero. Its determinant is one. If z has coordinates x and y, the imaginary part of its image is y divided by x² plus y². At z equal to 2i this gives one half. Using the reciprocal without the minus sign would produce a negative imaginary part. That change would take the point outside the domain of the modular function being used here.

The denominator in the general formula cannot vanish for an upper half-plane point and a real matrix of positive determinant. If c is nonzero, the equation cz plus d equal to zero would force z to be real. If c is zero, d must be nonzero since otherwise the determinant would vanish. Thus sign control of the numerator really does give sign control of the quotient.

### How a fundamental region changes the picture

The point 2i lies in the interior of the standard fundamental region. Its translate by one lies outside the vertical boundaries, and its inverse image under the displayed inversion has modulus below one. Restricting the two coordinates to the standard region removes these two extra representatives of the same pair.

On a boundary two representatives may still describe one class. The two roots with leading coefficient one in the discriminant-23 example differed by precisely the translation used here. This explains why a choice of representative and a proof of its multiplicity enter a point-counting argument before any estimate for the number of conjugates.

### Seeing the exceptional geometry

An equation of the form w equal to a fixed real fractional transformation of z defines a semialgebraic graph on the upper half-plane when the denominator is nonzero. Multiply through by the denominator and separate the real and imaginary parts. Both resulting equations are polynomial in the four real coordinates. Membership in the two upper half-planes adds just two sign conditions.

For a modular transformation, invariance of j puts this graph in the inverse image of the diagonal. The graph is connected because the upper half-plane is connected and the graph map is continuous. It has positive dimension because it projects homeomorphically onto that half-plane. We have produced an explicit source of semialgebraic witnesses upstairs.

The restriction to a suitable box can cut such a graph into smaller pieces. One must examine which positive-dimensional pieces survive that restriction. The elementary construction gives examples of special geometry. Deducing a classification of every possible positive-dimensional piece is the much deeper functional transcendence step in this subject.

## 26. Auditing a proposed finiteness proof

Imagine receiving the following numerical data from a geometric argument. Each object has a positive integral complexity n. Its distinct images are counted at a positive height H no larger than five times n². Their number N satisfies n at most three times N². A uniform power estimate at order six holds with constant seven. How far do these three facts take us?

In the notation of Theorem 26.4, A is five, B is three, p is two and q is two. The requested order p(q + 1) is six, exactly the one supplied. Cubing the lower inequality gives n³ at most 27 times N⁶. Apply the power estimate and then the height comparison. The resulting bound is n³ at most 27 times seven times five times n². Cancellation gives n at most 945.

### A check at the endpoint

The number 945 is a valid bound, but it need not be attainable. Equality in the final comparison would force equality at every intermediate step. In particular 945 would have to equal three times an integer square. Dividing by three gives 315, strictly between 17² and 18². Equality is impossible.

We can sharpen the bound without a large enumeration. From N⁶ at most 35 times n² and n at most three times N², substitute the second inequality into the first to get N⁶ at most 315 times N⁴. Since n is positive, so is N. Cancellation gives N² at most 315, hence N at most 17. Substitution back into the lower inequality gives n at most 867.

Does the system of inequalities itself permit 867? Take N equal to 17 and H equal to five times 867². The lower inequality is an equality. The upper one reduces, after dividing by the positive fourth power of 17, to 17² at most 315. Thus the sharper bound can be reached by numerical data satisfying the assumptions. This establishes sharpness for the numerical system alone, without constructing an arithmetic object with those data.

### An error in the orbit count

Suppose the original argument had counted images with multiplicity, and each distinct image could arise twice. Then the displayed lower inequality might apply to a list length L instead of the distinct count N, with L at most twice N. The corrected estimate is n at most three times the square of twice N, so B must be replaced by twelve.

The basic bound is now twelve cubed times 35, or 60480. The factor of two in multiplicity had become a factor of four in the lower coefficient, and cubing turned that into a factor of 64 in the conclusion. A bounded multiplicity costs a constant. A multiplicity that grows with n could instead use up the entire exponent gain.

### From a bound to a finite certificate

To finish a finiteness argument we must now understand the objects of any one permitted complexity. If the objects are primitive triples subject to the reduction inequalities, a complexity bound on the absolute discriminant bounds their coefficients. The finite enumeration described in Chapter 22 becomes available. If the objects carry an unrestricted extra real label, even the same triple with a single fixed discriminant could represent infinitely many labeled objects.

The point of finite_from_rows is to make the last required input explicit. For every complexity one supplies a list that contains all objects of that complexity. The bound 867 then calls for the list gathered below 868. A separate uniqueness argument would be needed to turn its raw length into an exact count. Finiteness needs only that no object is missing.
