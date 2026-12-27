# Discrete Mathematics with Lean 4

## Editorial review of the 213-page second edition

The best model for the next revision is already in the book. Sections 8.1, 8.R and E.3 begin with pieces on a strip, define legal tilings independently of a generator, prove that the generator finds each one exactly once and then identify the count in two other representations. Give the same treatment to the central examples in counting, probability and graphs.

[Reviewed PDF](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf) · [Lean source](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/MathBooks/Discrete.lean) · [Page map](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/discrete/edition.json)

## What the checks establish

At commit fd23d63 the course contains 94 lessons, 188 solved exercises and 395 named theorems, including the examples and solutions. After removing whitespace, each complete theorem block from the Lean source appeared on the physical page assigned in the page map. This comparison checks the printed text. It cannot certify indentation or the mathematical interpretation of a model.

An isolated copy of the course passed the repository’s tools/check_discrete.py with Lean 4.36.0 and Std. The standalone build, declaration checks, axiom inspection and kernel replay succeeded. Of 395 theorems, 160 reported no axioms, 47 used only propext, four only Quot.sound, 115 both of those, and 69 also used Classical.choice. These counts apply to the specified edition. A new edition needs a new check.

The 188 exercise headings point to 94 shared solution destinations. In 32 cases the heading lands a page before its own solution. Eight return links similarly open a page before the corresponding prompt. For instance, Exercise 1.1.2 on p. 6 points to the first solution on p. 6, while its answer begins on p. 7. Use the complete exercise number in both PDF destinations and test all 188 pairs after repagination.

## Priorities for the next edition

1. **Finish the counting argument on pp. 75–86.** Prove that the number of length-n masks with exactly k true bits equals choose n k. Split by the first bit and prove the empty and impossible cases. Then specialize to n + b positions with b separators. The existing inverse maps establish recovery, and inventory tracks counts. The proposed result would identify the cardinality of that class of words with the recursively defined number.
2. **Use explicit probability models on pp. 90–101.** Give the nonnegativity and total-weight conditions a name in Lean. Keep the more general algebraic identities and derive the probabilistic statements as corollaries. The substitution p = 2 in coinVar shows exactly what goes wrong when the interpretation is extended too far.
3. **Carry graph examples into general theorems.** Start by extending fiveSteps on p. 137 to every odd closed walk. Prove the converse for connected undirected graphs by assigning colours according to path parity. For trees, follow the three-station example with a cut exchange proof for finite weighted graphs. Keep the plane-count derivations conditional until a formal treatment of embeddings supplies their premises.
4. **Give students independent practice.** Keep the two solved exercises in each lesson and add a cumulative problem without a leading hint to each chapter. Place its answer on a later page. On pp. 22, 89, 101, 119, 165 and 176 there is room for a synthesis or a carefully chosen diagram. Make each scope note specific to the result on that page.
5. **Make navigation work in print and with assistive technology.** Provide a symbol index and numbered cross-references for workshop results. The PDF has no structure tags. Supply a tagged reading order, table headers, figure descriptions and text equivalents for formulas. Test keyboard navigation and a screen reader after export.

## Page-by-page editing instructions

Numbers below are physical PDF pages, including the cover. The entries are proposed edits. New mathematical results should receive their own statement, English argument, Lean proof and audit before appearing as verified material.

| Page | Focus | Editorial action |
| ---: | --- | --- |
| 1 | Cover | Keep Pascal’s triangle. Highlight both parents of 6 in row four and explain the green diagonal. The present colour cue singles out k = 1 while the question asks about the whole row. |
| 2 | Contents | Give all three study routes on p. 4 their own links. Expand “Mathematical toolkit” to name subtraction, bit length and word order so a beginner can locate the required convention. |
| 3 | Notation | Split data types from tactics. Print the actual lowercase commands decide, omega and grind. Put 3 / 2 in Nat and Rat side by side with their values 1 and 3/2. |
| 4 | First proof | Show the two goals immediately after constructor. Mark the input types above p and q, then let the reader diagnose the swap. Provide a setup check for the pinned Lean version before the first build. |
| 5 | Truth table | Drop the second paraphrase of “break a promise”. Use that space for one concrete telescope observation in each false-premise row to prepare §1.2. |
| 6 | Passing evidence | Annotate the nested arrow as P → (Q → R) beside pack. In the empty-premise argument spell out why a contradiction supplies any target, including 5 = 0. |
| 7 | Converse | Keep the counterexample beside Exercise 1.1.2. Label the two projections of Policy “necessary” and “sufficient”, then underline the only projection used in interlock. |
| 8 | An idle sensor | Contrast the satisfying triple (false, false, true) with (false, true, true). Have the reader circle the clause violated by the second triple before reading weakContract. |
| 9 | Distribution | Replace one repeated description of carrying P with a two-branch diagram. Decode rintro and the left and right tags at the exact lines where the branches split. |
| 10 | Classical reasoning | Underline the forward arrow in clause. Display the reverse implication as a short independent proof and ask why this direction can reuse a supplied disjunction without deciding P. |
| 11 | Negated existence | Put the scope brackets in ¬(∃ x, P x) and ∀ x, (¬P x). Write the three checks for witness 13 explicitly, then explain which checks decide performs. |
| 12 | Quantifier order | Relabel the table rows false and true to match Bool on p. 13. Circle one witness per row and invite the reader to look for one fully circled column. |
| 13 | Uniform witnesses | Expand the contradiction into false = y = true, explaining why the second equality is reversed. Label the step that fixes y before the row arrives. |
| 14 | A failed row | Distinguish no common witness from a blank row by reusing Figure 1.5. Every row there succeeds although the uniform choice fails. Introduce resolution after this comparison. |
| 15 | Resolution | Write the intermediate clause R ∨ G between the two resolution steps in logging. Explain the last contraction G ∨ G → G before showing the nested application. |
| 16 | Witness reuse | Highlight the same x in the input and output of item. Replace the advance disclosure of a + b + 1 with a blank asking for the half of the sum. |
| 17 | Odd sums | Separate the existence proof from the arithmetic check 42 = 2·21. The conjunction in pairExample checks both claims independently. Point readers to the explicit witness in oddPair. |
| 18 | Half-open intervals | Extend the drawing by a faint interval beginning at 6 or mark 6 as the next start. Add 2(b − a) = 2b − 2a = n immediately after establishing a ≤ b. |
| 19 | Unique fit | Supply the missing existence calculation n = 2q + r with r equal to 0 or 1, hence 2q ≤ n < 2(q + 1). Link the quotient law to §4.1. |
| 20 | Changing endpoints | Shade the shared value 2 in two closed intervals. Align the strict step in the proof of ordered below that drawing to show exactly where the altered condition fails. |
| 21 | Two reports | Draw A, B and C as three vertices with two labelled edges. In the triangle proof add arrows for both uses of A ↔ C so readers can track mp and mpr. |
| 22 | Reconstruction | Use the spare lower page for a solved synthesis. Combine endpoints and reconstruct to obtain (∃ B, One A B ∧ One B C) ↔ (A ↔ C), marking the classical direction. |
| 23 | Membership | Rename “membership tests” to “membership predicates”. Explain why an arbitrary function A → Prop need not supply an executable Boolean test. Label funext and propext separately. |
| 24 | Set separation | Place 5 and 6 on opposite sides of both tests in twoDescriptions. Distinguish testing the boundary from proving equality for arbitrary n. |
| 25 | Power sets | Show x ∈ S, S ⊆ T and S ∈ power T on three aligned lines. In preMeet unfold both sides once so the reader can see why reflexivity suffices. |
| 26 | Image collision | Draw true and false converging on 0. Put the empty intersection on the left of the diagram and the common output on the right, with a different mark for each source. |
| 27 | Repair by injectivity | Display f x = y = f z before invoking injectivity. Label the combined result obtained by pairing fromBoth with intoBoth, then introduce the inverse that enforces it. |
| 28 | Shift | List 0, 1 and 2 as all omitted outputs of the shift by three. Make clear that the second conjunct of shift witnesses just the omission of zero, sufficient for nonsurjectivity. |
| 29 | Coincident inverses | Display g(y) = g(f(r(y))) = r(y) with the right law first and the left law second. In the first induction example distinguish length n from the final index n − 1. |
| 30 | Splitting sums | Show a prefix of two terms and a suffix of three with indices 0,1 and 2,3,4. Rewrite the successor term as a(m+n) on both sides before simplifying. |
| 31 | Square growth | Draw a square with the new row of n and column of n + 1 in separate colours. Start the diagonal argument with subsets as rows, reconnecting to p. 23. |
| 32 | Diagonal subset | Display the first four rows of k < n and flip their diagonal. Explain why the finite picture suggests the all-true predicate while irreflexivity proves it for every n. |
| 33 | Even naturals | Give the inverse m ↦ m / 2 on even inputs and show its failure on 3. Mark the three conjuncts in evens as landing, coverage and injectivity. |
| 34 | Matrix products | Expand the second output into its two coefficients as well as the first. Name the intermediate vector (5, 3) on the way from (3, 2) to (8, 5). |
| 35 | Reading columns | Lay out the four scalar equalities recovered from the two basis tests. Separate the stream table visually so its pair of indices cannot be mistaken for matrix coordinates. |
| 36 | Recovering streams | Show the quotient and remainder of 2i and 2i + 1 in two rows before simplifying. Identify the uses of pair equality and function equality in recover. |
| 37 | Two inverse laws | Pair each identity with the consequence it gives. Add the one-line proof of surjectivity, choosing separate s, and link back to §2.3. |
| 38 | Linear search | Explain the two constructors of a list just before the induction. Mark the branch where a successful head makes the induction hypothesis unnecessary. |
| 39 | Repeated keys | Annotate [8, 3, 5, 3] with the comparisons actually executed for 3 and 4. State explicitly that tracePair certifies the two Boolean results. Cost enters in §3.3. |
| 40 | Growth constants | After chunks, give two lists where evaluating both halves does extra work. In Bound mark c and N as fixed before n, recalling the quantifier game on p. 13. |
| 41 | Startup cost | Compare (c, N) = (8, 24) and (9, 12). Qualify the threshold of 24 as minimal for the chosen multiplier eight. |
| 42 | Quadratic growth | Show n > c and n > 0 separately before multiplying by n. Then place scan and cost side by side to identify the comparisons being counted. |
| 43 | Worst case | Compare a last-position hit with a miss of length four. Only the hit refutes the converse of fullMiss. Combine upper and tight into one explicit worst-case statement. |
| 44 | Binary search | Add a candidate-count column reading 8, 4, 2, 1 to the trace. Write the new bound as 2^(k − 1) to remove any ambiguity about the exponent. Call the Boolean response nonincreasing under false < true. |
| 45 | Probe budget | Write the new width bound in each branch, including the case l = r. Distinguish the invariant that proves the returned value from the recurrence that counts probes. |
| 46 | Insufficient rounds | Show b = 0 and b = 1 producing the same two reports for this search. Add the separate decision-tree argument from §11.2 before claiming a lower bound for all strategies. |
| 47 | Divisibility | Rename this chapter “Number theory and reversible encoding” to reflect its actual examples. Remove the repeated assurance that zero is allowed as a divisor. Give a proof or a precise reference for uniqueness in division. |
| 48 | Zero divisor | Explain the unused hypothesis _hm. Positivity licenses the ordinary remainder interpretation, while Lean’s cited identity also handles modulus zero under its total operation. |
| 49 | Binary order | Put weights 1, 2, 4 and 8 over the list for 13. Place the conventional written numeral 1101 beside it and mark the low bit in both representations. |
| 50 | Padding | Contrast appending false with prepending false on [true]. Add the short proof that a positive divisor of p is at most p, justifying the Fin (p + 1) search. |
| 51 | Euclid | Prove the step from (84, 30) to (30, 24) by preserving common divisors in both directions. Separate this explanation from the evaluated equality rhythm. |
| 52 | Wheel | Add a row of complete quotient classes 0 through 4 below the wheel. Explicitly connect the return at step five to the residue 9 at step four. |
| 53 | Periodic solutions | Write the first three successful times 4, 9 and 14. Explain the distinction between the varying quotient and fixed residue before changing the model to bank numbers. |
| 54 | Eight banks | Show 3·3 = 9 ≡ 1 modulo 8 to justify cancellation. For stride two, compare indices 1 and 5 to expose the smaller period four. |
| 55 | Bounded lanes | Replace “odd-stride result” with “stride-three result” unless a general odd-stride lemma is added. Reuse recover from §2.3 to identify the argument behind unique. |
| 56 | Composed inverses | Display A → B → C and the two arrows back. For spare list the two unused pairs and explain why behaviour there is unconstrained by RoundTrip. |
| 57 | Two clocks | Give the intermediate quotient q = 7k + 3 and substitute it into 5q + 2. Run the reverse substitution as well to establish both directions of simultaneous. |
| 58 | Consecutive times | Write two successful times as 35a + 17 and 35b + 17. Derive b ≥ a + 1 from strict order, which excludes every candidate in the open interval. |
| 59 | Square borders | Retain the geometric argument but replace the repeated computation from p. 31 with a proof that odds n equals total (fun i => 2*i+1) n. Show the common initial value and successor. |
| 60 | Nested squares | Write the four intermediate side lengths 9 through 12 beside the odd increments. Explain why 12² ≥ 8² allows natural subtraction to represent the difference of the areas. |
| 61 | Pack sizes | Mark the residue classes modulo three above the columns. For n ≥ 11 show both 8 ≤ n − 3 and n − 3 < n before applying the induction hypothesis. |
| 62 | Last gap | Combine gap with allLarge to state that seven is the greatest unattainable request. Show the unpacked orders for 8, 9 and 10 beside the unsuccessful cases for seven. |
| 63 | Tree induction | Draw the uneven tree and its mirror. Colour the two child subtrees differently so the two independent induction hypotheses have visible referents. |
| 64 | Mirror twice | Link the unary-node warning to p. 153. The identity involving all internal nodes changes, while the formula tips = binary forks + 1 survives. Explain the distinction before leaving trees. |
| 65 | Repeated squaring | Preview sameBits on p. 206, which equates decode with §4.2’s value. The true branch needs 2v + 1 = 1 + 2v. Mark the return values 1, 3, 9, 243 in the trace. |
| 66 | Padding and work | Add one row to the exponent trace with a padded high zero. Show the unchanged result and the extra recursive step, then ask which quantities remain unchanged in Figure 5.5. |
| 67 | Accumulator | Write the induction hypothesis at accumulator a + 3 before simplifying. Explicitly identify n as the decreasing measure and a + 3n as the conserved quantity. |
| 68 | Stack trace | Above the five instructions give their source expression and parenthesisation. Mark the original top entry throughout, then ask when the saved entry could first be lost. |
| 69 | Compiler correctness | Explain that none encodes addition and addTop leaves an undersized stack alone. Display the two substituted continuations. A separate safety lemma could exclude underflow during the emitted prefix. |
| 70 | Operand swap | Show both instruction lists for two unequal literals. They differ even though swap proves equality of executions. Explain why addition’s commutativity is used only after compilation correctness. |
| 71 | Cartesian lists | Label the arguments of grid in both signature order and output order. Try a duplicated fabric to show precisely why gridSize counts positions with multiplicity. |
| 72 | Exchanging choices | Print the output of the exchanged grid next to small. Match the pairs by swapping coordinates and point out how enumeration order changes despite equal lengths. |
| 73 | Overload | Extract the tail inequality explicitly from head ≤ k and the strict total bound. Give an attainable near-balanced vector such as (5,5,5,4,4) for 23 jobs. |
| 74 | Capacity | Show on (3,3,3,3) why replacing the strict surplus by equality loses the witness. Distinguish the role of exactFit from the universal contrapositive capacity. |
| 75 | Selections | Introduce perm and choose as recursive counts. Pair each branch of choose with “contains the new candidate” or “omits the new candidate”, keeping the impossible case visible. |
| 76 | Ordering factor | Move the explanation of the shift identity from p. 77 above orders. Count an ordered j-tuple with a marked candidate by separating fresh candidates from the j occupied positions. |
| 77 | Impossible teams | Derive choose n k = 0 for k > n as a short corollary using positivity of fact k, proved by induction. Keep the empty team case alongside the full order. |
| 78 | Pascal prefixes | Identify the new c with the preceding choose by an explicit induction or a shared definition. Mark k as the last included column, giving k + 1 summands. |
| 79 | Doubling rows | Complete the cover problem with rowPart n (n + 1) = rowPart n n + 0. Distinguish the algebraic recurrence from an enumeration of subsets by size. |
| 80 | Separators | Keep b for the number of bars throughout, including the takeaway on p. 82. Draw a word with empty first and last trays as well as the existing pair of adjacent bars. |
| 81 | Stars and bars | Write both smaller problems directly beneath the two Pascal terms. Reuse outside from §6.4 after identifying the two c definitions to eliminate the duplicated beyond proof. |
| 82 | Positive trays | Show all six positive triples as permutations of (3,1,1) and (2,2,1). State that reduced evaluates ways 2 2. Add inverse maps for reserving and returning one tile per tray. |
| 83 | Inverse maps | Trace the split and re-encoding of a word starting with two bars. Distinguish the induction on tray counts in recoverTrays from the induction on bits in recoverWord. |
| 84 | Inventory | Combine inventory with recoverWord to deduce the counts of the decoded trays from any word. Then connect the constrained set of words explicitly to ways by a first-symbol recurrence. |
| 85 | Mask generation | Put the three obligations on one line, membership, length and absence of repeats. Mark generated and outputSize against their own obligations and point to p. 86 for uniqueness. |
| 86 | No repetitions | Draw a two-column proof for equality within a block and impossibility across blocks. State the unproved generalisation of threeOfFour as the target of an additional counting exercise. |
| 87 | Two branches | Move distinctBlocks ahead of uniqueMasks and apply it there. Reuse it for tiles on p. 106, giving the downloaded Chapter 8 the needed dependency or a shared helper. |
| 88 | Pair counts | Draw two triangles and the rectangular cross term for six and four jobs. Label the 21 same-group conflicts separately from the 24 between-group pairs. |
| 89 | Rebalancing | Derive the exact improvement a − b and illustrate the boundary a = b. Show how decreasing the natural conflict total guarantees that repeated improving moves terminate. |
| 90 | Complement | Explain why the identity holds for any rational numerator at positive total. Add a = 3 and t = 2 as a warning that a valid event also needs a ≤ t. |
| 91 | Disjoint weights | Put a six-by-six grid behind the 11 winning outcomes. State that disjointSum proves addition of shares with a common denominator. Disjointness enters through the interpretation of a + b. |
| 92 | Event counts | Finish the workshop with one typed corollary applying bounded and unitInterval to nonempty lists. Show the conversions from natural counts to rational weights. |
| 93 | Conditioning | Colour the column of total mass b and label its part of mass j. Give an example with b = 0 to show why unchanged has a strict positivity hypothesis. |
| 94 | Two events | Calculate P(A) = 1/2 next to P(A given B) = 2/3 and classify the events. Distinguish independence of the complement from asking for a conditional on zero mass. |
| 95 | Feasible tables | Evaluate a = b = 3/4, j = 1/4. The fourth cell is −1/4 even though both upper bounds hold. Use this to motivate the lower bound a + b − 1. |
| 96 | Bayes | Align the 2,000-item example with the previous 10,000-item table by displaying the factor five. Derive the denominator pr + (1 − p)s explicitly from the two flag sources. |
| 97 | Empty samples | Contrast amongFlags 0 0 and amongFlags 0 5. Print the outputs none and some 0 alongside their meanings. Keep this distinction beside the formula for posterior. |
| 98 | Weighted averages | Add a validity predicate requiring nonnegative weights summing to one. Show that linear remains valid for arbitrary lists and that interpreting avg as expectation requires this extra premise. |
| 99 | Bernoulli spread | Evaluate the identity at p = 2 to obtain −2. Explain why this algebraic substitution is allowed by coinVar and why no probability law has those weights. |
| 100 | Two trials | Derive the middle coefficient a + b − 2j as (a − j) + (b − j). Mark which joint cells contribute to each possible value of the sum. |
| 101 | Covariance | Use the available space to graph variance against j for fair bits. The formula reduces to 2j on [0,1/2]. Mark the opposite, independent and shared cases explicitly. |
| 102 | Strip recurrence | Place the empty list and the singleton list containing an empty tiling side by side. Ask which one gives a single legal object at width zero before showing tiles. |
| 103 | Generator length | Group the five outputs by first tile, labelling the block sizes three and two. Explain that size counts list entries pending the membership and uniqueness arguments. |
| 104 | Strict growth | Show the deliberately excluded comparison count 0 = count 1. For target width four compare [2,2], [3,1] and [2,1] to isolate the two conditions defining Legal. |
| 105 | Exact coverage | Break the long argument into soundness and completeness. In the converse direction show separately why a leading square leaves width n + 1 and a domino leaves n. |
| 106 | Disjoint lists | Replace the repeated list argument with distinctBlocks from p. 87. Collect size, exactTiles and distinctTiles into a single conclusion before introducing the next recurrence. |
| 107 | Uniqueness | Put the two recurrence equations under one another. Mark the terms made equal by the induction hypotheses and show the final cancellation without truncated subtraction. |
| 108 | Initial data | Write the impossible third-term equation for initial values 1 and 0. Use the same example to explain why uniqueness alone leaves open whether a natural-valued solution exists. |
| 109 | Merging cost | Give the per-level totals 8, 12, 14 and 15 and their sum 49. Specify what a proof connecting budget to an executable merge routine would additionally need to establish. |
| 110 | Power-of-two inputs | Check the lower estimate at h = 1 to explain the threshold h ≥ 2. Qualify the growth statement by its input family and the specified recurrence. |
| 111 | Geometric series | Display the product through degree three for r = −2. Mark the coefficient pair at each degree that cancels, including the exception at degree zero. |
| 112 | Running sums | Show the first three cumulative coefficients beside the first differences. Add a short transition explaining how both the inverse calculation and the coming count work position by position. |
| 113 | Two tests | Give repeated entries separate position labels. In the table for [1,2,2,3,5], mark both copies of 2 in the overlap and check the equality 3 + 2 = 2 + 3. |
| 114 | Three tests | Add the list-level version of triple by induction and summation. The displayed theorem currently compares three Boolean values at a single observation. |
| 115 | Schedules | Mark days 3, 5 and 15 on a strip numbered 1 to 15. Day 15 must add two task counts and one overlap. Explain why day zero never enters the recurrence. |
| 116 | Quotients | Factor the three repeated arguments into a lemma for mult d n with d positive. Give a period-four and period-six example to distinguish overlap at day twelve from day twenty-four. |
| 117 | Formal series | Write the constant, linear and higher-coefficient equations for (1 − x − x²)T(x). Explain why each calculation is finite even though T has infinitely many coefficients. |
| 118 | Cut identity | Draw the two disjoint possibilities at the cut. For a crossing domino shade its two occupied cells. Include m = n = 0 to explain the two terms in the smallest case. |
| 119 | Identifying counts | Use the blank space to show the full chain from legal words through list length to t n and fib (n + 1). Link to pp. 103, 105, 106 and §E.3 for each justification. |
| 120 | Active vertices | Show a loop at 1 and an isolated 0. Indicate where the neighbor witness enters the forward implication and why the reverse can take the vertex itself. |
| 121 | Relations on a line | Draw the two instances 0–1–2 and the lone loop separately. Label the law each one violates so a student cannot conflate failure of transitivity with failure of reflexivity. |
| 122 | Joining tables | Draw arrows from the original rows to their two projections. Colour the shared course and box the exact pair of rows that would violate the functional dependency. |
| 123 | Spurious rows | Write both supporting triples for Joined Lab false true true. Underline the field that otherKey forces to agree and contrast it with the field constrained on p. 122. |
| 124 | Relation products | Give the three-state Boolean matrix for 6 → 7 → 8 and compute entry (6,8) in its square. Clarify that Then itself describes a predicate with an existential intermediate vertex. |
| 125 | Associativity | Draw x → u → v → z with the two possible pairs of parentheses below it. Compare the left-to-right travel convention to column-vector composition on p. 34. |
| 126 | Smallest closure | Collect stay, direct and appendTrip as the proof that Trip has all the required properties. Then use least as the other half of the minimality argument. |
| 127 | Class overlap | Mark precisely where reflexivity is needed to extract a shared element from equal membership predicates. Ask why two empty classes would defeat that direction. |
| 128 | Label maps | Exhibit strict coarsening. Use hour labels modulo twelve followed by parity. Hours 1 and 3 merge although their original labels were distinct. |
| 129 | Resource order | Add a miniature diagram placing (6,4) and (2,9) below (6,9). Label the axes with units so numeric size in one coordinate cannot compensate for a deficit in the other. |
| 130 | Least upper bound | Place the separate-use requirement (6,9) beside the simultaneous-use requirement (8,13). Ask which one the predicate test actually proves, and why. |
| 131 | Representatives | Show the directed path u → x → y → v, distinguishing the two within-component moves from the given comparison. Beneath it draw the reverse argument with the labels exchanged. |
| 132 | Component labels | Unfold Ticket at one z. To establish equality from mutual travel, identify exactly which composition proves each direction. Give a sample predicate that fails to describe a component. |
| 133 | Ordering components | Highlight the restriction to predicates of the form Ticket R x. For an empty relation domain the false predicate need not have a representative. Explain why reflexivity on arbitrary predicates fails. |
| 134 | Simple graphs | Draw three changes to one set of reports. Erase a loop, symmetrize a single arrow and combine reciprocal arrows into one undirected edge. Tie each to Near. |
| 135 | Minimality | Add the failed test for mutual communication at stations 7 and 8. State which part of Simple the proof of minimal uses and which part was already guaranteed by Near. |
| 136 | Two colours | Label the five-cycle’s last edge as the contradiction. Underline the implication from adjacency to opposite sides. Explain why the converse only holds in the complete example. |
| 137 | Odd walks | After fiveSteps, state the induction target for an arbitrary odd closed walk. Repeated vertices are allowed by the theorem. A separate proof must address the converse characterization of bipartiteness. |
| 138 | Relabeling | Print the two adjacency matrices with row and column order false, true. Show the simultaneous exchange of both axes. Emphasize that the example uses directed edges. |
| 139 | Composing maps | Write the domains above f, p, q and g. Give a pair of graphs with the same loop counts but different edge counts to illustrate why the invariant alone cannot certify isomorphism. |
| 140 | Closed cuts | Draw the two parity classes on the rail line. In the proof mark how the invariant moves across the first edge, then contrast this induction order with the last-edge constructor on p. 126. |
| 141 | Unreachability | Add the reverse implication from a separating closed set to failure of travel, using trapped. Distinguish the existential cut from an algorithm that actually finds a cut. |
| 142 | Two route tests | Place the arrow list and the vertex list under the same route. Explain why Perm preserves multiplicities and how returning to the origin is visible in the explicit witness. |
| 143 | Route lengths | Write both forced equations, tail length = 4 and tail length + 1 = 3. Draw the three weighted roads beneath the new heading and label their directions. |
| 144 | Potential bounds | Tabulate the slack for each road as 0, 0 and 2. Show that the cheaper path uses only zero-slack edges and that the proof tests the omitted road too. |
| 145 | Counting plane moves | Replace the repeated description of the leaf move with a sketch containing the outer face. Draw the same graph after a split and label the increment of each count. |
| 146 | Face lengths | Keep 3f ≤ 2e visibly separate from Counts. Show that the single-edge triple (2,1,1) satisfies the invariant yet fails the face bound, anticipating the exception on p. 147. |
| 147 | Numerical obstruction | Display K₅ and K₃,₃ in separate rows with v, e, implied f and required side bound. Mark the missing geometric justification for applying the arithmetic model to each graph. |
| 148 | Three slots | Print the first six slot labels 0,1,2,0,1,2. Present noTwo and schedule as the lower and upper parts of one optimality result. Keep the codomain Fin 3 explicit. |
| 149 | Renaming colours | Give a constant renaming as a counterexample when injectivity fails. Before handshaking, contrast the new edge list, which allows loops and repeats, with Simple on p. 134. |
| 150 | Endpoint counts | Write the six entries 0,0,0,1,0,1 beneath sample. Change the roster to [0,0,1,2] and calculate the overcount to motivate the exact multiplicity in bump. |
| 151 | Handshaking | Derive that the number of odd-degree vertices is even, grouping the degree sum by parity. Add the precise roster assumptions and a Lean corollary if this consequence enters the text. |
| 152 | Tree models | Place the constructors of §§5.3 and 11.1 side by side. Label forks as binary branching nodes, links as unary nodes and tips as leaves, using one tree throughout. |
| 153 | Unary nodes | Expand small by adding a second unary node. Compare counts before and after to reconcile the leaf formula with the warning on p. 64 about all internal nodes. |
| 154 | Edges and questions | Show the substitution edges + 1 = 2·forks + links + 1 and group one copy of forks with 1. Mark the change of model when unary links disappear from the quiz. |
| 155 | Decision leaves | Explain why answers counts leaves even if two leaves carry the same verdict. Add an injective assignment from distinguishable cases to leaves as the missing link to a decision problem. |
| 156 | Twenty outcomes | For the converse example partition twenty distinct labels into two sets of ten and continue halving. State the freedom to ask any subset question before asserting five suffice. |
| 157 | Traversal | Draw the two different trees with the same inorder list. Mark the root’s position in each traversal of the 1,4,9 example, then mirror the diagram. |
| 158 | Reversing order | Expand reverse (left ++ [a] ++ right) before invoking the hypotheses. Keep the root entry visually fixed while swapping the two reversed lists. |
| 159 | Rank descent | Write the induction invariant with its quantifier over all vertices of rank at most n. Explain that the root is exempt and p r need not equal r. |
| 160 | Parent selections | Trace 3 → 2 → 1 → 0. Separate adjacency of each selected edge from the decreasing rank. Indicate that noPair handles a cycle of length two and extend the inequality argument to longer cycles. |
| 161 | Three stations | Label the triangle edges first, second and third as well as by weight. Replace the repeated optimal-cost explanation with the three candidate edge sets. |
| 162 | Tied costs | Tabulate the costs after the three omissions for both (5,2,8) and (3,7,7). Explain why two minimizers need only tie each other while beating the remaining option. |
| 163 | Unique optimum | Prove the converse by constructing another minimizer whenever the maximum ties. Keep the conclusion scoped to three edges. Introduce the code tree with one explicit prefix code. |
| 164 | Binary slots | Write the words 0, 10 and 11 beside the sample tree. Group all eight length-three strings by these prefixes, giving counts 4, 2 and 2. |
| 165 | Kraft equality | Use the spare space to prove slots as a sum over leaves whose depths fit the budget. Distinguish insufficient depth from an incomplete prefix code, which needs a separate model. |
| 166 | Boolean tables | Write the four ordered inputs before the extensionality proof. Contrast the Boolean expression x == y with the proposition x = y at one concrete input. |
| 167 | Unary functions | Give the four two-bit output signatures in the exact order used in unary. Follow with the count of sixteen binary functions and show why the arity changes the exponent. |
| 168 | Shannon expansion | Draw the selector with signals for low and high branches. Mark which restriction of XOR is the identity and which is negation before substituting into mux. |
| 169 | Redundant selectors | Reduce the four-term formula at the single input (true,false). For irrelevant identify the hypothesis as equality of functions on the entire residual domain. |
| 170 | NAND basis | Connect the three identities to normalForm by substituting them in one minterm. Specify how constants are represented before claiming universality for an arbitrary number of inputs. |
| 171 | Shared gates | Draw the common t wire feeding the two middle gates. Count four NAND gates for the low bit with sharing. Label the separate carry output and avoid deriving a circuit cost from extensional equality. |
| 172 | Karnaugh grouping | Use distinct outlines for the two covering products and a dashed outline for the redundant pair. Explicitly label the Gray-code order and the wraparound adjacency. |
| 173 | Essential inputs | Add witness pairs showing dependence on y and z alongside needsX. Fix x to true for y and false for z. Separate variable dependence from minimum gate count. |
| 174 | Full adder | Revise the chapter footer. The function ripple returns a natural number that includes the final carry at its place value. A separate bit vector and carry would require another output type. |
| 175 | Carry induction | Display the successor calculation with the changed carry before using stage. In the example print both the two low output bits 00 and the full result 100. |
| 176 | Incoming carry | Apply oneMore to the empty word and to two all-one operands. Show that the full sum changes by one even when the low bits wrap. Add a separate modulo statement for fixed-width output. |
| 177 | Grammar | Draw the derivation trees for (()) and ()(). Replace the prompt asking a local tape update to consume a word with an explicit initial tape and one specified write and move. |
| 178 | Length invariant | Show the witnesses k + 1 for wrapping and i + j for joining. Add an even-length word such as )( that still fails, with a proof based on its first symbol. |
| 179 | Change bits | Mark the initial bit as a separate input in the trace and label which column is the previous state. Contrast balanced counts with well-nested grammar membership. |
| 180 | Signal recovery | Expand the four cases of p XOR (p XOR x) = x in a margin table. State the recovery direction actually proved and ask for the reverse composition as an extension. |
| 181 | Recognizers | Write foldl on a three-symbol list as three nested transitions. Use a vertical divider to show the prefix boundary and why the suffix starts in the resulting state. |
| 182 | Common future | Give an explicit distinguishing suffix for the parity machine. State the contrapositive of sameFuture and link it to the later prefix argument on p. 188. |
| 183 | Product automaton | Draw the four states of the parity and last-bit pair. Mark the initial pair and trace the example, specifying what “last bit” means on the empty input. |
| 184 | Language operations | Use the same four-state diagram twice, shading accepting states for intersection and union. Explain why the product has at most the product of the state counts reachable. |
| 185 | Tape update | Draw cells −1, 0 and 1 before and after the write. Place the old and new head arrows on separate rows so the location of the write is unambiguous. |
| 186 | Round trip on tape | Give a two-step run that restores the head and changes both cells. Mark how the second application of locality preserves the first write. |
| 187 | Equal counts | Show an accepted interleaving such as 1010. Explain that zero blocks followed by one blocks form a useful test family inside the larger language described by EqualCounts. |
| 188 | Finite states | Point the finiteQ assumption directly to collision on p. 204. Write out the common suffix in separate and contrast the universal correctness premise with its use on just two words. |
| 189 | Appendix guide | Add return links to the first relevant computations on pp. 18, 45 and 49. Replace the general opening about real numbers with the two precise comparison hypotheses used below. |
| 190 | Cancellation | Mark the step using comparability and the separate use of irreflexivity. Give an empty strict relation on a two-element domain as a counterexample when comparability is removed. |
| 191 | Truncation | Display the images of 0, 1, 2 and 3 under subtraction by two. Contrast the first collision with the injectivity of adding two. Label the bit-length column separately from log₂. |
| 192 | Binary intervals | Derive the forward bounds by the last power of two reached and the first one missed. Explain why the reverse implication follows from disjoint half-open intervals. |
| 193 | Zero-bit budget | Show that the zero-width test changes at n = 0, justifying hn. Add the loop pseudocode next to the recursive run and underline the most-significant-first convention. |
| 194 | Register seed | Check 29 as 8·3 + 5. Split the input into 1 and 01 to illustrate why the length of the suffix controls the shift even with a leading zero. |
| 195 | Prime predicate | Prove PrimeN equivalent to primeTest from p. 50. For positive p, every divisor d is bounded by p. Show the conversion in each direction and handle p < 2 separately. |
| 196 | Prime divisors | Explain why a nontrivial divisor is itself at least two and strictly smaller than n. Mark exampleSix as a factorization refuting the claim that every factorial plus one is prime. |
| 197 | Unbounded primes | Write the final divisibility contradiction as p dividing two consecutive integers, hence p dividing one. Add the empty finite list case to the passage from unboundedness to infinitude. |
| 198 | Weighted Pascal | Expand H(3,2) and H(3,3) side by side. Mark that the exponent of y in the partial polynomial depends on k. Connect the local c to the earlier binomial coefficients. |
| 199 | Binomial theorem | Write the explicit sum formula for poly and prove it by induction on k. Specify natural inputs and show how x = y = 1 gives the row sum once the coefficient conventions agree. |
| 200 | Fibonacci addition | Align the base cases m = 0, 1 and the induction step with a strip diagram. Mark why the two previous indices are both needed. |
| 201 | Tilings and squares | Draw the 3 + 4 split with a crossing domino. Label 15 + 6 = 21 and link forward to fibonacciCount. Distinguish the numerical check splitSeven from the general connection. |
| 202 | Index shift | Add a three-column table for n, count n and fib (n + 1) starting at zero. Put a clear section break before the unrelated label-compression example. |
| 203 | Closing a gap | Split the injectivity argument into both below, both above and opposite sides of the gap. Show the output ranges for the last case and retain both exclusion hypotheses. |
| 204 | Finite pigeonholes | Map the n + 1 input indices to n output labels explicitly. Show where natural equality of values is promoted to equality in Fin and why the zero case has no input function. |
| 205 | Word order | Show 110 with place weights in both orientations. Trace the register once on 110 and once on 011. Underline the reversed input in reverseValue. |
| 206 | Input adapter | Label the three proof steps powerSpec, sameBits and reverseValue. Show the final double reversal explicitly, then test the adapter with an asymmetric word and base two. |
| 207 | Repeated states | Place the n + 1 prefixes and n possible states in two columns. Label the shorter repeated prefix i and the longer j. Show why the strict inequality i < j is needed for the final length. |
| 208 | One-state machine | Qualify “only possible pair” by the range 0 ≤ i < j ≤ 1. Compare the empty word and one zero under the same acceptance decision to preview the explicit error bound. |
| 209 | Short error | Add a two-row table, recording which acceptance decision selects which word. Show the inequalities 2i < 2n and j + i < 2n in separate lines. Retain the quantifier reminder. |
| 210 | Reproducibility | Remove the duplicated command list in the opening paragraph. Add a sample audit line for pack and distinguish type checking, permitted axiom dependencies, kernel replay and model interpretation. |
| 211 | Index A–F | Refile titles beginning with “A” under their subject. Add entries for circuit sharing, decision procedures and event feasibility, with direct links to pp. 171, 155 and 95. |
| 212 | Index F–S | Merge duplicate memory-bank entries. Direct “Nonnegative event weights” to pp. 92 and 95 as well as the table. Add separate subentries for a left inverse, a right inverse and simultaneous inverses. |
| 213 | Index S–Z | Use the final space for a symbol finder covering ∣, %, ↔, ∃, Fin, List.Perm and foldl. Cross-link to the first worked use of each symbol and to the online declaration index. |
