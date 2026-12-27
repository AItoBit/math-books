# Discrete Mathematics with Lean 4 | Editorial review

[PDF under review](https://github.com/AItoBit/math-books/blob/3423ef3c82db3797e6fd0526381cb4e44d1a6f6c/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf) · Git blob `574a777afd9dd78177cdd8742955dd9c387756a7` · [Verso companion](https://github.com/AItoBit/math-books/blob/3423ef3c82db3797e6fd0526381cb4e44d1a6f6c/MathBooks/Discrete.lean) · Git blob `56448d7336dc27932d55c852a34f041a5040d3fd`

The numbered entries refer to the 212 physical pages in this edition. They are recommended edits. The printed explanations and Lean listings were compared with the chapter companion. This review does not certify a Lean build.

**Update after the review.** [PR #9](https://github.com/AItoBit/math-books/pull/9) replaced the Discrete Mathematics companion and kept the PDF reviewed here. The [updated proof index](https://aitobit.github.io/math-books/verification/Discrete/) lists 376 results, including 188 exercises. References below to the 13 companion declarations describe the earlier commit linked above. For the revised edition, use the page notes to compare the English hypotheses, mathematical models and formal statements.

## What to fix first

1. **Make the verification claims reproducible.** Page 212 describes 376 named results in a Lean 4.28.0 distribution. The repository's Lean 4.36.0 companion contains 13 theorem declarations, one per chapter. These are sometimes alternative statements. For example, `markedAmongFlags` checks a numerical inequality. Give every printed result a stable identifier, its exact type, a source link, the dependency versions and the outcome of an axiom check. Keep an adapted companion theorem in a separate column. A count of theorem names cannot establish correspondence.
2. **Close the gap between a model and its implementation.** On each theorem page, ask which assumptions came from the problem, which came from the representation, and what the conclusion certifies. Start with binary search, probability weights, planarity and spanning trees. Include a small example where dropping one assumption breaks the intended interpretation.
3. **Keep one continuous mathematical argument in view.** The two-page units make revision convenient. Long listings squeeze out the derivation on pages such as 83 and 205. Print the indispensable steps at normal size and put the complete program on a facing page when needed. Use the extra room on shorter exercise pages for one hint per question and a prompt to diagnose a plausible wrong solution.
4. **Build a second pass through the course.** Connect the pigeonhole argument on pp. 81–82 to pp. 188–189 and 204–209. Connect the triangle on the cover to pp. 83–86 and 200–201. Add cumulative assessments with worked marking guides that reward choosing a model, proving the general result and reading its formal type separately.

## Front matter and logic

| Page | Recommended revision |
| ---: | --- |
| 1 | Make the triangle a question for the reader. Ask why the last row sums to 64 and link the answer to pp. 85 and 200. Label 4.28.0 as the version of the printed project. |
| 2 | Expose the subject index and verification record as separate destinations, at 210 and 212. Explain the jump from C to E or use an unlettered supplement. |
| 3 | Before the first listing, show the two inputs as a pair and as successive arguments. Link directly to the file defining `pack` and give a standalone import if that project is unavailable. |
| 4 | Add a single numerical comparison of natural and integer subtraction, then of natural and rational division. These distinctions recur in §§1.7 and 7.1. |
| 5 | Pair `intro` and `constructor` with the actual changing goals from p. 3. Introduce `rintro` with a destructuring example before its first substantial use on p. 12. |
| 6 | Split the instructions by project. Supply direct links for the 4.28 archive and reader, and specify what the repository build checks. Move the bibliography to p. 212. |
| 7 | Mark the failing row with a short text label in addition to the tint. Map one concrete broken promise to the two truth values. |
| 8 | Replace the second walkthrough of `pack` with a reference to p. 3. Use the space to explain why an impossible premise makes the conditional true through elimination of False. |
| 9 | Give one hint before either answer. Ask which entry in the table changes when the arrows are reversed, then use that entry in `noConverse`. |
| 10 | Present each direction of the telescope rule on its own line. Identify the first conjunct as the only assumption used by `interlock` and relate it to `blockExposure` in Verso. |
| 11 | Turn the weak contract into a three-column state table with the two policy clauses evaluated separately. Let the student identify the violated clause. |
| 12 | Decode the nested pattern in `rintro` as two proof branches. Show where the retained proof of P appears in each branch. |
| 13 | Mark the direction of the clause equivalence that calls excluded middle. Invite a proof of the reverse implication before revealing either solution. |
| 14 | Complete the least-element illustration with natural and integer domains and the reason each gives a different answer. |
| 15 | Contrast one common witness with separate witnesses for P and Q. Use even and odd naturals to explain why two existentials alone would fail. |
| 16 | Draw the two-by-two Boolean diagonal referred to in the example. Point out that each row has a mark and neither column is full. |
| 17 | Put the two games in move order. Underline the step where the challenger can wait for m before choosing n equal to m. |
| 18 | Insert the intermediate clause “remote or logged” above the nested call to `resolve`. This lets readers verify the sign of the eliminated variable. |
| 19 | Add a failed version of the second argument where the item failing Q may differ from the item satisfying P. Ask where the use of `rule x px` would fail. |
| 20 | Write the equality for the new multiplier on its own line. Separate the existential parity conclusion from the numerical check of the multiplier 21. |
| 21 | Show why the inequality between the multipliers follows by cancelling 2. A small example of truncated subtraction explains why this belongs before `b-a`. |
| 22 | Draw the adjacent half-open intervals containing 36 through 39. Tie the choice of included endpoint to the uniqueness argument. |
| 23 | Reuse that drawing with a filled right endpoint. For the second solution, label each inequality by the corresponding hypothesis in `ordered`. |
| 24 | Write out the two implications that make up equivalence of the endpoints. Mark where each detector's exclusion clause is needed. |
| 25 | End the capstone by stating the full equivalence with an existentially quantified middle signal. Mark the use of excluded middle in the reconstruction. |

## Sets, maps and algorithms

| Page | Recommended revision |
| ---: | --- |
| 26 | Distinguish an index pair in the displayed grid from the value stored at that position. Give the type of a three-by-five matrix and read one entry. |
| 27 | Write the transition from pointwise equivalence to proposition equality and then function equality as two separate lines. Label the two extensionality principles. |
| 28 | Put the types of an element, a subset and a family of subsets beside one another before asking about inclusion of power sets. |
| 29 | Draw the two singleton domains feeding a single output. Show the empty intersection and its image explicitly so the failed equality is visible. |
| 30 | Write both witness equations with the same output y. Highlight the single invocation of injectivity that makes it possible to keep just one source. |
| 31 | Give the domain and codomain of each inverse. Show that on the shift map, subtracting three and adding it back sends 1 to 3, illustrating failure of right inversion. |
| 32 | Add the calculation g(y) = g(f(r(y))) = r(y) before `funext`. Explain which identity is read backwards. |
| 33 | Introduce the prefix with the half-open interval [0,n). Color the first two and last three entries of the five-term example to illustrate the shifted suffix. |
| 34 | Include the two explicit distributive expansions of (n+1)². Refer to the border drawing on p. 65 to connect the algebra to a picture. |
| 35 | Tabulate the first three rows of the sample enumeration. Flip their diagonal and then distinguish the finite illustration from the argument for arbitrary A. |
| 36 | Label the three conjuncts in `evens` as landing in the target, reaching every target and avoiding repetitions. Explain why all three are needed. |
| 37 | Put the row-ordered data in an actual two-by-two matrix. Show the first coordinate of the composite in expanded and collected forms on separate lines. |
| 38 | Show both products of the swap and projection as matrices. Mark the first column as a single witness to inequality and link it to the second exercise. |
| 39 | Add a short table of stream positions, quotient, remainder and source. Announce that the inverse identity in the opposite direction is proved on p. 40. |
| 40 | Write the bijection explicitly using recovery and replay together. Ask which identity supplies the preimage of an arbitrary recording. |
| 41 | List the candidate interval below each shaded row. Label the number being sought as a cut so that an endpoint remains a possible answer. |
| 42 | Show how membership in a nonempty list splits into a head equality or tail membership. Explain how the Boolean comparison in the program becomes that proposition. |
| 43 | State the concatenation result as a logical equivalence before the proof. Add a check with the key in both chunks to reinforce inclusive disjunction. |
| 44 | Display the dependency order of c, N and n. Reuse the startup-cost example with c = 9 and threshold 12 to separate a valid bound from a unique pair of witnesses. |
| 45 | Write the negation of the proposed quadratic bound before selecting n. Have the student identify why choosing n before the proposed witnesses would fail. |
| 46 | Align the search program and comparison counter branch by branch. Explain why an unsuccessful check still adds one, while examining the empty list adds zero. |
| 47 | Combine the universal bound and the attaining list in a single quantified worst-case statement. Treat the empty list explicitly in the discussion of last-position hits. |
| 48 | Show that the larger remaining candidate count is at most the ceiling of half the original count. Distinguish the return-value theorem `correct` from the separate reading of the recursion as a probe count. |
| 49 | Draw the two failed probes for cut 1. State that this exhibits a failure of this procedure. A lower bound for all comparison strategies requires a decision-tree argument such as p. 156. |

## Number systems, induction and programs

| Page | Recommended revision |
| ---: | --- |
| 50 | Rename the chapter “Divisibility, representations and reversible maps” to match the lessons. Label the time interval in the two-clock figure. |
| 51 | Substitute the two inventory witnesses into the displayed linear combination. Explain that the companion's `combineOrders` treats the special case with both coefficients equal to one. |
| 52 | Separate the zero-divisor exercise from the positive-clock interpretation. Note which hypotheses the library lemma uses and why a physical clock still requires positive size. |
| 53 | Print the list with place values 1, 2, 4 and 8 below its entries. Use a second row to show how reversing that interpretation changes 13 to 11. |
| 54 | Put an empty word beside a one-bit zero word. Use that pair to explain why the head-bit recovery statement concerns nonempty words. |
| 55 | Fill the key gap in the Euclidean argument. Show both directions of preservation of common divisors under a remainder step and name the strictly decreasing quantity. |
| 56 | Add a short justification of antisymmetry of natural divisibility, with the zero case handled separately. Then identify the two hypotheses fed to that result. |
| 57 | Tabulate the five possible times within one cycle against the positions reached. Explicitly label the theorem as a statement for this particular wheel. |
| 58 | Give the first three successful times before the quantified formula. Ask readers to identify which implication proves that none have been skipped. |
| 59 | Change the heading “Odd stride” to “Stride three in eight banks” to match `spread`. Label both addresses and bank numbers in the conflicting-pair example. |
| 60 | Set the eight residue classes for stride three beside the four classes for stride two. Explain exactly where the lane bounds convert residue equality into equality of indices. |
| 61 | Keep the distinction between reversible representation and confidentiality next to the heading. Refer back to p. 31 and identify the roles of the two functions in that theorem. |
| 62 | Give the source, intermediate and target types of both conversions. Draw the reverse order of the recovery maps and label the unused output in the second exercise. |
| 63 | Connect the first shared tick in Fig. 4 to the full family of simultaneous events. Distinguish a witness, a period and uniqueness in one period. |
| 64 | Mark two adjacent coincidences on a time axis. Add a sentence explaining why the open interval between them excludes both endpoints. |
| 65 | Annotate the two new strips with their lengths. Use separate marks for the old square, both strips and the shared corner so the formula survives monochrome printing. |
| 66 | Explain how the recursion for the odd sum agrees with `total` from p. 34. In the example, distinguish the L-shaped layers used in the proof from a concentric frame of width two. |
| 67 | Ask which of the two exercises still holds for arbitrary positive increments. Give a constant-increment counterexample to the specific two-step formula. |
| 68 | Place the three base cases in residue columns and draw the step from n back to n−3. Emphasize the lower bound 11 at the point where subtraction is used. |
| 69 | State the negated descent conclusion as existence of a counterexample and show how a least counterexample would contradict the descent assumption. |
| 70 | Draw the two unequal child trees and the reflected tree. List the two independent induction hypotheses for the fork case. |
| 71 | Give two different ordered shapes with the same number of tips. This separates preservation of a count from recovery of the entire tree. |
| 72 | Draw a trace with one column for consuming the low bit and a second for returning the power. Treat the cost of the algorithm separately from its value specification. |
| 73 | Reuse the padding lemma on p. 54 after checking that the decoders agree. Replace repeated prose with a question about padding's effect on recursion depth. |
| 74 | Add columns for counter, accumulator and invariant to the trace from (4,7). Label the counter as the termination measure and the constant sum as the output certificate. |
| 75 | Exhibit the unusable induction hypothesis for an accumulator fixed at 7. Point to the transition that instead needs a hypothesis at 10. |
| 76 | Show the stack after each instruction for 2 + (3 + 5), with a pre-existing element underneath. Label the top and the suffix when invoking each child hypothesis. |
| 77 | Mark where commutativity enters the operand-swap proof. Include a subtraction example to show why the compiler theorem alone would not justify every reordering. |

## Counting, probability and recurrences

| Page | Recommended revision |
| ---: | --- |
| 78 | Number rows and columns from zero. Trace the entry 10 in row n = 5 back to 4 and 6. |
| 79 | Print the fabric and cut grid with row and column labels. Then repeat one label to distinguish the number of ordered positions from the number of distinct pairs. |
| 80 | Give a two-row example in which the number of permitted cuts depends on the fabric. Ask why the product rule cannot be applied using either row length alone. |
| 81 | Add a sample occupancy vector of total 23, including an empty server. Illustrate how the proof either stops at the head or preserves surplus in the tail. |
| 82 | Contrast four occupancies of three with a distribution of thirteen items. Explain that the list of occupancies needs a separate construction to describe an arbitrary assignment of items. |
| 83 | Move the explanation of the additive invariant `shift` here from p. 84. Prove it before `orders` and give the longer code a separate panel at a readable scale. |
| 84 | Compare the three adjacent requests k = 0, k = n and k = n+1 in a small table. Check explicitly that the first two answers agree at n = 0. |
| 85 | Reproduce one small Pascal row and bracket the prefix through k. Show the index shift in the two prefixes that form the new one. |
| 86 | Add a second proof by choosing “in” or “out” independently for each element. Link that representation to the Boolean masks on p. 89. |
| 87 | Show an allocation with an empty middle tray, using adjacent separators. Explain why the two recursive branches count disjoint sets of words. |
| 88 | Mark that `reduced` certifies the numerical count for the smaller problem. Supply maps in both directions for removing and replacing the compulsory tile in each tray. |
| 89 | Label the two blocks of masks by their leading bit. State separately what the membership equivalence establishes and what remains to rule out repetitions. |
| 90 | Add a direct no-duplicates argument. Each fixed-prefix map is injective, the two image blocks are disjoint, and the induction begins with one empty mask. |
| 91 | Draw six jobs and four jobs in separate boxes. Use one internal pair and one crossing pair to identify the three contributions to 45. |
| 92 | Extend the local improvement argument by recording the nonnegative integer that strictly decreases. Explain why the process ends with loads differing by at most one. |
| 93 | Identify the marked and flagged events above the table. Read off both conditional fractions and invite readers to explain why their denominators differ. |
| 94 | Make the sample-space assumption explicit before counting. Show how row six and column six of the outcome grid intersect exactly once. |
| 95 | Separate the disjoint-union counting step from `disjointSum`, which is a rational identity with no events in its type. Add a finite event model to certify the first step. |
| 96 | Present the four cell weights as a two-by-two table with row and column totals. Use the die example to check each entry is nonnegative. |
| 97 | Rename the first exercise “Independence of the complement”. Conditioning on that complement requires b < 1, while the product equality still holds at b = 1. |
| 98 | Align the companion with Fig. 7 or label its second experiment. The PDF has 18 genuine flags among 117. Verso's `markedAmongFlags` uses 95 among 194 and proves just the less-than-half test. |
| 99 | Compare the changed prior with the original on a common scale. Explain the difference between substituting p = 0 or 1 in an algebraic identity and conditioning on an empty subgroup. |
| 100 | Use a table with columns for value, weight, weighted value and weighted squared deviation. Distinguish the weighted-sum lemma for arbitrary lists from expectation under normalized weights. |
| 101 | Work the two endpoint cases p = 0 and p = 1 through the variance formula. Connect zero variance to a deterministic indicator. |
| 102 | Reuse the four cells of p. 96, merge the two single-success cells and verify the resulting three weights sum to one before computing the mean. |
| 103 | Compare opposite, independent and identical fair bits side by side. Their sums have the same mean and variances 0, 1/2 and 1 respectively. |
| 104 | Mark the first tile of each strip and connect the two groups directly to the counts for lengths three and two. |
| 105 | Add the invariant that every generated width list uses only 1 and 2 and sums to n. Prove unique generation by removing the first tile. The length equality alone cannot guarantee either property. |
| 106 | Explain the offset in strict growth by displaying the first four values. Show how the two different starting lengths both yield one tiling. |
| 107 | Make the induction predicate the pair of consecutive equalities. Show the cancellation of the common term without subtracting in the naturals. |
| 108 | Turn the final observation about initial values 1 and 0 into a short existence test. Ask why the uniqueness theorem remains valid when no sequence satisfies those data. |
| 109 | Label the recurrence a comparison budget and distinguish it from measured execution. Show the number of merges times the cost of each for every level of the sixteen-item example. |
| 110 | Translate both estimates into inequalities for n = 2ʰ and spell out their threshold. Leave a separate exercise on unequal halves before asserting a result for all n. |
| 111 | Define the general coefficient rule for multiplication by a polynomial using a finite sum. Deduce the implemented linear factor and its zero-index exception. |
| 112 | Write three successive cumulative sums and take adjacent differences. Mark why the first coefficient requires no previous term. |
| 113 | Give the two occurrences of 2 different position labels. Count observations again after deduplication to expose the change from lists to sets. |
| 114 | Carry the one-entry identity through a list induction to obtain the three-event counting formula. Identify the point where repeated observations remain separate. |
| 115 | Draw the fifteen-day calendar with day 15 marked twice. Explain the simultaneous increment by two on both sides of the additive identity. |
| 116 | State the free-day formula explicitly with floors and evaluate it at 0, 14 and 15. Use the last two values to check the correction at an overlap. |
| 117 | Prove by induction that the integer coefficient `t n` is the cast of the natural count on p. 105. Display the coefficient rows shifted by zero, one and two places. |
| 118 | Illustrate the cut of a length-four strip into two halves. Four tilings avoid the cut and one crosses it. Match both cases to the two products before the induction. |

## Relations

| Page | Recommended revision |
| ---: | --- |
| 119 | Label the new arrow as a derived reachability pair and use a distinct line style. Preserve the difference between a direct transfer and a two-step connection. |
| 120 | Change the project-sharing illustration to include a person in two projects. This makes clear why transitivity is an extra hypothesis for the support lemma. |
| 121 | Give the two tiny relation matrices side by side. Ask which example loses transitivity and which loses reflexivity on the full domain. |
| 122 | Display the two supporting rows of the Boolean example in a table. Mark the projected columns and the new mixed row created by the join. |
| 123 | Reuse that table with the functional dependency reversed. Identify the row from which the recovered triple now comes and the column that must change. |
| 124 | Give a two-state example of Boolean composition. Contrast existential choice of a midpoint with counting all midpoints by ordinary matrix multiplication on p. 37. |
| 125 | Label the two intermediate vertices on a three-step journey. Show how only the witness grouping changes between the two parenthesizations. |
| 126 | Provide a checklist for reflexivity, edge inclusion, transitivity and leastness. Direct the reader to p. 127 for the concatenation proof before declaring the closure characterization complete. |
| 127 | Explain why induction on the second trip fits the final-edge constructor. Use the empty trip to explain why the barrier must permit equality. |
| 128 | Start from the shared element and draw the two arrows that yield x related to y. Identify the special label-equality case checked by `sameClass` in Verso. |
| 129 | Give three explicit labels that collapse to two after applying a second map. Ask why the reverse implication would follow if that map were injective on the original labels. |
| 130 | Plot the two incomparable jobs and shade the common upper bounds. Identify their least point (6,9), which differs from both given jobs. |
| 131 | Derive the two upper-bound obligations by substituting the proposed join into the preceding equivalence. Contrast the resulting machine with the simultaneous requirement (8,13). |
| 132 | Group rooms by floor in the diagram. Write out both three-leg journeys that show why the comparison is unchanged by replacing representatives. |
| 133 | Define component labels as the image of the ticket map. State the induced comparison and assemble all three order laws, including the use of representative independence. |

## Graphs and trees

| Page | Recommended revision |
| ---: | --- |
| 134 | Label the vertices apart from their degrees and mark both endpoints of one edge. The reader can then reproduce the incidence sum without guessing which labels count what. |
| 135 | Draw the reports around stations 7 and 8 before and after the simplification. Identify the loop removed and the single report contributing an undirected edge. |
| 136 | Clarify that the first exercise assumes a report. In the minimality proof, identify precisely where symmetry is used in the reverse-report case. |
| 137 | Write the two choices of the middle bit in separate rows. This shows why the outer vertices must agree and why three available colors would change the argument. |
| 138 | Draw a five-cycle as a triangle-free obstruction. Mark alternate vertices and close the cycle to show why absence of triangles is insufficient. |
| 139 | Put the two Boolean adjacency matrices beside the vertex swap. Highlight how interchanging both rows and columns reverses the single arrow. |
| 140 | Give all four maps their domain and codomain in the composition exercise. Add a check of one composite followed by the proposed inverse. |
| 141 | Compare `Walk.step`, which prepends an edge, with `Trip.extend` on p. 126. Show how that design choice determines where to apply the closure hypothesis. |
| 142 | State the resulting equivalence between a failed route and a separating closed set. Compare checking the parity certificate with evaluating the set defined by unreachability. |
| 143 | Draw the directed graph and label the four arrows in traversal order. Under it, list the distinct edge and vertex requirements using the same route. |
| 144 | Isolate the necessary numerical condition that the number of edges plus one equal the number of vertices for a route to pass both permutation tests. |
| 145 | Draw the three weighted arrows and put the potential next to each vertex. Write the two inequalities that combine in the induction step before appealing to arithmetic automation. |
| 146 | Print a two-column proof of optimality. The constructed route gives attainability and the potential supplies a bound for every competitor. Explain why checking the shortcut is essential. |
| 147 | Keep “for the two moves” in the theorem title. Add a drawing of each move, count the outside face, and explain which connected drawings would need a separate reduction argument. |
| 148 | Show both face-length bounds as independent hypotheses. Include a short argument for the stronger bound in a simple bipartite drawing with no bridges, and identify what the count type alone cannot express. |
| 149 | Reuse the two-step obstruction from p. 137. Explain how Boolean colors and a bipartition describe the same constraint before starting the scheduling application. |
| 150 | Show the periodic coloring on jobs 0 through 6. Explain how any one-slot coloring could also be regarded as a Boolean coloring, completing the lower-bound argument. |
| 151 | Write out the six endpoint occurrences in the example and tally the roster. Explain the different conventions for loops here and for simple graphs on p. 135. |
| 152 | Add a failure case with one nonisolated vertex repeated on the roster. Ask why repeating an isolated vertex leaves the sum unchanged. |
| 153 | List the four three-bit extensions of 0 and the two extensions each of 10 and 11. Show why every word belongs to exactly one group. |
| 154 | Explain why two different simple paths to the root would create a cycle. Distinguish that graph argument from the induction over the three tree constructors. |
| 155 | Count the vertices of the uneven tree on p. 154 by type. Check both edge identities on it before asking for the induction proof. |
| 156 | Add the explicit injectivity requirement mapping cases to verdict leaves. Return to the cut-finding problem on p. 49 and show why four leaves cannot distinguish five possibilities. |
| 157 | Place the bounds 16 < 20 ≤ 32 beside depths four and five. Distinguish the capacity of a complete tree from the availability of useful questions in a given interview. |
| 158 | Use one labeled tree for all three traversal orders and its reflection. Number visits in the drawing to explain why reversing postorder moves the root to the front. |
| 159 | Provide two different trees with the same inorder list. Explain why the equality of trees after a double reflection needs structural induction. |
| 160 | Label `reaches` as a theorem about parent pointers. Its type contains no graph edges. Supply an adjacency hypothesis and a separate lemma converting each `Climbs` witness to a graph walk. |
| 161 | Extend the two-cycle argument to any directed parent cycle by chaining strict decreases. Explain independently why the finite undirected selection is connected and has one fewer edge than vertices. |
| 162 | Show the three possible omitted edges and total costs in a table. Mark the finite choice type so that readers can see exactly which networks the optimization covers. |
| 163 | For costs 3, 7 and 7, give both optimal edge sets and distinguish equality of cost from uniqueness of the chosen tree. Ask which strict inequality fails. |
| 164 | Specify “full binary code tree” above the equality. Relate a leaf's counted slots to the actual set of extensions. An unused branch in a general prefix code can leave spare capacity. |
| 165 | Compare budgets one, two and three on Fig. 11. State the fractional equality only after restoring the height hypothesis and distinguish truncating a traversal from omitting a codeword. |

## Boolean algebra and computation

| Page | Recommended revision |
| ---: | --- |
| 166 | Write the decoding rule for the carry and low bit alongside the table. Use the last row to demonstrate the place value of the carry. |
| 167 | Explicitly compare a Boolean equality detector with the proposition that the detector returns true. Relate each of the four supplied equalities to one branch of `funext`. |
| 168 | Arrange the four unary functions by their two output bits. Make the change from four unary functions to sixteen binary functions a short counting exercise. |
| 169 | Expand exclusive OR once by its two minterms and once by the selector. Label the branch taken for a false selector to avoid reversing the arguments. |
| 170 | Pick one row such as 10 and evaluate all four minterms there. Then show how agreement of both restrictions makes the selector redundant for every remaining input. |
| 171 | Draw the shared wire feeding both middle NAND gates. Separate the three verified gate identities from the additional induction needed to synthesize every positive-arity Boolean function. |
| 172 | Match each of the four input pairs to the half-adder outputs on p. 166. Ask which part of the proof establishes value preservation and which establishes the low-bit formula. |
| 173 | Include a three-input Karnaugh map with columns in Gray order. Outline the two groups that each cover one of the two cells of the consensus term. |
| 174 | Put the rows with fixed y = 1 and z = 0 side by side. Specify that these witnesses show dependence on x and give no gate-count minimum. |
| 175 | Draw the two stages computing 3 + 1 and the carry between them. Explain that `ripple` returns the complete numerical value including overflow. |
| 176 | Display the induction hypothesis with arbitrary carry. Specialize it once to the computed high bit and use the local identity to reorganize the two doubled tail terms. |
| 177 | Add the previous state above each input in Fig. 13. This makes the initial zero and the later unchanged middle bit visible in the same trace. |
| 178 | Draw the derivation tree for the nested example and give a separate tree for concatenation. Label the witnesses used to certify even length at each node. |
| 179 | Add the two-character word with a closing parenthesis first. Ask for the stronger prefix-balance invariant that excludes this even-length word. |
| 180 | Run the undo operation on the printed output 0101 and recover the original input one bit at a time. Mark the state that changes in the induction hypothesis. |
| 181 | Relate `oneOutputPerBit` in Verso to the first exercise. Explain why equal input and output lengths alone leave the reconstruction question unresolved. |
| 182 | Draw both states and transitions of the toggle machine. Label the split in 1011 and check that resuming from the intermediate state gives the same final verdict. |
| 183 | Give the contrapositive of indistinguishability as a displayed implication and link it to the separating suffix on p. 188. |
| 184 | Track both coordinates after every bit of 1101. Indicate the initial convention for the last-bit test when the input is empty. |
| 185 | Label transition and acceptance as separate components. Show the four pair states of the preceding example and circle the accepting states for each of the two rules. |
| 186 | Retitle the result “Locality of a tape update”. Draw three cells before and after crossing zero. Name the control state and transition table as additional data for a complete machine. |
| 187 | Trace the positions and cell contents in separate rows. Include writes that change both cells to show how the head can return without restoring the tape. |
| 188 | Distinguish the language of all equal-count words from the special block words used in this proof. Include 0101 as a member outside the block family. |
| 189 | Call `finiteQ` a collision hypothesis and direct readers to pp. 204–205 for its proof on finite indexed states. Display the quantifier order allowing the separating suffix to depend on the pair. |

## Reference material and extensions

| Page | Recommended revision |
| ---: | --- |
| 190 | Add reverse links from each appendix to a worked use, such as comparison bounds on p. 110 and word conversion on p. 206. |
| 191 | Name only the order properties actually used. Give a two-point relation with no comparisons to show why strict preservation alone does not force injectivity. |
| 192 | Compare truncated subtraction on 0 and 1 with subtraction on inputs at least 2. State the restricted domain on which the operation can be cancelled. |
| 193 | Prove the two basic power bounds or explicitly label them as library prerequisites. Explain the transition at 1,024 using the same half-open interval convention as p. 22. |
| 194 | Relate highest occupied position to word length by adding one. Treat all-zero words separately so a chosen representation of zero is not inferred from a positive-input theorem. |
| 195 | Place the promised loop pseudocode next to the recursive definition. Use different bit orders on an asymmetric word to motivate the later adapter proof. |
| 196 | Give a concrete concatenation with a suffix beginning in zero. Show why shifting uses the suffix length even when its numerical value has fewer significant bits. |
| 197 | Include E.4 explicitly in the opening roadmap. Label the two meeting arrows in Fig. E by input indices so the example remains readable without color. |
| 198 | Supply the equivalence between the bounded divisor predicate on p. 55 and `PrimeN`, including why the positive-number hypothesis supplies the bound. |
| 199 | Display the contradiction in three steps, from being a divisor of both successive numbers through dividing one to violating primality. Close with the finite-list argument, including the empty list. |
| 200 | Expand H(2,1) and H(2,2) side by side to explain the two indices. Identify which exponent changes on extending a prefix. |
| 201 | Reuse the zero-coefficient lemma on p. 86, first identifying the two coefficient definitions. State that the displayed formal result uses natural x and y. |
| 202 | Give the induction identifying the strip count of length n with F(n+1). Relate the change of index to p. 118 and verify the split with one empty piece. |
| 203 | Draw the growing Fibonacci rectangle for two successive stages. Label the square just added and the side length changed by the recurrence. |
| 204 | Put the label compression into an old-to-new table with the deleted position crossed out. Distinguish removal of a state label from deletion of the first input index. |
| 205 | Break the long proof before the induction call. Give the reduced function its own formula and show why both shifted indices stay within bounds before lifting the collision. |
| 206 | Replace the lone `open Discrete` panel with the necessary imports and namespace guide. Explain why opening a namespace alone does not load the three definitions. |
| 207 | Write the equality chain from `power` to the register value in the order the lemmas are invoked. Track both reversals and mark where they cancel. |
| 208 | Specify the target language in the title. A finite recognizer can classify other languages exactly. State explicitly that a provided initial state excludes n = 0. |
| 209 | Display both candidate words and their lengths. Use i < j ≤ n to show 2i < 2n and i+j ≤ 2n−1, then identify the case split on the common verdict. |
| 210 | Merge the duplicate entries for binary search and group topic headings by noun. Add secondary page references for extensionality on p. 27 and for the handshaking proof on p. 152. |
| 211 | Index left inverses first at p. 31 and then at p. 61. Replace “Minimization of Circuits” with “Circuit simplification” and point the short-input bound to the proof on p. 209. |
| 212 | Replace “uploaded eighth edition” with a conventional bibliography. Link the coverage file, source archive, exact toolchain, build log and axiom report to a specific revision. Keep a separate status column for the 13 companion results. |

## What each companion theorem covers

The lesson pages from 8 through 209 contain 376 printed theorem headers across 94 two-page units. The introductory `pack` listing on p. 3 repeats the one on p. 8 and is excluded. The comparison below concerns the mathematical statements and definitions visible in the reviewed files. Formal equivalences between different implementations would need separate proofs.

| Companion declaration | Closest PDF result | Scope of correspondence |
| --- | --- | --- |
| [`blockExposure`](https://github.com/AItoBit/math-books/blob/3423ef3c82db3797e6fd0526381cb4e44d1a6f6c/MathBooks/Discrete.lean#L39) | p. 10, `interlock` | Same fault implication. The companion packs the policy into a biconditional and the PDF uses a conjunction of the two directions. |
| [`recoverInputs`](https://github.com/AItoBit/math-books/blob/3423ef3c82db3797e6fd0526381cb4e44d1a6f6c/MathBooks/Discrete.lean#L61) | p. 31, `recover` | Same left-inverse argument with implicit inputs in the companion. |
| [`searchSpec`](https://github.com/AItoBit/math-books/blob/3423ef3c82db3797e6fd0526381cb4e44d1a6f6c/MathBooks/Discrete.lean#L84) | p. 42, `scanSpec` | Both characterize list membership. The two programs use Boolean disjunction and a conditional respectively. |
| [`combineOrders`](https://github.com/AItoBit/math-books/blob/3423ef3c82db3797e6fd0526381cb4e44d1a6f6c/MathBooks/Discrete.lean#L106) | p. 51, `combine` | The companion fixes both natural coefficients to one. The PDF permits any two natural coefficients. |
| [`squareTiles`](https://github.com/AItoBit/math-books/blob/3423ef3c82db3797e6fd0526381cb4e44d1a6f6c/MathBooks/Discrete.lean#L131) | p. 66, `square` | Same square identity. Relating the two sum functions requires associativity in the successor equation. |
| [`catalogueSize`](https://github.com/AItoBit/math-books/blob/3423ef3c82db3797e6fd0526381cb4e44d1a6f6c/MathBooks/Discrete.lean#L158) | p. 79, `gridSize` | The companion generalizes the element types and uses `flatMap`. The PDF defines the grid recursively on lists of naturals. |
| [`markedAmongFlags`](https://github.com/AItoBit/math-books/blob/3423ef3c82db3797e6fd0526381cb4e44d1a6f6c/MathBooks/Discrete.lean#L181) | p. 98, `sorter` and `bayes` | A different numerical instance. The comparison with one half cannot certify either the printed fraction or the general conditioning law. |
| [`extendStrip`](https://github.com/AItoBit/math-books/blob/3423ef3c82db3797e6fd0526381cb4e44d1a6f6c/MathBooks/Discrete.lean#L205) | pp. 105–106, `size` and `grows` | The companion proves weak monotonicity from index zero. The printed results concern generator size and strict growth from index one. |
| [`sameClass`](https://github.com/AItoBit/math-books/blob/3423ef3c82db3797e6fd0526381cb4e44d1a6f6c/MathBooks/Discrete.lean#L229) | p. 128, `overlap` | One implication for an equivalence induced by labels. The PDF treats both directions for every equivalence relation. |
| [`noTriangle`](https://github.com/AItoBit/math-books/blob/3423ef3c82db3797e6fd0526381cb4e44d1a6f6c/MathBooks/Discrete.lean#L254) | p. 138, `triangle` | Equivalent obstruction phrased with the side assignment supplied first. The PDF quantifies over possible assignments after supplying three edges. |
| [`mirrorTwice`](https://github.com/AItoBit/math-books/blob/3423ef3c82db3797e6fd0526381cb4e44d1a6f6c/MathBooks/Discrete.lean#L287) | p. 159, `twice` | Same involution on separately defined labeled trees. The reader needs the constructors in the appropriate namespace. |
| [`xorCircuit`](https://github.com/AItoBit/math-books/blob/3423ef3c82db3797e6fd0526381cb4e44d1a6f6c/MathBooks/Discrete.lean#L313) | p. 172, `lowXor` | Four NAND gates compute Boolean inequality, expressed as exclusive OR in the PDF. The separate carry equation still needs its own proof. |
| [`oneOutputPerBit`](https://github.com/AItoBit/math-books/blob/3423ef3c82db3797e6fd0526381cb4e44d1a6f6c/MathBooks/Discrete.lean#L337) | p. 181, `lengthLaw` | The length property corresponds to Exercise 13.2.1. The reconstruction theorem on p. 180 is a distinct obligation. |
