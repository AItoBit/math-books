# Discrete Mathematics with Lean 4

## Editorial audit of the second edition

[Reviewed PDF at fd23d63](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf) · [Lean source at the same revision](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/MathBooks/Discrete.lean) · [Page records](edition-2-pages.json) · [Earlier review](README.md)

**All 213 physical pages, including the cover and index, refer to the December 2026 second edition.** The previous 212-page review describes an earlier layout. The present book has 15 chapters, 94 lessons, 188 solved exercises and 395 indexed Lean declarations. The revision already supplies a first-proof walk-through, hints, worked solutions, 34 numbered illustrations and tables, and workshops on topics including duplicate-free enumeration and component order. Retain those improvements.

The richest parts of this book let readers carry the same idea from one chapter to another. The distinction between local and uniform witnesses on pp. 12–14 becomes the key to understanding why each finite machine can have a different counterexample on p. 209. Bring that question forward at the start of the course. Use this same pattern for every longer strand, with a precise promise, a worked example, an unexpected failure and a theorem that explains it.

## First corrections before the next release

1. **Restore the four covered captions.** The bottom nodes in Figures 5.2, 10.2, 11.2 and E.4 on pp. 61, 136, 154 and 202 enter the caption area. The drawing height follows the row count of a table, even when the illustration requires a different height. In [the drawing routine](../../tools/discrete_diagrams.py) and [the page layout](../../tools/print_discrete.py), use one shared height calculation for the PDF, SVG view box and caption position. Allow at least 100, 80, 80 and 80 points respectively at the current scale. In Figure 5.2 the increments run across rows. The tree in Figure 11.2 has depth two. Its current caption jumps to depth four. Keep the workshop heading on p. 94 with the first theorem on p. 95.
2. **Make the hints agree with the proofs.** In 2.1.2 on p. 24, choosing the subset S proves the forward direction. In 9.4.1 on p. 126 the constructor appends a final edge. Induct on the second trip. In 10.4.2 on pp. 140–141 the suggested set of vertices reachable from x and the solution’s set of vertices unable to reach y both work. Explain why each is closed and when they differ.
3. **Make quantifiers and boundary cases visible.** On p. 93, zero conditioning mass can occur even when the event contains outcomes. On p. 94, independence from the complement is valid even when conditioning on it would be undefined. On p. 95, equality at the feasible endpoints is allowed. On p. 186, distinct lengths require distinct states within the family of all-zero prefixes. For example, 01 and the empty word have the same count balance. No suffix can distinguish them by equality of the final counts.
4. **Give the reader a reliable way back.** The exercise and solution links are grouped by lesson. For exact navigation create a distinct destination using each full exercise identifier, retain the link to the lesson as a separate choice and test the return direction. The subject index should lead to the first definition as well as a worked use. Bijection is defined on p. 27, applied on p. 80 and demonstrated with inverse constructions on pp. 82–84.

## Three model revisions

### Page 76 · Why the second invariant works

Choose an ordered list of j different people from m candidates, then suggest one candidate for an extra role. There are mP(m,j) choices. A fresh candidate yields an ordered list of length j + 1. Removing its last member recovers the original list and the suggestion. A repeated candidate amounts to selecting one of the j occupied positions. Consequently

$$
P(m,j+1)+jP(m,j)=mP(m,j).
$$

If j exceeds m there are no original lists, so both counts vanish. This form avoids subtraction on natural numbers. Using Pascal’s rule, multiply the two terms for C(m+1,j+1) by (j+1)!. Apply the inductive ordering formula to get P(m,j+1) + (j+1)P(m,j). The displayed identity simplifies this to (m+1)P(m,j), exactly the count obtained by filling the first role and ordering the remaining j choices.

### Pages 92–97 · What a detector can tell us

Start with 10,000 objects, 100 marked and 9,900 unmarked. There are 90 genuine flags and 495 other flags. The flag rate among marked objects is 90/100. The marked share among flagged objects is 90/585 = 2/13. The population of 2,000 on p. 96 divides every count by five, so the latter fraction becomes 18/117 without changing its value. Ask the reader to name the denominator before each calculation.

Now compare a batch with no flags and one with five false flags only. The first yields no conditional share. The second yields a share of zero. For general marginal probabilities a and b, the joint mass j must satisfy

$$
\max(0,a+b-1)\le j\le\min(a,b).
$$

These bounds express the nonnegativity of the four cells. A rational identity may continue to hold outside this range. Require a valid table and positive conditioning mass when interpreting the ratio as a probability. Connect the list counts on p. 92 to the table by counting the joint hits and identifying the conditioned set of positions.

### Pages 158–160 · What completes the tree certificate

Suppose a nonempty finite undirected graph has a designated root. For each nonroot vertex select one adjacent parent of strictly smaller natural rank. Ignore the root’s stored pointer. Following parents must end at the root, since otherwise the ranks would descend indefinitely. The selected undirected edges therefore connect every vertex to the root.

Could a simple cycle survive? Choose a vertex on that cycle with maximum rank. Each of its two cycle neighbors has smaller rank, since each selected edge has endpoints of unequal rank. Neither lower neighbor could have selected the higher vertex as its parent. The maximum would have had to select both edges, contradicting the single parent choice. The selected graph is connected, acyclic and spans the original vertices. This argument supplies a proposed extension to the existing chain and two-cycle results. Its full statement would need a separate Lean declaration.

## Building a more complete undergraduate course

| Strand | Where to build | Next mathematical step | What a reader should be able to do |
|---|---|---|---|
| Proof and sets | Chapters 1–2 and 9 | State and prove the correspondence between equivalence relations and partitions, including the empty domain. | Construct both maps, prove the round trips and test an attempted partition containing an empty block. |
| Algorithms | Chapters 3, 5 and 8 | Relate a measured comparison count to a concrete merge procedure on sorted lists. Extend the power-of-two budget to uneven splits. | Prove sortedness, preservation of entries, termination and an upper bound under one stated cost model. |
| Enumeration | Chapters 6 and 8 | Derive the binomial count of fixed-weight masks by a disjoint first-bit split. Develop the three-test inclusion–exclusion identity for lists before generalizing. | Prove coverage, absence of duplicates and agreement with the numerical recurrence. |
| Probability | Chapter 7 | Derive a partition law for weighted finite outcomes and Bayes’ rule from that partition. | Explain the sample space, validate the weights, exclude a zero denominator and compute a posterior under two different priors. |
| Graphs and trees | Chapters 10–11 | Prove the odd-cycle characterization of bipartiteness, the parent certificate above and the tree exchange lemma. Make the geometric assumption behind a plane face split explicit. | Supply a constructive coloring or an obstruction and check an actual spanning tree against a host graph. |
| Circuits and machines | Chapters 12–13 and E.6 | Prove functional completeness by induction on arity and the balanced-parenthesis prefix characterization in both directions. | Translate between a formula, a circuit, a grammar and a predicate while naming the property established by each proof. |

Give each strand a mixed assessment with three independent tasks. The student should choose a representation, prove a claim and find a counterexample after weakening a hypothesis. Keep the hint, the complete English solution and the checked Lean statement separately accessible. Give partial credit for selecting the correct model even if an algebraic simplification is unfinished. Ask a reader who has seen only the stated prerequisites to try the first assessment before describing the course as self-contained.

## Evidence and limits

- The reviewed PDF has Git blob `771955aab95d16ace967acc860040253db75b9e9` and SHA-256 `8706c3a27fa40698078ed16b88c02941e0e7da72391edd7e1d6df4ade5026ea1`.
- All 395 fully qualified declarations in the [edition map](../../Year%201/Semester%201/discrete/edition.json) occur in the reviewed Lean source. For each declaration, the theorem block matched the monospaced text on its mapped PDF page after removing whitespace. The extra printed occurrence of `pack` on p. 4 previews the declaration on p. 6. This comparison checks the printed text independently of compilation.
- The [reviewed source](../../MathBooks/Discrete.lean) was compiled as a standalone module using Lean 4.36.0 and Std. A separate import ran `#print axioms` on all 395 qualified names. Of these, 160 use no axioms, 47 use only `propext`, four use only `Quot.sound`, 115 use both and 69 also use `Classical.choice`. No other axiom appeared. The repository’s [standalone checker](../../tools/check_discrete.py) also provides the full project build and kernel replay procedure.
- All 188 numbered prompts have matching numbered solutions and there are 188 hints. The worked solution begins on the question page in 102 cases and on the next page in 86. All 1,180 internal PDF link destinations resolve to pages within the book. When the target is required to be the matching numbered item, 40 of the 376 question and solution annotations land on a different physical page. For example, 1.1.2 on p. 6 leads to the first solution on that page, while its own answer starts on p. 7. The 149 subject-index links agree with their displayed page numbers. The 429 external annotations include repeated footer links. These counts do not test network availability.
- Each physical page received a textual review. The visual pass included the nine custom diagrams, their captions and representative layouts. The notes below are proposed changes to the pinned edition. A page may need several revisions or just a small improvement. The mathematical additions in this audit are outside the 395 existing declarations.

<details>
<summary>Exercise navigation across page breaks · 32 links to answers and 8 links back to questions</summary>

The current destination is the start of the corresponding lesson’s answer or question group. The final column gives the physical page needed for an individual link.

| Clicked item | Source page | Current target | Target for this item |
|---|---:|---:|---:|
| Exercise 1.1.2 | 6 | 6 | 7 |
| Exercise 1.7.2 | 17 | 17 | 18 |
| Exercise 1.R.2 | 21 | 21 | 22 |
| Exercise 2.1.2 | 24 | 24 | 25 |
| Exercise 2.2.2 | 26 | 26 | 27 |
| Exercise 2.3.2 | 28 | 28 | 29 |
| Exercise 2.4.2 | 30 | 30 | 31 |
| Exercise 2.5.2 | 32 | 32 | 33 |
| Exercise 2.6.2 | 34 | 34 | 35 |
| Exercise 3.1.2 | 39 | 39 | 40 |
| Exercise 3.2.2 | 41 | 41 | 42 |
| Exercise 4.2.2 | 49 | 49 | 50 |
| Exercise 4.5.2 | 54 | 54 | 55 |
| Solution 4.R.2 | 58 | 57 | 58 |
| Exercise 5.5.2 | 67 | 67 | 68 |
| Solution 5.R.2 | 70 | 69 | 70 |
| Solution 6.2.2 | 74 | 73 | 74 |
| Solution 6.3.2 | 77 | 76 | 77 |
| Exercise 6.6.2 | 85 | 85 | 86 |
| Exercise 6.R.2 | 88 | 88 | 89 |
| Exercise 7.3.2 | 96 | 96 | 97 |
| Solution 7.4.2 | 99 | 98 | 99 |
| Exercise 7.R.2 | 100 | 100 | 101 |
| Exercise 8.1.2 | 103 | 103 | 104 |
| Exercise 8.6.2 | 115 | 115 | 116 |
| Exercise 9.4.2 | 126 | 126 | 127 |
| Exercise 10.5.2 | 142 | 142 | 143 |
| Exercise 10.6.2 | 144 | 144 | 145 |
| Exercise 10.7.2 | 146 | 146 | 147 |
| Exercise 10.8.2 | 148 | 148 | 149 |
| Solution 11.3.2 | 158 | 157 | 158 |
| Exercise 11.5.2 | 162 | 162 | 163 |
| Exercise 11.R.2 | 164 | 164 | 165 |
| Solution 12.2.2 | 169 | 168 | 169 |
| Exercise 12.R.2 | 175 | 175 | 176 |
| Exercise 13.1.2 | 178 | 178 | 179 |
| Exercise 13.2.2 | 180 | 180 | 181 |
| Solution 13.5.2 | 186 | 185 | 186 |
| Exercise B.2 | 192 | 192 | 193 |
| Exercise E.6.2 | 208 | 208 | 209 |

</details>

## Page register

The numbers are physical PDF pages. “Trim” identifies material to remove, shorten, relocate or replace. Apply linked edits together, especially where a hint, solution or diagram crosses a page boundary.



### Opening pages

| Page | Topic | Add | Trim | Revise |
|---:|---|---|---|---|
| 1 | Pascal’s triangle | Print row labels 0 to 7, with totals 1, 2, 4 and 8 beside the first four. | Trim the subtitle if the diagram needs a key. | Point the doubling question to the row-sum proof on p. 79 as well as §6.4. |
| 2 | Course map | Give the executable proof on p. 4 its own link. | Drop 00 from the guide so it reads as orientation. | Identify Chapters 14 and 15 as A to C and E.1 to E.6, matching the routes. |
| 3 | Reading Lean | Show a Boolean test and the proposition that the result equals true. | Move the ticket story beside pack on p. 4. | Typeset decide and omega in lowercase as Lean commands. Give rintro a one-line example. |
| 4 | First run and routes | Print the archive address for paper readers and the expected build result. | Cut the repeated instruction to open the project. | Display the two implications immediately after constructor. Mark which direction takes a pair as input. |

### Logic and proofs

| Page | Topic | Add | Trim | Revise |
|---:|---|---|---|---|
| 5 | Truth table | Give one concrete false promise and one promise with a false premise. | Merge the two opening invitations to test a promise. | Distinguish evaluating a fixed Boolean row from invoking excluded middle for an arbitrary proposition. |
| 6 | A pair of assumptions | Cross-reference the earlier execution trace for pack. | Omit the second full listing if space would keep both solutions together. | Show how assuming 8 less than 3 yields False and how False yields the requested equality. |
| 7 | Exposure policy | Label h.1 as necessity and h.2 as sufficiency directly under Policy. | Move the detached converse solution back beside 1.1.2. | Name E, S and T before changing from shutter and motor language to symbols. |
| 8 | Diagnosing the motor | Tabulate exposure, shutter and stability for idle and weakContract. | Trim the second hint so students still choose a counterexample. | Underline the single clause used in diagnose and explain why necessity alone permits an idle sensor. |
| 9 | Distributivity | Trace the branch containing p and r from left to right and back. | Cut the preview that repeats the proof of distribution. | Explain how rintro opens a pair and branches on the disjunction in one step. |
| 10 | Classical case split | Give x = 3 as the natural-number counterexample to the universal bound. | Delete the repeated final sentence about domain information. | Mark the forward arrow of clause as classical and describe the constructive reverse arrow separately. |
| 11 | Existential evidence | Display the three checks for 13 individually, including both strict bounds. | Shorten the explanation of guessing the answer. | Separate finding a candidate by arithmetic from checking the certificate with decide. |
| 12 | Rows and columns | Show two predicates with separate witnesses but no common one, such as x = 0 and x = 1. | Trim the diagonal description already visible in Figure 1.5. | Label rows as requests and columns as possible replies. Explain which choice may depend on the other. |
| 13 | Uniform witnesses | Identify table labels 0 and 1 with false and true. | Cut the last repetition about a late choice of row. | Expand the contradiction into false = y = true and identify which equality is reversed. |
| 14 | Resolution | Display the two clauses of resolution and circle the complementary literals. | Remove the generic sentence on reusable intermediate claims. | Distinguish writing a witness depending on x from asserting a separately defined choice function. |
| 15 | Logging | Insert the intermediate clause R or G between the two resolution steps. | Shorten the final assurance that all cases are covered. | Rename the example to ask whether a log is guaranteed and explain why the double G collapses. |
| 16 | Implication and parity | Give the assignment P true and Q, R false to test the sign change in the takeaway. | Move the odd-sum witness to the proof on p. 17. | Pair the verbal definitions with EvenN and OddN before discussing arithmetic automation. |
| 17 | An odd pair | Ask which part of pairExample certifies the actual multiplier 21. | Shorten the numerical restatement of the sum. | Explain that the theorem supplies existence and the final equality checks this particular witness separately. |
| 18 | Truncated subtraction | Illustrate cancellation with m = 4 and n = 6, giving halves 2 and 5. | Trim the general advice on clarity in the takeaway. | Derive 2a ≤ 2b explicitly before taking b − a. Explain the filled and hollow dots in the caption. |
| 19 | The lower half | Supply the division lemma or prove existence by alternating the remainder between zero and one. | Drop the repeated claim that the witness for 37 is unique. | Write both chains that exclude j below and above k before displaying omega. |
| 20 | Boundaries and signals | Mark the strict link in the chain that fails when n = m = 2 allows both witnesses. | Remove the second verbal definition of opposite truth values. | Rename the capstone to reflect two adjacent reports and identify the middle signal as hidden. |
| 21 | The detector triangle | Add the symmetric configuration with only the middle signal absent. | Move the answer to 1.R.1 beside the other solution on p. 22. | Label the two projections of One as presence and exclusion before using them in opposite directions. |
| 22 | Recovering a hidden signal | Display the equivalence between equal endpoint truth values and existence of a suitable B. | Cut the vague closing phrase about a small example. | Explain why constructing a disjunction for each detector requires deciding A in this proof. |

### Sets, functions and matrices

| Page | Topic | Add | Trim | Revise |
|---:|---|---|---|---|
| 23 | Sets as predicates | Draw the three type levels for 1, its singleton and the power set. | Condense the two introductions to membership predicates. | Name the distinct jobs of propext and funext alongside the exact equivalence each consumes. |
| 24 | Inclusions | Write S ⊆ T and Power(S) ⊆ Power(T) one above the other. | Remove the word “reverse” in the hint to 2.1.2. | In the printed order, choosing S itself proves the forward implication. Use transitivity for the reverse. |
| 25 | Preimages | Write both membership tests after expansion, with the same argument f(x) highlighted. | Trim the claim that this explains the entire difference between the operations. | Separate the image and preimage definitions by types, A to B for f and subsets of B to subsets of A for preimage. |
| 26 | Images and collisions | Draw the two Boolean inputs feeding one output and label the two singleton images. | Shorten the first hint before it reveals how to reuse the witness. | State injectivity by name next to the hypothesis in 2.2.2 and connect it to the collision above. |
| 27 | Two inverse laws | Compute the reverse shift at zero, where subtracting one and adding one returns one. | Trim the positive rows of Figure 2.3 to make room. | Label the identity domains on the two composite equations and show the direction of each map. |
| 28 | Recovering an input | Write the complete equality chain from x to y and mark the use of congrArg. | Cut the obvious sentence about a preimage belonging to the domain. | Explain how shifting by three generalizes the previous shift by one. List all three missing outputs. |
| 29 | First induction | Show total(a,0), total(a,1) and total(a,2) after expansion. | Combine the two overlapping summaries of induction. | Use the index condition 0 ≤ i < n throughout so that n = 0 never suggests including a(0). |
| 30 | Split sums | Mark the split after six in the worked list and check 8 + 42 = 50. | Trim the repeated list of eligible indices. | Show the shifted index m + n in both successor expressions before regrouping. |
| 31 | Cantor’s diagonal | Add a two-row membership table with the flipped diagonal shaded. | Remove the suggestion that arbitrary set membership is decidable. | Define D(x) as the negation of F(x)(x). Show how a putative row for D yields each direction of the contradiction. |
| 32 | Power sets and even numbers | Define the remainder symbol % and show the test on 6 and 7. | Move the final comparison with Cantor to the chapter summary. | Identify the exact codomain of the doubling map before asking for a bijection. |
| 33 | Matrix action | Show a matrix N with entries e, f, g and h before expanding M after N. | Trim the repeated description of the first row. | Label the column as the input state and the row as the output state in the counting interpretation. |
| 34 | Matrix composition | Draw the intermediate column (5,3) between the two updates. | Remove the hint that chooses the distinguishing vector for the student. | Show both product matrices in 2.6.1 so the direct entry check in Lean follows the calculation. |
| 35 | Two streams | Give the two product types for weaving and separating, with arrows for each direction. | Cut the prose list of even and odd positions duplicated in the table. | Use source labels L and R so that A continues to denote the common reading type. |
| 36 | Recovery | Write the two remainders for 18 and 19 beside the common quotient 9. | Shorten the hint for 2.R.1 to a reference to left inverses. | Mark the transition from coordinate equality to function equality and then to equality of pairs. |
| 37 | Replay | Write n = 2(n / 2) + n % 2, then substitute each possible remainder. | Trim the last restatement about consistent decoding. | Summarize recovery as injectivity and replay as surjectivity, then state the promised bijection explicitly. |

### Algorithms and growth

| Page | Topic | Add | Trim | Revise |
|---:|---|---|---|---|
| 38 | Search contract | Show the two branches for a nonempty list side by side, with the smaller input underlined. | Combine the repeated termination arguments. | Distinguish a Boolean result from the proposition of list membership in the statement of correctness. |
| 39 | Repeated keys | Record two and four key comparisons beside the two answers for use on p. 42. | Drop the repeated definition of concatenation already given on p. 3. | Show why negating the success condition forces false by exhausting the Boolean values. |
| 40 | Eventual bounds | Display the quantifiers for Bound and mark where the choice of n occurs. | Collapse the two warnings about choosing a multiplier that varies with n. | Name the composed witnesses as ab and max(M,N) before checking the chain. |
| 41 | Thresholds | Compare constant 9, for which the earliest threshold is 12. | Cut the explicit multiplier from the addition hint. | Explain why checking 23 rules out every smaller threshold for constant 8. |
| 42 | Cost model | Write a recurrence for the count next to the recursion for scan. | Remove the second definition of the cost unit. | Identify the exact branch where a successful comparison avoids the recursive cost. |
| 43 | Worst case | State the maximum as a single quantified conclusion combining the upper bound and the witness. | Shorten the hint that already specifies a constant list. | Separate the necessary condition for a miss from the sufficient condition for attaining the maximum. |
| 44 | Binary search | Trace a singleton interval through one extra round. | Cut the second verbal description of the reply sequence shown in the table. | Write 2^(k − 1) with parentheses. Keep the candidate count and width in separate columns. |
| 45 | Probe budget | Derive the two new widths from m = floor((l + r)/2) and the old width bound. | Shorten the repeated trace of Figure 3.R. | Mark the induction step as k + 1 rounds decreasing to k and explain why both endpoints are generalized. |
| 46 | Insufficient rounds | Show that cuts 0 and 1 return identical replies to the two probes. | Drop the repetition of the numerical range after the ten-probe solution. | Distinguish the explicit failing input for seek from a lower bound for all possible strategies. |

### Number theory and cryptography

| Page | Topic | Add | Trim | Revise |
|---:|---|---|---|---|
| 47 | Divisibility | Show the witness calculation d(ru + sv) with the actual inventory numbers inserted. | Delete the repeated assurance that zero is allowed as a divisor. | Separate the abstract definition from the tray story, which needs positive capacity. |
| 48 | Remainders and bits | Work out the successive quotients and remainders for 6. | Trim the digression about prohibiting division by zero. | State why the remainder proof uses m positive even if the Lean library identity admits m = 0. |
| 49 | Bit order | Align places 1, 2, 4 and 8 with the four stored Booleans. | Shorten the second explanation of reversing place values. | Write the induction bound as two inequalities, first bounding the tail and then adding the head bit. |
| 50 | Gcd by reduction | Instantiate the reduction once with 84 = 2·30 + 24 and give the witness for the difference. | Trim the duplicated description of the descent to remainder zero. | State b positive and require 0 ≤ r < b before inferring strict descent. |
| 51 | Gcd uniqueness | Show how mutual divisibility gives equality when one candidate is zero. | Move the divisor-range reminder out of the hint since p. 50 proves it. | Arrange the divisors of 13 in a short table with remainders, distinguishing d = 0. |
| 52 | Arrival times | Demonstrate the change of modulus by writing 6x − 9 as an integer multiple of 15. | Cut the repeated list of five residues from the proof. | Use the table to explain why the reduction preserves both directions of the equivalence. |
| 53 | Bank assignment | Add the common-base formula to the diagram key. | Remove the two full sequences repeated in the prose. | Mark repeated bank labels with a shape as well as color, so the stride-two collisions survive grayscale printing. |
| 54 | Bank collisions | Show that adding eight to a lane index changes the stride-three address by 24. | Trim the hint about tabulating all lanes when Figure 4.5 already does so. | Use integer differences or order the two indices before subtracting natural numbers. |
| 55 | Round-trip correctness | Point directly to the left-inverse theorem on p. 28 and match its functions to enc and dec. | Remove the broad label “odd-stride result” in 4.5.2. | Name the proved stride-three case explicitly. State the fixed-key correctness law once before its proof. |
| 56 | Two-stage decoding | Draw the compositions M to C to D and the two decoders in reverse order. | Trim the repetition of the Boolean toggle in prose. | Clarify that the unused-output example cannot have a right inverse and give the impossible output as evidence. |
| 57 | Clock coincidence | Show 5·3 = 15 = 2·7 + 1 where the residue is recovered. | Cut the repeated assurance that the example treats small periods. | Distinguish checking the candidate 17 from proving that all other solutions differ by multiples of 35. |
| 58 | A gap of 35 | Write u = 35j + 17 and t = 35k + 17, then deduce j ≥ k + 1. | Remove the vague instruction to compare readings modulo both clocks. | Direct the reader to the combined modulus on p. 57 and justify positivity of the gap. |

### Induction and recursion

| Page | Topic | Add | Trim | Revise |
|---:|---|---|---|---|
| 59 | Odd borders | Draw the side-three square with two new strips and the corner in a third shade. | Trim the verbal repetition of the border construction. | Display the equality connecting this recursive sum to the sequence total in §2.4. |
| 60 | Area difference | Explain why nested squares with a shared corner give the same total difference as concentric squares. | Drop the unproved generalization to arbitrary increments or give its own induction. | Label 17, 19, 21 and 23 as increases in area when the side grows by one. |
| 61 | Starting a descent | List residues modulo three beside 8, 9 and 10. | Trim the second description of strong induction. | Enlarge Figure 5.2 vertically. Nodes 10 and 13 cover the caption. Change “column” to “row” since each step runs horizontally. |
| 62 | Minimal failures | Write the least-counterexample proof suggested by the hint next to the strong induction argument. | Shorten the repeated statement about three initial residues. | Conclude explicitly that 8 is the smallest threshold by combining impossibility at 7 with the preceding lemma. |
| 63 | Full binary trees | Draw the uneven tree and its mirror with the changed child order marked. | Cut the surplus-count explanation before the same proof. | Label the two hypotheses at a fork and identify which child supplies each one. |
| 64 | Mirroring | Give two trees with the same tip count and distinct shapes. | Remove the ambiguous term “leading” for a low-order digit. | State that the first list element is the least significant bit before deriving the repeated-squaring recursion. |
| 65 | Repeated squaring | Use a non-palindromic word alongside 101 to expose direction errors. | Trim the repeated trace of exponent five in abstract form. | Distinguish the proof of the computed power from a count of the multiplications. |
| 66 | Loop invariant | Display (a + 3) + 3(n − 1) = a + 3n under n positive. | Remove the state list duplicated by Figure 5.5. | Label which column supplies the decreasing variant and which witnesses the invariant. |
| 67 | Generalizing the accumulator | Show the hypothesis specialized at a + 3 before simplifying. | Trim the second full state trace after the table on p. 66. | Mark the two separate arguments for termination and for the value at exit under the total-correctness heading. |
| 68 | Stack convention | Place the expression 2 + (3 + 5) beside its instruction trace. | Cut the second definition of a continuation as an instruction suffix. | Distinguish the preserved old stack before the continuation from the stack after arbitrary remaining code runs. |
| 69 | Compiler simulation | Write the precise suffix passed to the first child and the stack passed to the second. | Remove “missing operand” as a description of none. | Define none as the addition instruction and some n as a push before the listing. |
| 70 | Swapping operands | Show the two possible top values u + v and v + u immediately before k runs. | Shorten the empty-program solution to a specialization and one evaluation. | Identify commutativity as the extra hypothesis for reordering, separate from compiler correctness. |

### Counting

| Page | Topic | Add | Trim | Revise |
|---:|---|---|---|---|
| 71 | Choice grids | Give a one-fabric, two-cut row before forming all pairs. | Merge the repeated warnings about duplicate fabric labels. | State the hypotheses for sums and products separately and identify which one the grid proves. |
| 72 | Stage order | Print the ordered four pairs in mathematical notation before the Lean answer. | Remove the second explanation of why a list of length zero is empty. | Compare the first two outputs after interchanging stages to show exactly what equal lengths leave unspecified. |
| 73 | Overflow | Write the residual inequality for the tail after removing a head of size at most k. | Drop the hint that already specifies the entire equality example. | Name the integer step from strictly greater than four to at least five in the theorem application. |
| 74 | Capacity bound | Include the direct inductive proof suggested by the hint, as a second method. | Trim the repeated explanation of the strict inequality. | Align the main hint with the actual proof by contradiction using the overload theorem. |
| 75 | Roles and committees | Define k factorial by a recursion, including the empty ordering. | Delete the prose list of all six orders already shown in Figure 6.3. | Label each recurrence branch as including or omitting the distinguished candidate. |
| 76 | Ordering factor | Before the code, derive P(m,j+1) + jP(m,j) = mP(m,j) by counting extensions and repeats. | Cut the unexplained reference to a second invariant. | Show how Pascal’s two terms become the two terms in this additive identity after scaling. |
| 77 | Extreme selection sizes | Test the auxiliary identity at j = m and j greater than m. | Move the auxiliary identity into the proof on p. 76. | Pair each endpoint of the impossible-selection induction with its corresponding factorial base case. |
| 78 | Row prefixes | Mark the two overlapping old prefixes that produce the new prefix 7 in row three. | Remove the repeated explanation that the end index is included. | Replace “a term x” with “a term of degree k” and specify k − 1 versus k choices among the other factors. |
| 79 | The cover question | Answer the cover directly with row six totaling 64 and row seven totaling 128. | Trim the second reminder that pairs are included. | Show the two identical copies of rowPart(n,n) after discarding the zero term, then connect to §E.2. |
| 80 | Separator positions | Draw a leading and a trailing bar to show two empty end trays. | Move the positive-occupancy strategy to its exercise hint. | Give the explicit inverse that recovers each tray size from the lengths of successive runs. |
| 81 | Allocation counts | Write both cases of the nested induction with zero stars or zero bars. | Shorten the first hint so the reserved amount remains a choice. | Identify the count equality proved here and point to the inverse maps on pp. 82–84 for the representation argument. |
| 82 | Decoding from the right | Trace the suffix ending with three tiles, then add each of the adjacent bars. | Replace the second use of b as a tray count with a distinct letter. | Keep b as the separator count throughout. Label positions three and four as one-based. |
| 83 | Inverse constructions | Display the two round trips as equations showing their starting types. | Shorten the second explanation of how a bar creates an empty tray. | Identify what the induction variable is in each direction and where the run lemma is needed. |
| 84 | Preserved counts | Apply the count lemma to a decoded word and rewrite with the second inverse law. | Remove the repeated preview about including and excluding the first item. | Finish the restricted bijection before starting masks. State that fixed bar and tile counts are preserved both ways. |
| 85 | Mask coverage | Print 00, 01, 10 and 11 before the formal example. | Move the hint that identifies the omitted position to the solution. | Distinguish generating every legal mask from generating each exactly once. Point to p. 86. |
| 86 | No duplicate masks | Show a list covering both bits with one bit repeated to test the logical distinction. | Trim the appeal to an independent product count unless the count is justified. | Give the cross-block contradiction immediately after the within-block argument and link the general lemma on p. 87. |
| 87 | Prefixing two families | Apply the abstract lemma to widths one and two as preparation for p. 106. | Reduce the duplicate proof of the Boolean case on p. 86 to a specialization. | Name the operation that strips the head and explain why it witnesses injectivity for either prefix. |
| 88 | Merging workloads | Draw the 6 by 4 cross-pair grid beside the two internal counts. | Remove the balancing hint’s exact loss and gain until students have classified affected pairs. | Spell out why removing the diagonal of the ordered square leaves two orders for each distinct pair. |
| 89 | Balancing move | Compute the transition from loads 6 and 4 to 5 and 5, reducing conflicts from 21 to 20. | Trim the last repetition of the strict hypothesis. | Express the exact decrease a − b and use total conflict count to justify termination of repeated improvements. |

### Discrete probability

| Page | Topic | Add | Trim | Revise |
|---:|---|---|---|---|
| 90 | Uniform outcomes | Actually draw the six-by-six grid, marking the shared corner once. | Combine the repeated introductions of exact rational arithmetic. | Separate the identity for arbitrary numerators from its probabilistic interpretation under 0 ≤ a ≤ t. |
| 91 | Disjointness | Compare one ordered pair giving sum two with six giving sum seven. | Move the special zero-division convention to a margin note. | Show where disjointness supplies the combined count, before the rational addition theorem is applied. |
| 92 | From positions to shares | Specialize the interval result to hits on a nonempty list, including casts to rationals. | Trim the repeated partition description at the start of the proof. | State why the empty list satisfies the count identity yet cannot support uniform sampling. |
| 93 | A joint table | Give an impossible candidate, such as a = b = 3/4 and j = 0. | Delete the second list of the four cell expressions. | Replace “no outcomes” with “no positive mass” since the model permits zero-weight outcomes. |
| 94 | Independence of a complement | Insert the fair-die example’s four cell counts into Figure 7.2. | Move the stranded workshop title to p. 95 with its theorem. | Retitle 7.2.1 to say “Independence of the complement” because the proof allows b = 1. |
| 95 | Feasible bounds | Write max(0,a+b−1) ≤ j ≤ min(a,b), with an example attaining an endpoint. | Remove the potentially strict words “above” and “below” from the theorem. | Use inclusive inequalities and explain how 90 genuine flags arise from the 100 marked objects. |
| 96 | The sorter | Show explicitly that dividing every count on p. 95 by five produces the 2,000-item example. | Remove the unexplained switch from 10,000 in the hint to 200 in the answer. | Use one population size throughout the comparison or show the conversion to 900 out of 1,350. |
| 97 | No flags | Add amongFlags 0 5 as the contrasting result some 0. | Remove “empty population” as shorthand for an empty flagged group. | Explain that a population with no marked objects can still produce false flags. Reserve none for a zero denominator. |
| 98 | Linearity | Define a separate validity condition for a Law and check it on the two-point example. | Trim the normalization paragraph repeated from p. 97. | Call the unrestricted expression a weighted sum and introduce expectation once validity holds. |
| 99 | Bernoulli variance | Derive the probability at one success by adding the two off-diagonal cells of Figure 7.2. | Cut the prose duplicate of all three variance entries in Figure 7.R. | Give each pair’s support explicitly so that the reader can predict the spread before seeing the values. |
| 100 | Mean of the sum | Substitute the feasible bounds from p. 95 beside the weights for S. | Shorten the second mention of the identity holding outside the probability domain. | Label the disappearance of j as cancellation in the first moment and reserve the second moment for the exercise. |
| 101 | Covariance correction | Work out the independent case, giving variance 1/2 for the sum of two fair bits. | Drop the duplicated feasibility sentence in favor of a page link. | Derive the second-moment identity from the weighted square and explain why the weights must sum to one. |

### Advanced counting techniques

| Page | Topic | Add | Trim | Revise |
|---:|---|---|---|---|
| 102 | First-tile recurrence | Draw all five tilings of width four grouped by first tile. | Remove the second assertion that the empty strip contributes one choice. | Mark which two earlier widths feed each new column of the table. |
| 103 | Generator length | Show the actual ordered lists for width four in the prose answer. | Trim the all-square aside from the positivity proof. | State exactly what remains to show about legal words and duplicate outputs after computing the generator length. |
| 104 | Legal tilings | Contrast the legal word [1,2,1] with [1,3], which has the same total width. | Remove the repeated explanation of the offset once the first two values are displayed. | Introduce separate tests for admissible pieces and correct total before their combined Lean definition. |
| 105 | Exact membership | Give an explicit derivation of why a zero-width legal word has no head. | Move routine list simplifications to the online proof view if more space is needed. | Separate membership implying legality from the reverse construction and mark the first tile in each case. |
| 106 | Closed-form candidates | Link prefix injectivity to the general result on p. 87. | Combine the two introductions to the characteristic equation. | Show the substitution before factoring over integers and distinguish this discovery step from uniqueness over naturals. |
| 107 | Two starting values | Write the simultaneous induction hypothesis at n and n + 1 in full. | Shorten the first hint to avoid repeating the worked example. | Display the two equations with the same added term and mark cancellation at n + 2. |
| 108 | Comparison budget | Trace one merge of two sorted two-item lists that uses all three comparisons. | Trim the repeated verbal list of subtotals beside Figure 8.3. | Title the cost column “maximum budget per merge” and distinguish a recurrence from a particular run. |
| 109 | Exact budget | Insert the algebraic line 2(B + N) + 2N − 1 before substituting the old identity. | Cut the second enumeration of the four merge levels if displaying them as a table. | Give the result in terms of N as well as h, marking the power-of-two assumption. |
| 110 | Bounds and series | Work the lower estimate at h = 2 as a boundary check. | Cut the repeated description of inserting a leading zero. | Explicitly change the coefficient type from naturals to integers before the first subtraction in the series section. |
| 111 | Formal geometric series | Write out the first four terms for r = −2 and the shifted correction underneath. | Trim the repeated explanation of why the example needs signs. | State what function extensionality supplies after the coefficient calculation. |
| 112 | Running sums | Show the first two consecutive cumulative sums for a concrete signed sequence. | Delete the second explanation of the constant coefficient in the takeaway. | Set the four two-test inputs beside their union and intersection counts to motivate the additive identity. |
| 113 | Counting repeated values | Give the result for the corresponding set {1,2,3,5} and compare its count of two. | Move the single-entry triple hint below a written target equation. | Display the three-test identity explicitly before asking students to prove it. |
| 114 | Three tests and schedules | Extend the pointwise three-test proof to lists by one explicit induction step. | Move the fifteen-day count to its worked example on p. 115. | Justify the overlap period using coprimality of three and five and connect it to §4.R. |
| 115 | Daily increments | Show the quotient transition at days 2 to 3 and 3 to 4. | Trim the repeated cycle calculation if retained on p. 114. | List the increments of all counters on a shared day to explain the correction term. |
| 116 | From floors to coefficients | Print the free-day formula using all three floor quotients and test n = 0. | Move the crossing-domino paragraph to the strip-cut problem on p. 117. | Annotate the two exceptional columns of Figure 8.R with the initial conditions. |
| 117 | Tiling series | Give the three coefficient equations for indices zero, one and n + 2 together. | Remove the aside about the all-square contribution to the count of 21. | Explain which coefficient operation justifies the reciprocal notation and refer to uniqueness in 8.R.1. |
| 118 | Cutting the strip | Draw both cases at m = 1 and n = 2, yielding 8 = 2·3 + 1·2. | Remove the wording that assumes the cut already lies between pieces. | Cut between cells. A domino may cross the boundary. Show the n = 0 and n = 1 checks for the algebraic proof. |
| 119 | Matching representations | Add a diagram linking generated tilings, natural counts and integer coefficients. | Trim any repetition of the initial-value argument once both base rows are aligned. | Show where conversion preserves addition and link onward to the Fibonacci indexing in §E.3. |

### Relations

| Page | Topic | Add | Trim | Revise |
|---:|---|---|---|---|
| 120 | Active vertices | Draw a related pair with loops and a third isolated vertex. | Delete the repeated definition of binary relation. | Clarify that sharing a project may fail transitivity. Label it as motivation before imposing the two hypotheses. |
| 121 | A missing diagonal | Calculate the active part of the one-pair relation, namely the singleton containing 1. | Remove the repeated instruction to test zero in the second hint. | Write the two distance inequalities for Nearby and mark the failed inequality for the endpoints 0 and 2. |
| 122 | A lossless join | Show the two projected tables alongside the four reconstructed rows. | Cut the second verbal example of the fabricated Ada row. | State that the displayed input violates the dependency before proving a theorem that assumes it. |
| 123 | Two supporting rows | Print both triples that witness membership in the join, with the shared middle bit aligned. | Trim the first hint’s repetition of the Lab definition. | Explain why identifying first coordinates in 9.2.2 makes the second supporting row the useful one. |
| 124 | Composing relations | Show two intermediate states contributing Boolean true and arithmetic count two. | Remove the repeated question about whether any intermediate index works. | Contrast the start-row convention with the column-vector convention used on p. 34. |
| 125 | Walk closure | Draw the chain with three new loops and the new A-to-C arrow distinguished. | Trim the second description of minimality. | Use a four-item checklist for reflexivity, containment, transitivity and leastness with the corresponding proof locations. |
| 126 | Concatenating trips | Draw x to y followed by a trip ending in the final edge u to z. | Remove the hint about keeping the first edge first in 9.4.1. | Tell the learner to induct on the second trip because Trip extends a route at its end. |
| 127 | Shared labels | Draw a common witness w with the two arrows that must be chained. | Trim the floor-clock analogy until the equivalence laws are established. | Specify how to pass from x related to z to y related to z using symmetry and transitivity. |
| 128 | Forgetting information | Map two distinct clock labels to the same parity to witness failure of the converse. | Cut the instruction in 9.5.1 that merely repeats the three laws. | Name injectivity on the image of f as a sufficient condition for reversing the implication. |
| 129 | Resource order | Draw the two incomparable requests below their join in an order diagram. | Shorten the prose repeating both request coordinates from the table. | Write the two coordinate inequalities that fail in opposite directions and distinguish antisymmetry from symmetry. |
| 130 | Least upper bound | Compute the simultaneous exclusive requirement (8,13) for comparison with the join (6,9). | Trim the repeated scheduling caveat from p. 129. | Identify the forward and backward uses of the biconditional from 9.6.1 in the proof of 9.6.2. |
| 131 | Changing representatives | Show both composite routes as four-vertex chains with directional arrows. | Remove the sudden shift from roads to floors before the building rule is defined. | State explicitly that rooms on one floor communicate in both directions in this example. |
| 132 | Component labels | Give the common membership predicate for rooms 16 and 19. | Cut the second definition of a ticket from the workshop opener. | Distinguish equality of tickets proved here from antisymmetry of the comparison proved on p. 133. |
| 133 | Ordering components | Construct the witness for reflexivity of a label and prove why the empty predicate fails to qualify. | Shorten the abstract repetition of translating comparisons back to reachability. | Show how both comparisons in the transitivity step can use the same middle representative. |

### Graphs

| Page | Topic | Add | Trim | Revise |
|---:|---|---|---|---|
| 134 | Simple graphs | Show the directed reports, deleted loop and resulting undirected edge for two stations. | Trim the duplicate summary of how one-sided and reciprocal reports become edges. | Qualify the opening cut claim by requiring start inside, destination outside and closure under outgoing edges. |
| 135 | One-way reports | Write the exact report rule with x and y before instantiating 7 and 8. | Trim the hint that already specifies the symmetry step. | Show how the example changes if the model requires reports in both directions. |
| 136 | Bipartition | Add a diagram key stating which four edges force the colors and which edge contradicts them. | Remove the overlap between vertices E and D and the caption. | Increase the drawing height and separate its caption. Explain why the two-step lemma applies twice. |
| 137 | An odd closed walk | Give a short induction that each successive pair of edges preserves the starting color. | Trim the five-cycle argument duplicated between the takeaway and the workshop. | Distinguish a closed walk of length five from a cycle with five distinct vertices. |
| 138 | Relabeling | Show the two-by-two adjacency matrices for Up and Down. | Cut the repeated verbal description of permuting both axes. | Show the intermediate matrix after only a row exchange to reveal the unintended loop. |
| 139 | Composing isomorphisms | Write the composed forward map and reverse map with all source and target types. | Move the broad comment on failed candidates to the end of §10.3. | Give a two-vertex one-way graph where the closed set forbids travel in just one direction. |
| 140 | A separating cut | Draw odd and even rails as two disconnected chains. | Remove the claim in the second hint that guides exclusively toward forward reachability. | Match 10.4.2 to the proof by asking which vertices cannot reach y. Give the forward-reachable construction as an alternative. |
| 141 | Two cut constructions | Show why all vertices reachable from x also form a closed separating set, as suggested on p. 140. | Trim the repeated definition of route coverage after the lists appear. | Explain that the forward and backward certificates can be different if a third vertex is isolated. |
| 142 | Tracking edge occurrences | Write the four ordered pairs emitted by the Euler example alongside the repeated vertices. | Cut the advice to sort before stating the relevant permutation equality. | Distinguish checking listed arrows for adjacency from verifying vertex coverage in the Hamilton example. |
| 143 | A potential bound | Display the two-edge bound d(z) ≤ d(y) + v ≤ d(x) + u + v. | Shorten the route-length contradiction to two incompatible equations for the tail length. | Explain how a potential and a route of equal cost bounds certify optimality together. |
| 144 | A shortest route | Tabulate each edge cost, potential increase and slack, giving 0, 0 and 2. | Remove the instruction to subtract before checking the inequality if arithmetic is in Nat. | Use direct inequalities or signed differences. Truncated subtraction can hide a violated edge constraint. |
| 145 | Plane moves | Draw the three successive changes from the initial point to the closed triangle. | Delete the repeated description of the leaf and face increments. | State which steps require geometry to pass from an arbitrary connected plane drawing to a derivation of Counts. |
| 146 | Face-length bound | Count both sides of a bridge even when they belong to the same face. | Trim the repeated numerical triangle description already tabulated on p. 145. | Call 3f ≤ 2e an additional hypothesis and write 4f ≤ 2e explicitly in the second exercise. |
| 147 | Two dense candidates | Give f = 7 and the failed inequality 21 ≤ 20 for the first candidate, parallel to the second. | Move the scheduling answer out of the introductory paragraph of §10.8. | Separate graph-specific face assumptions from arithmetic consequences. Label the missing embedding argument. |
| 148 | Three slots | Show six consecutive job labels and their repeating residues. | Trim the repeated triangle argument by citing 10.2.2. | State why excluding two slots also excludes one and how the residue map supplies the matching upper bound. |
| 149 | Degrees with multiplicity | Contrast a loop in a multigraph with its removal in the simple-graph construction on p. 134. | Delete the repeated warning about parallel edges. | Phrase the roster condition in terms of incident vertex labels so a loop is never mistaken for a request to list its vertex twice. |
| 150 | Endpoint increments | Print the requested degree list [4,2,0] in the prose answer. | Trim the instruction to compute a sum already implicit in the question. | Show why the increment counts roster occurrences of x, including the case when x is absent. |
| 151 | Handshaking | Work the example with one extra copy of the isolated vertex and then of a nonisolated vertex. | Shorten the repeated reminder that parallel edges are allowed. | Explain why validity for a full edge list implies validity for every tail even when a vertex becomes isolated. |

### Trees

| Page | Topic | Add | Trim | Revise |
|---:|---|---|---|---|
| 152 | Rooted trees | Prove uniqueness of the simple root path by tracing where two hypothetical paths diverge and meet. | Condense the repeated catalogue of applications. | Explicitly distinguish graph-theoretic trees from the finite recursively constructed trees used in this section. |
| 153 | Unary links | Draw the uneven split with each constructor labeled. | Trim the phrase that merely repeats the three resulting counts. | Place the fork and link contributions to vertices and edges beside the two exercise prompts. |
| 154 | Binary interview | Include the capacities 4 and 16 for depths two and four. | Remove the overlap between leaf labels 00 through 11 and the caption. | Increase the figure height. Describe the drawn depth-two example first, then connect it to the twenty-case exercise. |
| 155 | Depth and capacity | Draw the asymmetric three-verdict quiz and label its path lengths 1, 2 and 2. | Cut the repetition of the depth definition once the paths are labeled. | Explain how the maximum of the two subtree heights bounds both children before invoking induction. |
| 156 | Sharpness | Exhibit twenty distinct answers encoded in five bits as a capacity example. | Shorten the warning about restricted questions to make room for a concrete restriction. | Distinguish a complete shape achieving 32 leaves from an interview that can identify the required twenty cases. |
| 157 | Traversal orders | Write all three example outputs in prose, including the postorder [1,9,4]. | Cut the repeated verbal instructions about root placement. | Draw the two nonisomorphic ordered trees with the same inorder list to isolate the lost information. |
| 158 | Reflection and parents | Display the reversed concatenation with the root singleton in the middle. | Trim the second reminder that reflection exchanges children. | Qualify strict parent descent as a requirement for each nonroot. The root may store itself. |
| 159 | Rank descent | Show how a bound of d(v) parent steps follows from the same induction. | Trim the repeated adjacency caveat after a checklist has been supplied. | Separate reaching the root in the pointer system from proving that all selected edges belong to the host graph. |
| 160 | A tree certificate | Prove acyclicity by choosing a highest-rank vertex on a hypothetical undirected cycle. Both incident cycle edges would have to be its one parent edge. | Remove any suggestion that ruling out a two-cycle alone excludes all undirected cycles. | Show that two distinct selections of one undirected edge imply mutual parents. Exclude the root’s stored pointer. |
| 161 | Three stations | Label the drawn edges a, b and c as well as their costs. | Trim the second explanation of why removing an edge leaves a tree. | Map each omitted edge to its two retained edges and distinguish the equal-cost alternatives. |
| 162 | Optimal deletion | Write a table of the three costs for 5, 2 and 8 with the minimum marked. | Shorten the first hint because the table already illustrates enumeration. | Label the two comparisons that require strictness for uniqueness and those that allow ties for optimality. |
| 163 | Code trees | Draw a tree for the words 0, 10 and 11 before introducing slots. | Delete the second definition of the number of length-n extensions. | Explain the full-branching assumption and use parentheses in 2^(n − k) to identify the whole exponent. |
| 164 | Counting extensions | List the four extensions of 0 at budget three and the two extensions of 10. | Cut the hint that already gives the zero-budget branch rule as an answer. | Explain why disjoint first bits permit addition and why the height condition prevents premature termination. |
| 165 | Kraft equality | Carry out the division for the example, obtaining 1/2 + 1/4 + 1/4 = 1. | Trim the repeated leaf-case description. | Distinguish equality for full trees from a prefix-free subset obtained by dropping one codeword. Show the resulting strict inequality. |

### Boolean algebra

| Page | Topic | Add | Trim | Revise |
|---:|---|---|---|---|
| 166 | Boolean tables | Label one row of a two-input table and one entire unary output column. | Remove the repeated preview of the adder at the chapter opening. | Explain how 01 denotes an input pair in one setting and the complete output pattern of identity in the other. |
| 167 | Unary functions | Give the four functions as a table with columns for their outputs at false and true. | Shorten the truth-table enumeration in the prose once the table is present. | Show how the two off-diagonal rows certify symmetry before invoking extensionality. |
| 168 | Selection and minterms | Draw the selector with its two branches labeled by the restricted functions. | Drop the vague phrase about choosing an entire row. | Use exclusive OR to exhibit both a pair of minterms and the corresponding selector expression. |
| 169 | A redundant input | Use F(s,y) = y as a concrete function whose two restrictions coincide. | Remove the unsupported quantitative claim about saving every node in a decision diagram. | Explain the replacement of the selector by one shared branch and specify when the circuit cost actually drops. |
| 170 | The NAND basis | Derive arbitrary positive arity by repeated selector expansion and give a NAND construction for a constant. | Trim the early preview of the shared-wire example on p. 171. | Label the exact three gate identities checked here and distinguish the further argument for functional completeness. |
| 171 | Shared signals | Draw the four NAND gates and show both uses of t with a single branching wire. | Trim the repeated prose trace for two true inputs once the wires are labeled. | Clarify that four gates compute the low bit. Supplying the carry requires its own output circuit. |
| 172 | Karnaugh grouping | Outline the two existing products covering the cells in column 11. | Cut the repeated explanation of the third product’s redundancy. | Explain the cyclic order 00, 01, 11, 10 and why the first and last columns are adjacent. |
| 173 | Essential inputs | Write the two disagreeing rows side by side, with y and z fixed. | Trim the repeated phrase that one witness already excludes deletion. | Differentiate showing x is essential from proving a lower bound on gate count. |
| 174 | Ripple carry | Draw the final carry at position three with its place value eight. | Cut the repeated verbal expansion of the local conservation law. | Label the bit order in the inputs and explain why the displayed output pairs use high bit first. |
| 175 | All word lengths | Show the equation replacing low + 2·carry by the three local inputs inside the full sum. | Shorten the repeated two-bit trace if the place values are diagrammed. | Clarify that 100 is ordinary written binary and the evaluator returns a number including the final carry. |
| 176 | Incoming carry | Test the claim with a two-bit word of value three, zero addend and incoming carry one. | Merge the repeated summaries of the arbitrary-carry induction. | Contrast the exact output four with a fixed-width result of zero to identify precisely what the theorem guarantees. |

### Models of computation

| Page | Topic | Add | Trim | Revise |
|---:|---|---|---|---|
| 177 | Parenthesis grammar | Prove the prefix invariant by induction on a derivation, simultaneously tracking equality of the final counts. | Trim the repeated overview of machine types before introducing grammars. | Define the balance of a prefix and show precisely how the word )( fails at its first symbol. |
| 178 | Grammar derivations | Draw the derivations for nesting and joining four symbols side by side. | Move the explicit construction out of the first hint. | State where induction uses the two separate witnesses in the join case and when either may be zero. |
| 179 | One-bit memory | Label the input and output words of Figure 13.2 as 110 and 101. | Remove the repeated claim about unknown start states until the counterexample on p. 181. | Align the table with the next example by adding its initial 0 to 0 transition or clearly distinguish the two runs. |
| 180 | Signal reconstruction | Trace undo on the changes 0101 using the same initial false bit. | Trim the verbal repetition of the change sequence when the table supplies it. | Mark the strengthened hypothesis as applying to every initial bit and specialize it at the recovered x. |
| 181 | Resuming recognition | Display the state at the pause and the state after the suffix as a nested equation. | Shorten the repeated explanation of the left fold. | Separate execution on any state type from the extra data needed for a finite accepting automaton. |
| 182 | Distinguishing suffixes | Give prefixes 0 and 1 followed by the same suffix 1 in the toggle example. | Cut the hint that spells out the complete rewrite in 13.3.2. | Explain the extra step from equal final states to identical acceptance under one fixed predicate. |
| 183 | Product simulation | Record the four intermediate state pairs for 1101 and mark the accepting final pair. | Move the repeated size bound to the takeaway on p. 184. | Clarify the last-bit convention for empty input before tracing the example. |
| 184 | Two acceptance rules | Test a final pair whose first component accepts and whose second rejects. | Trim the duplicate statement about unreachable pairs after the simulation proof. | Close the product example before introducing a tape configuration. List explicitly which control data are deferred. |
| 185 | Writing at a cell | Draw coordinates −1, 0 and 1 before and after the write with the head marked separately. | Remove the repeated description of the stored fields immediately above Config. | Distinguish the old head, where the symbol changes, from the new location inspected by the next step. |
| 186 | A return and a collision | Label 0011 as accepted and 00011 as rejected underneath Figure 13.R. | Remove the unrestricted claim that every distinct prefix length requires a distinct state. | Restrict the argument to all-zero prefixes of different lengths. Give 01 and the empty word as prefixes with identical count balance. |
| 187 | Block words | Show the block criterion at i = 0 and j = 0, including the empty word. | Remove the suggestion that a definition of finiteness alone supplies the repetition proof. | State repetition as an explicit assumption for 13.R.2 and point to its verification on pp. 202–204. |
| 188 | Finite-memory obstruction | Write the order of quantifiers for two all-zero prefixes and their distinguishing suffix. | Cut the repeated claim that every prefix is distinguishable without restating the family. | Explain why one fixed suffix can balance just one all-zero length, leaving many other lengths with the same verdict. |

### Mathematical toolkit

| Page | Topic | Add | Trim | Revise |
|---:|---|---|---|---|
| 189 | Order hypotheses | Give a short example of incomparable points that a constant map can identify when comparability is absent. | Trim the repeated account of the chapter’s three topics. | Replace “precisely the assumptions required” with a statement of sufficient hypotheses for this argument. |
| 190 | Cancellation | Explain the role of each hypothesis at the exact step where the image would be strictly below itself. | Shorten the subtraction hint to a reference to the zero boundary. | Show the difference between proving strict preservation for the example and obtaining injectivity by applying the theorem. |
| 191 | Bit length | Add n = 1 to the table to show why the digit count is one greater than the highest index. | Move the repeated note about completeness to the end of Appendix A. | Mark zero as outside the interval characterization and report the library convention separately. |
| 192 | Log intervals | State the precise standard bounds on Nat.log2 and give a short derivation from repeated halving. | Cut the phrase “standard bounds” where it substitutes for an actual implication. | Prove uniqueness by disjoint consecutive intervals and show both endpoint comparisons at 1,024. |
| 193 | Register invariant | Show the loop as two lines of pseudocode before its recursive implementation. | Trim the repeated verbal account of the contribution of the seed. | Use an index diagram for the two bits to mark the change from low-first decoding to high-first processing. |
| 194 | Pause and resume | Split 101 after the first bit and show 1·4 + 1 = 5 for initial register zero. | Remove the second instruction to generalize the register from the hint. | Write the concatenation formula in full and mark why the suffix length supplies the exponent. |

### Further proofs

| Page | Topic | Add | Trim | Revise |
|---:|---|---|---|---|
| 195 | A prime beyond a bound | Prove the equivalence between the bounded divisor test on p. 50 and the all-natural test here. | Remove the repeated preview of the recognizer result. | Show how bounding a list by its maximum converts the opening question into the quantified theorem. |
| 196 | Prime divisor | Expand the failure of the divisor condition into the existence of an explicit proper divisor. | Trim the answer-revealing factorial hint for E.1.2. | Separate the two factors 7 and 103 in the example from the general need for only one prime factor. |
| 197 | Prime infinitude | Write the common-divisor argument for the difference of two consecutive multiples, including the case N = 0. | Merge the repeated infinitude conclusion and takeaway. | Explain how a finite list acquires an upper bound by taking successive maxima, starting at zero. |
| 198 | Weighted Pascal rule | Expand H(n,2) explicitly to show why every old term gains a factor of y. | Cut the second explanation of the diagonal once k = n is marked. | Identify the variables as natural numbers near the heading. Distinguish the evaluated identity from a formal polynomial equality. |
| 199 | The diagonal identity | Show H(n+1,n+1) = xH(n,n) + yH(n,n) as a displayed step. | Delete the duplicated specialization at x = y = 1. | Explain how the boundary term vanishes by connecting the local coefficient definition to the one on p. 79. |
| 200 | Fibonacci indexing | Display the aligned first five strip counts and Fibonacci values with the one-position shift explicit. | Merge the two accounts of the crossing-domino split. | Show how the zero-width case excludes a crossing domino without using negative strip lengths. |
| 201 | A Fibonacci rectangle | Draw the 2 by 3 rectangle extended by a 3 by 3 square to a 3 by 5 rectangle. | Trim the repeated assurance that computing the total checks the total. | Display the telescoping product identity suggested by the hint beside the geometric induction. |
| 202 | A deleted label | Add a key identifying the removed label and the four retained labels. | Remove the collision between the new-label row and the caption of Figure E.4. | Increase the drawing height and reserve a separate caption line. Point to p. 119 for the earlier integer conversion of strip counts. |
| 203 | Compression | Draw the output ranges below a and at or above a as disjoint intervals. | Shorten the middle-label example already shown in Figure E.4. | Treat deletion of the first and last labels explicitly so that an empty interval cannot be mistaken for an extra label. |
| 204 | A finite collision | Give the compressed tail function in symbols and show why the old index is one more than the new index. | Trim the repeated assertion that all labels have the correct bound. | State the injectivity condition away from the deleted value just before lifting the collision. |
| 205 | Reversed words | Trace the register on 011 to recover three and contrast the direct reading of 110. | Move the numeric answer out of the opening paragraph into the example. | Place the reversal identity for a head and tail immediately before using the pause law. |
| 206 | Input adapter | Check a concrete base, such as 2, on the high-first exponent 110 to obtain 64 after reversal. | Trim the generic closing comment about components. | Show where each named decoder equality enters the calculation and where the two reversals cancel. |
| 207 | Two short words | Write i ≤ n − 1 and j ≤ n explicitly to bound each length. | Cut the repeated claim that an error exists before the colliding prefixes are constructed. | Qualify the title by naming the equal-count language. State that a start state implies n positive. |
| 208 | One-state machine | Work through the two possible accepting sets and identify which of the empty word and 0 fails in each. | Shorten the second hint so that choosing the failed word remains the challenge. | Clarify that the state count is a bound on available states and unreachable states cause no difficulty. |
| 209 | Order of quantifiers | Display “for every machine there exists a word” next to the explicit length bound and the two-case choice. | Merge the short-input summary and takeaway, which repeat the link to §1.5. | Explain why no fixed word can defeat every accepting set by considering always-accept and always-reject choices. |

### Verification and index

| Page | Topic | Add | Trim | Revise |
|---:|---|---|---|---|
| 210 | Verification | Add the source revision, expected declaration count, meaning of the axiom report and a sample successful replay line. | Delete the inline copy of the three commands already in the code block. | Distinguish a source build, an assumption check, kernel replay and an editorial comparison with the printed claims. |
| 211 | Index A to F | Add entries for absorption, antisymmetry, Boolean data and the conditional probability table. | Remove initial articles from sort keys so the first eleven titles spread across their actual subjects. | Point Bijection to its definition on p. 27 as well as p. 80. Add the covariance calculation on p. 101. |
| 212 | Index F to S | Add separate entries for least upper bound, preimage, projection and resolution. | Combine the duplicate memory-bank entries and consolidate the two entries for the finite pigeonhole argument. | Distinguish the join of tables on p. 122 from the join of resource requests on p. 129. |
| 213 | Index S to W | Add entries for transitivity, uniform witness, vacuous truth, walk and zero-mass conditioning. | Merge the repeated strong-induction entries across the page break. | Point truncated subtraction to the example on p. 3 and the worked counterexample on p. 191, with a return link to the course map. |
