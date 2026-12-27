# Discrete Mathematics with Lean 4

## Editorial review of the December 2026 second edition

[Original 213-page PDF](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf) · [Lean source](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/MathBooks/Discrete.lean) · [Page map](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/discrete/edition.json)

The page numbers below refer to the physical pages at revision `fd23d63`. This is a review of that edition. Each row proposes changes for the next printing.

### Priorities

1. **Restore legibility.** Diagram nodes overlap the captions on pages 61, 136, 154 and 202. On page 161 the lower-right station has no vertex marker. Give each drawing its measured height, keep its caption outside that area and test the rendered PDF at print size.
2. **Make the scope notes local.** A student studying the pack problem on page 61 sees a note about a compiler. Page 196 gives a prime-divisor argument above a note about finite-state machines. State the relevant assumptions at the point of use.
3. **Show how the model enters the proof.** On pages 145–147 the formal objects record numerical moves and inequalities. Pages 159–160 prove termination of selected parent chains. Spell out what would still have to be checked for a drawing or a particular graph. Use the two inverse constructions on page 83 as a model for connecting representations.
4. **Give the reader a second route through the book.** Connect the cover to pages 78–79 and 198–199. Connect the overflow argument on pages 73–74 to the finite-label proof on pages 202–204, then to the bound on page 209. These routes turn distant recurrences of an idea into guided practice.

### Three projects for a more complete undergraduate course

The most useful additions would connect results the reader already knows. Each project below includes a proposed assessment and the mathematical check an instructor should expect. These are editorial proposals outside the existing declaration count.

**Counting with two representations, pp. 78–83.** Put five identical counters into three labeled trays, allowing empty trays. Ask for the allocations in which the first tray contains at least two counters. First subtract two from that tray, then encode the remaining three counters and two dividers in a five-place word. Choosing the two divider positions gives ten words. As an independent check, sort by the original first entry, from two to five. The numbers of ways to fill the last two trays are four, three, two and one. Require both inverse maps and ask why adjacent dividers must be legal. A Lean extension should transport the constraint through the encoding and prove the resulting count.

**Checking a spanning tree, pp. 145–161.** Give the path on vertices 0, 1, 2 with edges 0–1 and 1–2. Let both positive vertices choose 0 as parent and use their labels as ranks. Every selected chain reaches 0, yet 2–0 is absent. Repair the choice at 2. Then require an abstract certificate on a finite simple graph, with a distinguished root, adjacency at each nonroot step and strict rank descent. The existing termination proof supplies the path to the root. To rule out an undirected cycle of selected edges, take a vertex of largest rank on it. Both cycle neighbors have strictly smaller rank, so both would have to be its one selected parent. Require the formal proof to construct the selected subgraph and retain its inclusion in the host graph.

**From pigeonholes to a failing input, pp. 73–74 and 202–209.** Use a two-state machine that toggles on zero, stays put on one and starts in the only accepting state. Trace the empty prefix, 0 and 00. The first and third collide. Appending the same empty suffix leaves the empty word correct and 00 wrongly accepted. Change the accepting set and ask which witness now fails. Then generalize to n states. Require a trace, a proof that a common suffix preserves equality of states, and a length bound for both candidate words. Assess the quantifiers separately by asking whether one fixed word has to defeat every machine.

For a new printing, test these projects with the hints hidden and publish two independent checks per project. One should check the translation of the problem into a formal statement. The other should replay the proof against the stated toolchain. A learner who solves the arithmetic but misses the missing edge, the empty tray or the dependent witness needs a different hint in each case.

### Evidence and limits

The review follows the text of all 213 physical pages, the lesson sequence and selected mathematical arguments. All nine diagrams were visually inspected in the PDF. The source and its page map identify 395 named theorems across 94 lessons. For each theorem, the extracted printed text on the mapped page contains the corresponding Lean declaration and proof after removal of whitespace. The introductory repetition of `pack` is counted once. This comparison checks the text of the listings. It cannot certify Lean indentation, the equivalence of every English statement, or the execution of the project. No new Lean build is claimed for this review.

The PDF has SHA-256 `8706c3a27fa40698078ed16b88c02941e0e7da72391edd7e1d6df4ade5026ea1`. The source has SHA-256 `2171970a4b58f7563261005d68fb5aa2a160fd785da26a1ff6ab151d1b2b1c25`.


## Front matter

| Page | Focus | Add | Cut or move | Revise | Keep |
| ---: | --- | --- | --- | --- | --- |
| 1 | Pascal triangle | State that each interior entry adds two neighbors above. | Leave the proof off the cover. | Label the top row n = 0. | Keep the doubling question and §6.4 link. |
| 2 | Contents | Link the three routes on p. 4 separately. | Omit the Contents self-link here. | Show A–C under 14 and E.1–E.6 under 15. | Keep the direct jump to p. 210. |
| 3 | Reading guide | Give a one-line example of Fin 3 with its bound. | Defer grind until a worked use. | Typeset decide and omega in the exact lowercase spelling Lean accepts. | Retain the Nat, Int and Rat comparisons. |
| 4 | Running pack | Show both goals immediately after constructor. | Move the experiment after the first successful build. | Make each route a chain of lesson links with the entry prerequisite. | Keep the instruction to restore the swapped pair. |

## 1. Logic and proofs

| Page | Focus | Add | Cut or move | Revise | Keep |
| ---: | --- | --- | --- | --- | --- |
| 5 | Truth table | Ask readers to mark the failing row before checking the caption. | Merge the two opening questions about broken promises. | Label the case P false as a vacuous implication. | Keep all four cases visible. |
| 6 | Currying and vacuity | Name False elimination in the 8 < 3 proof. | Replace the second full pack listing with a link to p. 4. | Underline both occurrences of p in the shared-conclusion argument. | Preserve the two directions of the equivalence. |
| 7 | Converse and policy | Display “only if” and “if” as opposite arrows. | Move the converse takeaway alongside its counterexample. | Give the two clauses of `Policy` separate labels for use on p. 8. | Keep the telescope example. |
| 8 | Two shutter rules | Tabulate exposure, shutter and stability for both idle states. | Move the weak-policy counterexample into the comparison table. | Mark which clause diagnose needs and which clause weakContract violates. | Keep the feasible assignment. |
| 9 | Distribution | Trace the two branches of the nested proof pattern. | Move the general rewrite discussion after the first concrete equivalence. | Mark the shared proof of P in both output pairs. | Keep the absorption example. |
| 10 | Classical reasoning | Flag the precise direction of clause using Classical.em. | Trim the repeated comparison with the truth table. | State which direction proceeds by inspecting a supplied disjunction. | Keep the transition to domains and predicates. |
| 11 | Existential evidence | Display 39 = 3 × 13 and the two strict bounds on separate lines. | Move the general scope note toward the domain example. | Explain the order of the witness and its certificate in the proof term. | Keep the pointwise refutation. |
| 12 | One shared witness | Give two separately satisfiable Boolean predicates with no common witness. | Cut one repetition of the universal-versus-existential advice. | Trace the same x from the premise through the rule into the conclusion. | Keep the labeled diagonal table. |
| 13 | Uniformity | Write the negation of the uniform claim under the diagonal table. | Shorten the repeated account of the marked cells. | Indicate the dependency y(x) in the local assertion. | Preserve the comparison of the two games. |
| 14 | A missing row | Show the order of moves for n = m in a two-line trace. | Move the witness advice back to the end of §1.5. | Explain that the failed row is supplied explicitly to missingRow. | Keep the separation of the two games. |
| 15 | Resolution | Write the intermediate “remote or logged” clause as a proof line. | Remove the second verbal list of possible logging outcomes. | Mark the opposite signs of the eliminated variable at each step. | Keep the two successive applications. |
| 16 | One item, two claims | Show why different witnesses for P and failure of Q would invalidate the inference. | Move the general advice on naming formulas into the resolution example. | Write the specialization of the universal rule at the chosen x. | Preserve the switch to constructing parity witnesses. |
| 17 | Adding odds | Display 2a + 1 + 2b + 1 = 2(a + b + 1). | Trim the description of arithmetic already shown by the example. | Label 21 as the witness and 42 as the sum. | Keep the concrete inputs 17 and 25. |
| 18 | Safe subtraction | Give the cancellation from 2a ≤ 2b to a ≤ b explicitly. | Shorten the repeated advice on existential goals. | Display 2(b−a) = 2b−2a = n before discussing intervals. | Keep the open and closed endpoint marks. |
| 19 | A unique half | Show the two possible remainders for a single quotient. | Move the answer about the boundary after both questions. | Separate existence by division from uniqueness by disjoint intervals. | Retain the placement of 37. |
| 20 | Closed endpoints | Mark 2 on both neighboring closed intervals. | Move the strictness heuristic beside the failed example. | Label each inequality in the impossible chain from m back to m. | Keep the smallest overlapping pair. |
| 21 | Exclusive reports | List the two admissible truth triples for the chain. | Cut the repeated description of the middle-only assignment. | Separate presence from exclusion when using the third detector. | Preserve the triangle contradiction. |
| 22 | Reconstruction | Write (∃ B, One A B ∧ One B C) ↔ (A ↔ C). | Remove the duplicate verbal summary after the formula. | Name the direction using excluded middle and the direction using endpoints. | Keep B = ¬A in the worked answer. |

## 2. Sets, functions and matrices

| Page | Focus | Add | Cut or move | Revise | Keep |
| ---: | --- | --- | --- | --- | --- |
| 23 | Set equality | Display S x ↔ T x followed by S x = T x. | Move extensionality jargon to the proof steps that need it. | Distinguish equality of propositions from equality of predicate functions. | Retain the mutual inclusion proof. |
| 24 | Separating sets | Show what happens at n = 5 and n = 6 in the two descriptions. | Trim the generic scope line on matrices here. | Identify the exact membership proof contradicted by substituting S for T. | Keep a witness-based test for inequality. |
| 25 | Power sets and preimages | Show why S itself is eligible as a subset of S. | Defer set operations unused in the intersection calculation. | Write the fixed input x under both tests of f(x). | Keep the change of type between x and S. |
| 26 | Image collision | Draw true and false converging on zero. | Remove the repeated definition of direct image from the answer. | Use different names for the two possible preimages until injectivity is available. | Preserve the surviving inclusion. |
| 27 | Repair by injectivity | Conclude equality by joining the two inclusions through §2.1. | Trim the reprise of the collision example. | Distinguish recovery on the image from an inverse defined on every output. | Keep the successor table at zero. |
| 28 | Shifting by three | List all three omitted outputs. | Delay the specific witness in the surjectivity hint. | Mark the two compositions with their appropriate domains. | Keep the reason truncated subtraction is exact here. |
| 29 | Inverses and prefixes | Show g(y) = g(f(r(y))) = r(y) with each law named. | Move the shift example back beside the one-sided inverse. | Label the base, hypothesis and successor steps of the first induction. | Preserve the empty-prefix convention. |
| 30 | Splitting a finite sum | Draw the break at m and give the first suffix index. | Trim the repeated prose listing all five indices. | Explain why induction varies the suffix length while m stays fixed. | Keep the computed arithmetic example. |
| 31 | Odd squares and Cantor | Show the corner shared by the new row and column. | Move the square takeaway into the preceding solution. | Display the two implications obtained at the diagonal index. | Keep the constructed missing predicate. |
| 32 | Singletons and diagonal sets | Draw three rows for the initial segments and mark the diagonal. | Remove the repeated general conclusion about power sets. | State the domain and codomain of the singleton injection. | Retain the worked test at a itself. |
| 33 | Even numbers and matrices | Write down the two inverse calculations for doubling and halving an even value. | Move the diagonalization reminder to p. 32. | Display the row-major tuple as an actual two-by-two array. | Keep the restriction to natural entries. |
| 34 | Matrix order | Expand one coordinate of M(Nv) and label both coefficients. | Trim the narration of the repeated update once its states are displayed. | Put SP and PS beside their actions on the same input column. | Keep the basis-column challenge. |
| 35 | Reading columns and streams | Show how each of the two tests recovers two entries. | Move the rightmost-first warning beside SP and PS. | Name the stream selected by each residue in the interleaving table. | Retain the quotient and remainder columns. |
| 36 | Decoding readings | Display the identity `separate (weave p) = p` and specialize it to the example pair. | Trim the repeated description of the quotient nine. | Label which source supplies positions 18 and 19. | Preserve the two component proofs. |
| 37 | Replaying a stream | Write n = 2⌊n/2⌋ + n mod 2 in each parity case. | Cut the second general summary of recovery. | Explain which composition proves injectivity and which supplies a preimage. | Keep the distinction between input recovery and output coverage. |

## 3. Algorithms and growth

| Page | Focus | Add | Cut or move | Revise | Keep |
| ---: | --- | --- | --- | --- | --- |
| 38 | Linear search | Display the empty-list contract and the head-tail contract together. | Merge the two opening lists of algorithm questions. | State the induction hypothesis for the tail before the head comparison. | Preserve the Boolean result and membership claim. |
| 39 | Tracing a search | Mark the inspected prefix and the untouched suffix. | Move the list notation reminder to the guide. | Prove the two directions of the false-result claim on separate lines. | Keep the repeated key. |
| 40 | Chunks and growth | Show all three scan results rewritten as membership propositions. | Move the parallel-work observation to a cost note. | Display the maximum threshold and product of constants for transitivity. | Keep the directional reading of the growth bound. |
| 41 | Startup cost | Compute the failed comparison at n = 23 beside the equality at 24. | Trim the repeated threshold explanation in the phases answer. | Distinguish a working threshold for the chosen constant from a universal minimum. | Preserve the explicit 7n + 24 calculation. |
| 42 | Quadratic growth | Write n > c and n ≥ N below the witness c + N + 1. | Move the reminder on big-O notation beside its definition. | Define precisely what a comparison counts before the recurrence. | Keep the adversarial choice after c and N. |
| 43 | A tight comparison count | Give the costs for the two equal-length lists side by side. | Remove repeated descriptions of the successful prefix. | Explain why n copies of k + 1 also work at n = 0. | Preserve the separate upper bound and attainment. |
| 44 | Binary search trace | Add a column giving 8, 4, 2 and 1 candidates. | Remove one restatement of the cut at thirteen. | Distinguish the difference r−l from the inclusive count r−l+1. | Keep the three replies in order. |
| 45 | Probe budget | Show both possible next widths and the bound on each. | Refer to the previous table instead of retelling all three probes. | Rename the second exercise to describe the sufficient ten-probe guarantee. | Keep the invariant that the cut remains in range. |
| 46 | Five candidates | Mark the two survivors after the second failed probe. | Remove any suggestion of a lower bound for all search procedures here. | Link the specific failed run to the decision-tree argument on p. 154. | Keep the cost qualification on an expensive test. |

## 4. Number theory and cryptography

| Page | Focus | Add | Cut or move | Revise | Keep |
| ---: | --- | --- | --- | --- | --- |
| 47 | Divisibility | Label the multipliers in the two original witnesses. | Trim the opening itinerary through later applications. | Display the witness for a linear combination before invoking normalization. | Keep the tray example. |
| 48 | Zero and whole turns | Place the two directions of zeroDivides together. | Move the preview of binary storage below the heading. | Separate the zero-divisor case from the positive period needed for remainders. | Keep the quotient adjustment. |
| 49 | Bit order | Print the place weights directly over the digits of thirteen. | Trim repeated verbal readings of the same word. | State how the high-end padding question follows from low-first storage. | Keep the empty-word base case. |
| 50 | Padding and gcd | Give two low-first words of different lengths with the same value. | Move the need for a canonical form into a scope note. | Describe both directions of the common-divisor characterization separately. | Keep the rhythm interpretation. |
| 51 | Euclid by hand | Connect each division line to the unchanged common divisors. | Condense the candidate list for 13 into a small table. | Explain the two divisibility directions used for uniqueness. | Preserve the final zero remainder. |
| 52 | A wheel of fifteen stops | Label the row of positions with the six-stop stride. | Move the distant-time question beside the tabulated residues. | Point from the all-times statement to the successful column in the table. | Keep the distinction between time and position. |
| 53 | A schedule and eight banks | Give each figure a legend naming the base, lane and bank. | Move the clock conclusion above the bank section. | Separate the existence of one successful time from the description of every such time. | Keep the comparison of the two stride rows. |
| 54 | Comparing strides | Put the two example addresses directly above their common bank. | Shorten the repeated directions for reading the bank table. | Label the unrestricted index comparison and the bounded-lane corollary separately. | Retain the fixed eight-bank model. |
| 55 | A round-trip specification | Label the message and output types beside both maps. | Move the bank result and takeaway before the encoding heading. | Describe the theorem as a statement of recoverability and identify the precise scope of that claim. | Retain the reference to §2.3. |
| 56 | Two-stage interfaces | Diagram the source and target of each stage. | Remove repeated descriptions of the two Boolean cases once shown in a table. | Give separate captions to the round-trip example and the unused-output example. | Keep the limitation to functional correctness. |
| 57 | Paired clocks | Mark the first coincidence on a short timeline. | Move the detailed solution beside its question. | Make the units of the two residues and the combined period explicit. | Preserve the two implications in the schedule theorem. |
| 58 | The next occurrence | Display one period with its included and excluded endpoints. | Trim the last general discussion of overlapping clocks or give it an example. | Separate finding a later time from ruling out an earlier intervening time. | Keep the first-period uniqueness argument. |

## 5. Induction and recursion

| Page | Focus | Add | Cut or move | Revise | Keep |
| ---: | --- | --- | --- | --- | --- |
| 59 | A square grows | Draw the new row, new column and shared corner. | Move the compiler preview nearer the accumulator section. | Identify n as the old side length and 2n+1 as the increment. | Keep the zero-size square. |
| 60 | Four borders | Show the four corner-aligned growth steps from side 8 to 12. | Cut the blanket claim about every positive-increment sequence unless stated and proved separately. | Explain why aligning a corner changes the picture while preserving the area difference of the concentric squares. | Retain the check against 80. |
| 61 | Packs of three and five | Allow enough height for all three rows above the Figure 5.2 caption. | Move the labels 10, 13 and 16 clear of the caption. | Describe horizontal rows advancing by three. Make n ≥ 11 the condition guaranteeing n−3 ≥ 8. | Keep all three starting cases. |
| 62 | The last gap | Write 47 = 9·3 + 4·5 beside the proposed order. | Trim the reprise of the pack sizes. | Pair the impossibility of seven with the full tail starting at eight to justify sharpness. | Keep the general descent exercise. |
| 63 | Full binary trees | Draw the uneven tree and mark each tip and fork. | Move the code constructors immediately below the verbal definition. | Show how two surplus tips become one surplus after joining the roots. | Keep the one-tip base case. |
| 64 | Mirroring | Trace one asymmetric fork through two mirrors. | Move the comment on unary nodes to the balance theorem. | Separate preserving a count from recovering the ordered constructor tree. | Keep both induction hypotheses visible. |
| 65 | Repeated squaring | Tabulate each suffix exponent and returned power for base three. | Eliminate the second verbal reading of the digits 1,0,1. | Use a non-palindromic companion input to make bit order testable. | Keep the result 243. |
| 66 | An unchanged total | Label the invariant as accumulator plus three times the remaining counter. | Move the padding takeaway before the new heading. | Distinguish appending a high zero from inserting a low zero in the list representation. | Retain the state table. |
| 67 | Accumulator induction | Write the induction hypothesis with the accumulator universally quantified. | Trim the repeated trace of all four states. | Mark the substitution a ↦ a + 3 in the step case. | Keep the restart exercise. |
| 68 | An expression on a stack | Identify the stack top and the entry preserved at the bottom. | Move the warning about fixing a beside the accumulator proof. | Label the five instructions by the source subexpression each completes. | Keep the nonempty initial stack. |
| 69 | Compiling a sum | Show the intermediate stack after compiling each child. | Move the long list of constructor definitions into a labeled reference block. | State what addTop does on short stacks and why an emitted addition has two operands available. | Keep arbitrary suffix k in the theorem. |
| 70 | Reordering additions | Display the two programs for the same operands. | Trim the repeated statement about an empty suffix. | Identify the exact equality of natural sums that justifies swapping the children. | Keep the general-stack lesson. |

## 6. Counting

| Page | Focus | Add | Cut or move | Revise | Keep |
| ---: | --- | --- | --- | --- | --- |
| 71 | Pairs of choices | Include an input with a repeated label and count its output occurrences. | Move the general checklist on repetitions beside this example. | State exactly when a list length can be read as a count of distinct pairs. | Keep the product rule for lists. |
| 72 | Exchanging two stages | Show the first two outputs after reversing the choice order. | Shorten the repeated numerical product calculation. | Separate equality of lengths from equality of ordered lists. | Keep the case of no available cuts. |
| 73 | Occupancy overload | Give the number of boxes and capacity beside each numerical example. | Move the exact-fit question next to the bound it tests. | Mark the strict inequality feeding the induction on the tail. | Keep the empty-list case. |
| 74 | Capacity equality | Place 12 and 13 objects in neighboring examples with four boxes. | Remove the repeated description of the same full configuration. | State the implication used in the contrapositive and count empty boxes explicitly. | Keep the threshold r + 1. |
| 75 | Forgetting order | Display the recurrences for P and C next to the definitions. | Let the table carry the list of all six orders without repeating it in prose. | Label each row as one committee and each column as an ordering. | Keep the empty-selection boundary. |
| 76 | The ordering factor | Derive the auxiliary relation on p. 77 before invoking the second invariant. | Cut the vague assurance that the algebra follows by induction. | Separate feasible extensions from k > n, where the count vanishes. | Retain the 210-to-35 calculation. |
| 77 | Extending a selection | Classify a proposed new candidate as already used or still available. | Move the auxiliary counting identity into the preceding proof. | Explain how j forbidden choices for each ordered prefix contribute jP(m,j). | Keep the empty order and impossible demand. |
| 78 | A whole Pascal row | Mark the two shifted copies of the previous row and the zero outside each end. | Trim the repeated explanation of the cover question. | Say precisely where a product term contributes to the coefficient of a given degree. | Keep row zero and the total column. |
| 79 | Summing the boundary | Evaluate the final cover row as 2⁷ = 128. | Move the boundary argument directly before its use in the full row sum. | Show the substitution into the shifted sum, including the vanished entry. | Keep the six-element example. |
| 80 | Separator words | Label the illustrated word as occupancies (2,0,3). | Move the positive-occupancy reduction beside its exercise. | Fix b as the number of bars throughout and write b+1 for trays. | Keep adjacent bars and both end cases. |
| 81 | Five tiles, two bars | Map one chosen pair of separator positions back to its allocation. | Trim the repeated count of the seven slots. | Distinguish the equality of recursive counts from the inverse maps proved on p. 83. | Keep the result 21. |
| 82 | Positive occupancies | Give the minimum feasible tile total before removing one per tray. | Move the introduction of the encoding functions beside their workshop heading. | Use one convention for tray count through the transition to the encoded word. | Keep the direct two-tray argument. |
| 83 | Two inverse identities | Run an example with two adjacent bars through both compositions. | Move the helper lemma immediately before its first use. | Identify the induction variable for recovering trays and the different one for recovering the word. | Keep both inverse directions. |
| 84 | Inventory and masks | Give the bars and tiles of a short word beside its list of counts. | Move the inventory result back with the encoding workshop. | Define a position as the identity of an item before introducing masks. | Retain the equal-label warning. |
| 85 | Which masks occur | Show the length-two output in two blocks grouped by leading bit. | Trim the second narration of the same four masks. | Label the forward and reverse directions as soundness and coverage. | Keep the length argument separate. |
| 86 | Distinct masks | List the four masks that omit one position each. | Move the repeated two-block argument into a shared lemma. | Explain why coverage and the length calculation alone need a distinctness argument. | Keep the explicit no-repetition proof. |
| 87 | Two disjoint blocks | Show where distinct leading labels exclude equality across blocks. | Move the general lemma before its Boolean instance or mark it as a generalization. | Introduce unordered job pairs with one two-job example before summing conflicts. | Keep tail equality as the within-block argument. |
| 88 | Merging workloads | Tabulate internal pairs in each group and the cross term. | Trim the second description of the group sizes. | Display the subtraction-free identity used for the closed form. | Keep the separate counting argument. |
| 89 | Moving one job | Give a numerical improving move and a difference-one tie. | Remove the detached generic statement on list lengths here. | Name the starting loads a+1 and b so that a counts the neighbors left behind. | Keep the strict inequality b < a. |

## 7. Discrete probability

| Page | Focus | Add | Cut or move | Revise | Keep |
| ---: | --- | --- | --- | --- | --- |
| 90 | Complementary weight | Draw the partition of a positive total t into a and t−a. | Defer the discussion of conditioning to §7.2. | State which bounds make a rational quotient a probability. | Keep exact rational arithmetic. |
| 91 | Two dice and rescaling | Show which 11 ordered pairs remain after the 25 no-six outcomes are crossed out. | Avoid repeating the definition of a share for both exercises. | Distinguish the arithmetic equality in disjointSum from the disjointness needed to count a union. | Keep the positive rescaling factor. |
| 92 | An empirical event | Use a three-entry list with one repeated value and compute both hit counts. | Trim the general probability preamble once the sample positions are labeled. | Explicitly connect bounded to unitInterval via rational coercion and a nonempty sample. | Keep the partition proof. |
| 93 | Conditioning | Outline the column whose total becomes the denominator. | Move the four cell expressions into the table only. | Give b > 0 its own line in the equivalence and explain the case b = 0. | Keep the complete marginal totals. |
| 94 | A conditional die roll | Highlight the three possible conditioned outcomes and the two successes. | Trim the repeated ordinary die description. | Identify the positivity needed to condition on the complementary event. | Keep the disjoint positive-event contradiction. |
| 95 | Feasible tables | Show how each of the four inequalities corresponds to one cell. | Move the table feasibility conclusion before the sorter story. | Label the two different conditioning populations in the 10,000-item table. | Keep all four counts and both totals. |
| 96 | Bayes and base rates | Explain the scale change from 90/585 to 18/117 by division by five. | Trim the second derivation of the same joint weight. | Separate the rational identity from its reading for valid, positive marginals. | Keep the changed-prior exercise. |
| 97 | When no flag occurs | Compare zero genuine flags among some flags with an empty denominator. | Move the conditional-probability reminder before the workshop. | State r > 0 before cancellation in noNews. Label the empty case by the number of flags. | Keep the optional return value. |
| 98 | Weighted sums | Expand the head contribution in the induction step. | Move probability normalization next to the definition of Law. | Mark the missing normalization hypothesis in linear as intentional and relate this to the opening paragraph. | Keep the two-point example. |
| 99 | Bernoulli variance | Display p(1−p)² + (1−p)p² and factor it. | Trim the general reminder about averaging distinct values. | Name the changing joint weight in each of the three fair-bit models. | Keep the common marginal probabilities. |
| 100 | Mean of the sum | Place 2j + a + b − 2j = a + b beside the general weighted sum. | Move the opposite-bit solution nearer the same-bit case. | Separate the shared mean from the different possible spreads. | Keep the example with exactly one success. |
| 101 | Covariance correction | Evaluate j−ab for the three fair-bit examples and show the factor two in the variance. | Replace the repeated feasibility paragraph with a link to p. 95. | State the second-moment calculation before subtracting the square of the mean. | Retain the distinction between dependence and fixed marginals. |

## 8. Advanced counting techniques

| Page | Focus | Add | Cut or move | Revise | Keep |
| ---: | --- | --- | --- | --- | --- |
| 102 | Square or domino | Draw the empty strip as a valid object of width zero. | Shorten the preview of the later generating series. | Label the remaining widths after removing the first tile. | Keep the two possible first pieces. |
| 103 | Five tilings | List the three square-first and two domino-first words of width four. | Trim the repeated recursive count once the words are shown. | Separate positivity of the count from completeness of the generator. | Retain both initial values. |
| 104 | Growth and legality | Write the constraint on the sum beside the permitted piece widths. | Move the declaration of Legal to the first line of the workshop. | Explain why the equal initial counts prevent strict growth from zero. | Keep the distinction between an empty list and a list containing the empty word. |
| 105 | Exact enumeration | Label the two directions of exactTiles and the two small widths. | Move the generic note on series away from this proof. | Explain why a positive-width legal word has a head and why each allowed head makes the tail shorter. | Keep the explicit membership equivalence. |
| 106 | No duplicates | Link the two prefixed lists to distinctBlocks on p. 87. | Move the characteristic polynomial to the start of the next problem. | State how different heads ensure disjointness and equal heads recover the tails. | Preserve the distinction between integer discovery and a natural-valued recurrence. |
| 107 | Checking a formula | Place the two multipliers for each root in adjacent columns. | Trim the second reading of the target equation in prose. | State how two successive equalities give the next equality without negative naturals. | Keep the direct substitution check. |
| 108 | Two initial conditions | Display the failed equation for initial data 1 and 0. | Move the merge-level table below the definition of its budget. | Separate nonexistence for one pair of initial values from nonuniqueness with only one initial value. | Keep the geometric sequences with different second terms. |
| 109 | A budget for sixteen | Give the four summands 8 + 12 + 14 + 15 = 49. | Remove repeated descriptions of the merge levels. | Call the lower bound a bound on the recurrence, avoiding a claim about every execution. | Retain the subtraction-free exact identity. |
| 110 | Coefficients and growth | Write N = 2ʰ and log₂N = h beside the upper and lower bounds. | Move the series definitions below a clear topic break. | Separate the h ≥ 2 condition from the bound holding at all heights. | Keep the restriction to equal halves. |
| 111 | A formal geometric series | Write its first four coefficients and their shifted multiples. | Trim repeated descriptions of the constant coefficient. | Identify the predecessor multiplied by r before subtracting at each successor index. | Keep the negative-r example. |
| 112 | Recovering coefficients | Show cumulative(n+1)−cumulative(n) = a(n+1). | Move the final reminder on the factor operation beside its definition. | Distinguish uniqueness of the recovered sequence from checking a proposed one. | Keep the transition to pointwise counting. |
| 113 | Correcting double counts | Give the four possible truth pairs and their contributions to each side. | Shorten the repeated list description. | Identify the repeated entries by position to explain why each contributes separately. | Keep the union-plus-intersection identity. |
| 114 | Three tests | Tabulate contributions for zero through three passing tests. | Move the general summation comment before the schedule application. | Show exactly how the triple overlap repairs the three pairwise subtractions. | Keep the count of failures. |
| 115 | One shared day | Mark day 15 as a simultaneous event on a calendar. | Remove one restatement of the two periods. | Specify that indexing runs from day 1 through day n and justify the quotient jump at a multiple of three. | Retain the eight free days. |
| 116 | Tilings as a series | Label the shifts by one and two positions in the cancellation table. | Move the least-common-multiple observation into the schedule conclusion. | Show how both initial coefficients survive or cancel before the recurrence starts. | Keep the coefficientwise interpretation. |
| 117 | The seventh coefficient | Write the first eight terms with indices starting at zero. | Trim the repeated account of the two starting ones. | Translate op t = delta into the coefficient identity for multiplication by 1−x−x². | Preserve the reconstruction exercise. |
| 118 | Cutting a strip | Draw a cut after m+1 cells and mark the domino that crosses it. | Replace the ambiguous phrase about cutting between pieces, since a tile may cross the cut. | Show the two remaining lengths in the crossing case and identify the recurrence used by Lean. | Keep the independent choices on each side. |
| 119 | From objects to coefficients | Connect exactTiles, distinctTiles, size and coefficientCount in order. | Remove the detached generic note on merge budgets from this page. | Explain the cast from natural generator counts to integer coefficients and its compatibility with addition. | Keep the equality at every width. |

## 9. Relations

| Page | Focus | Add | Cut or move | Revise | Keep |
| ---: | --- | --- | --- | --- | --- |
| 120 | An active vertex | Draw a symmetric edge and its return, making the resulting diagonal visible. | Delay the component-order preview until the closure section. | State precisely what witness places a vertex in the support of the relation. | Retain the distinction between active and isolated points. |
| 121 | A failed chain | Mark the two unit steps and the missing length-two relation. | Trim the repeated explanation of reversing inequalities. | Separate the example refuting transitivity from the one refuting global reflexivity. | Keep the isolated-point example. |
| 122 | Joining projections | Use matching marks for the original rows that produce one extra row. | Remove the duplicate verbal enumeration of the table. | Write the functional dependency beside the direction in which it identifies a witness. | Keep the two spurious combinations in view. |
| 123 | A fabricated row | Show both full supporting Boolean triples. | Move the comment on duplicate rows to the definition of the table model. | Mark the coordinate identified when the middle column determines the first. | Keep the failed membership test in Lab. |
| 124 | Boolean composition | Display a tiny two-step matrix with an indicated intermediate vertex. | Shorten the reprise of ordinary matrix multiplication. | State that matrix entries ask whether a witness exists. Label the reversed factors in transpose. | Keep rows as starting states. |
| 125 | Two intermediates | Draw x → u → v → z with the two possible groupings. | Move the row convention reminder up beside the calculation. | Show the witness order before and after reassociation. | Keep the successor example. |
| 126 | Least closure | State the precise three assumptions on the containing relation S. | Trim the duplicate description of a single transfer. | Distinguish containment in every such S from the separate proof that trips themselves compose. | Preserve the stationary case. |
| 127 | Equivalence classes | Name a shared element and draw both relations to it. | Move the no-decrease application to the end of the walk argument. | Mark exactly where symmetry changes the direction needed for transitivity. | Keep the two implications of overlap. |
| 128 | Coarsening labels | Give a pair of different clock readings merged by a second, coarser label. | Trim the repeated definition of equality of labels. | Show why applying g preserves equality and why the reverse needs more information. | Keep the calculation for 29. |
| 129 | Two resources | Mark which job supplies each coordinate of the join (4,5). | Move the simultaneous-use warning beside the table. | Specify that the machine needs to handle either job individually. | Keep the separate proof of the order laws. |
| 130 | A least machine | Flag the new pair (6,4) and (2,9) as a second data set. | Remove the second verbal account of incomparable coordinates. | Split the universal test into being an upper bound and lying below every other upper bound. | Retain the contrast with simultaneous resource use. |
| 131 | Round trips | Draw u → x → y → v and the reverse change of representatives. | Move the collapsed-room description next to the definition of mutual reachability. | Mark reflexivity and transitivity as the assumptions behind the component model. | Keep the floor example. |
| 132 | Component labels | Display Ticket R x applied to a test point z. | Trim the repeated room analogy after the predicates are defined. | Explain why equality of labels is proved pointwise by two implications. | Keep the return route in reverse order. |
| 133 | Ordering components | State the carrier explicitly as labels arising from actual vertices. | Move the chapter-wide qualification next to componentOrder. | Explain why evaluating equal tickets at y yields both trips and where reflexivity is needed. | Keep the comparison with the original relation. |

## 10. Graphs

| Page | Focus | Add | Cut or move | Revise | Keep |
| ---: | --- | --- | --- | --- | --- |
| 134 | From reports to edges | Put the original arrows and the resulting undirected edges in adjacent columns. | Move the preview of weighted potentials to the route section. | Separate symmetrization from the explicit exclusion of self-reports. | Retain arbitrary input reports. |
| 135 | Minimality | Tabulate the two directed reports involving 7 and 8. | Trim the second explanation of the same reverse inequality. | Distinguish the role of symmetry in minimality from the loop exclusion in the model. | Keep the restriction to distinct endpoints. |
| 136 | The odd cycle | Increase the plot height so vertices D and E clear the caption. | Move the five-cycle caption below the lowest vertex with a visible gap. | Identify the final conflicting edge in the five-cycle caption. | Keep the example with no diagonal edges. |
| 137 | Five steps | Point from each pair of edges to one use of twoMoves. | Trim the second statement of the triangle obstruction. | Separate the five-edge closed walk proved here from a general odd-cycle characterization. | Keep the inherited assignment for subgraphs. |
| 138 | Permuting labels | Show the full two-by-two arrow relation before and after swapping labels. | Move the inverse laws directly beside their respective maps. | Remind the reader to permute the same labels on rows and columns. | Keep the reflection example. |
| 139 | Loops under relabeling | Write the diagonal equivalence and negate both sides to describe absence of loops. | Move the cut introduction after the isomorphism takeaway. | Label the order of the two inverses used to undo a composite. | Keep the warning about matching a few invariants. |
| 140 | A closed set | Mark stations 1, 3 and 5 on the positive route. | Trim the duplicate description of a first exit. | Show the induction on a walk as a membership claim about its final vertex. | Retain the zero-step case. |
| 141 | A separating cut | Explain why the target is excluded by its stationary walk. | Move the four-arrow data to a visually separate section. | Distinguish the existential cut defined by unreachability from a directly testable parity cut. | Keep the failed route from 1 to 4. |
| 142 | An Euler trail | Draw the four arrows and number their traversal order. | Move the general Hamilton-cycle convention to the incompatibility proof. | Distinguish the list of destinations from the full vertex list that includes the starting point. | Keep the Hamilton path 1 → 0 → 2. |
| 143 | Incompatible lengths | Write the incompatible tail lengths four and two side by side. | Move the general note on repeated starts below the particular contradiction. | Make the switch to weighted edges explicit and define a potential before its code. | Keep the scope tied to the four-arrow graph. |
| 144 | A feasible potential | Check the three edge inequalities in a small table. | Trim the repeated description of the route through 1. | Explain how adding successive inequalities cancels the intermediate potential. | Retain the zero-cost terminal step. |
| 145 | Optimality and plane counts | Place the route cost 7 and its lower bound on one line. | Move the first plane-count figure below the explanation of the outer face. | State that Counts records allowed numerical moves. A drawing needs a separate realization argument. | Keep the two constructors for growing counts. |
| 146 | The Euler invariant | Show the intermediate triples leading from a point to the closed triangle. | Remove any unqualified leap from this induction to general plane drawings. | Label 3f ≤ 2e as an extra assumption and state the resulting inequality without natural subtraction. | Keep both move checks. |
| 147 | Numerical obstructions | List the incompatible inequalities for each of the two proposed triples. | Move the coloring definition after a clear end to the count argument. | Describe each conclusion conditionally on the count derivation and the stated boundary bound. | Keep the scope warning on geometry. |
| 148 | Three slots | Tabulate the first six jobs and their slot residues. | Trim the repeated triangle proof by linking to twoMoves. | Separate the finite obstruction for jobs 0,1,2 from the schedule for all natural indices. | Keep the exact conflict distances. |
| 149 | From slots to handshakes | Write one loop twice in the list of endpoints. | Move the renaming result beside the coloring construction. | Mark the transition from a simple conflict relation to a multigraph stored as a list. | Keep the precise multiplicity condition on the roster. |
| 150 | An endpoint contribution | Write out the full endpoint list of the loop and the two parallel edges. | Trim the reprise of the general degree definition. | Explain how the increment in bump depends on the number of copies of x in the roster. | Keep the explicit sample degrees. |
| 151 | Degree parity | Mark where the roster hypothesis is inherited by the tail. | Remove the generic geometric scope line here. | Explain why the two contributions still add two when both endpoints coincide and why thirteen is impossible. | Keep the caveat on isolated vertices. |

## 11. Trees

| Page | Focus | Add | Cut or move | Revise | Keep |
| ---: | --- | --- | --- | --- | --- |
| 152 | Three types of node | Draw a leaf, a unary link and a binary fork. | Move the later network preview below the structural definitions. | Explain how the added unary constructor changes the class of trees from §5.3. | Keep the comparisons with structural induction. |
| 153 | Leaf surplus | Tabulate the changes in leaf and fork counts under a unary link. | Remove the second description of the same uneven tree. | Show how a fork adds one internal branching node while summing child leaves. | Keep the separate edge-count exercise. |
| 154 | Binary interviews | Allow enough height for all four leaf labels above the caption. | Move the caption below the leaves and the parent-chain note to §11.4. | Match the drawing to the two-question example. Reserve depth four and twenty cases for the exercise on p. 156. | Retain the warning that a long unary chain adds no leaves. |
| 155 | Three verdicts | Draw the early leaf on the yes branch and the two later verdicts. | Trim the second reading of the budget assumption. | Explain why the inductive step reduces the remaining budget for both children. | Keep the asymmetrical interview. |
| 156 | Twenty cases | Make the comparison 16 < 20 ≤ 32 visible. | Move the traversal definitions below the end of the sharpness argument. | Distinguish a tree with enough leaves from a realizable interview with the permitted questions. | Retain the complete-tree construction. |
| 157 | Traversal orders | Draw both differently shaped trees producing the same inorder sequence. | Let one labeled diagram replace the repeated verbal list of children. | Show how reversing a concatenation exchanges the two subtree orders. | Keep the three readings of one tree. |
| 158 | Reflection and parents | Trace the root label through the reversal of the inorder list. | Move the parent-chain heading after the traversal summary. | Explain why the proof uses constructor positions even when labels repeat. | Retain the double reflection. |
| 159 | Decreasing ranks | Add a diagram of a decreasing chain whose proposed links must still be checked in the graph. | Trim the unrelated scope clause about optimization on a triangle. | Identify the extra condition that every nonroot parent is adjacent. Termination alone supplies a chain of selected parents. | Keep the induction on a rank bound. |
| 160 | A predecessor certificate | Display adjacency and decrease as separate columns for x = 1,2,3. | Move the finite-graph count into a separately qualified corollary. | State the assumptions required for distinct selected edges and explain the role of excluding a two-cycle. | Keep lineClimb on arbitrary natural inputs. |
| 161 | A weighted triangle | Restore the missing lower-right station marker in Figure 11.5. | Trim the repeated explanation of the two edges of cost seven. | Label the three edge costs consistently with the Omit constructors. | Keep both optimal choices visible. |
| 162 | Comparing three trees | List the three totals a+b, a+c and b+c beside the choices. | Trim the duplicate arithmetic for the tied maxima. | Separate the weak inequalities guaranteeing optimality from strict ones guaranteeing uniqueness. | Keep the cancellation proof. |
| 163 | One optimum and prefix codes | Give an example with a strict maximum beside the tied case. | Move the general graph caveat to the end of §11.5. | Specify that a codeword ends at a leaf and a branch consumes exactly one bit. | Keep the transition from paths to bit strings. |
| 164 | Filling slots | Label each codeword by its depth and contribution at budget three. | Move the inadequate-budget example immediately after the equality condition. | State why the exact filling theorem requires the budget to reach every leaf. | Keep the short-budget test. |
| 165 | Capacity at every depth | Work the fractional sum for the previous example. | Trim the generic scope statement on parent networks. | Distinguish the upper bound for any budget from the equality after all leaves fit. | Keep the zero-budget branch case. |

## 12. Boolean algebra

| Page | Focus | Add | Cut or move | Revise | Keep |
| ---: | --- | --- | --- | --- | --- |
| 166 | Functions on two bits | List the four input pairs in the same order used by the extensionality proof. | Move the longer adder preview below the one-bit illustration. | Explain how checking the four cases gives equality of the functions. | Retain the truth-table convention. |
| 167 | Unary maps | Give a small table matching each output pair to a unary function. | Trim the repeated enumeration of diagonal rows. | Mark the two off-diagonal entries forced to agree by symmetry. | Keep the equality detector. |
| 168 | Selecting a branch | Write the two restrictions f(false,y) and f(true,y) beside the selector. | Move the redundant-input comment beside its exercise. | Trace one fixed y through both choices of the selector. | Keep the exclusive-choice example. |
| 169 | Eliminating an input | Highlight the unique matching minterm for one concrete pair. | Remove the unconditional claim about savings in a decision diagram unless a size model is supplied. | State the agreement of the two restrictions for every remaining input. | Retain the full normal-form proof. |
| 170 | A NAND basis | Draw the shared intermediate gate and label its output t. | Move the 1+1 trace to the worked example. | Read the output columns as low + 2·carry. State which basic gates the basis theorem constructs. | Keep all four input rows. |
| 171 | The low bit and carry | Give a row for each of the three possible numerical totals. | Trim the repeated truth-table narration for equal inputs. | Separate the Boolean XOR identity from the natural-valued conservation law. | Keep the evaluation of t at input 11. |
| 172 | Gate simplification | Outline the overlap at yz = 11 with a non-color marker. | Move the general optimization warning after the example. | Explain the column order 00, 01, 11, 10 by its one-bit changes. | Keep the two cases for x. |
| 173 | An essential input | Place two evaluations differing only in x side by side. | Trim one repetition of the setting y true and z false. | Separate necessity of a particular term here from dependence of the function on x. | Keep the limitation on claims of minimum cost. |
| 174 | The carry chain | Show the incoming and outgoing contributions as c and 2c′ in the local identity. | Move the empty-word convention next to the recursive definition. | Label position zero as the least significant bit. | Preserve the three-step carry table. |
| 175 | Long addition | Record the final carry as the next place value in the output. | Trim the verbal repetition of the two carry steps once the final bit is displayed. | Highlight the arbitrary incoming carry in the induction hypothesis before applying it to the tail. | Keep the all-length correctness result. |
| 176 | Adding one | Show the two evaluations of correct with incoming bits true and false. | Combine the nearly identical ripple theorem and takeaway paragraphs. | Explain why including the last carry avoids truncating the numerical result. | Retain the strengthened induction lesson. |

## 13. Models of computation

| Page | Focus | Add | Cut or move | Revise | Keep |
| ---: | --- | --- | --- | --- | --- |
| 177 | What counts as a word | Give the alphabet, empty word and concatenation with one example each. | Shorten the simultaneous preview of all three machine models. | State what counts as a derivation and which operations build a new one. | Keep the question about information retained after a prefix. |
| 178 | Pairing parentheses | Place the two derivation trees for nested and adjacent pairs side by side. | Cut the second verbal account of two applications of wrap. | State that parity is a necessary test and give a failed converse example. | Keep induction on the derivation. |
| 179 | A stateful transducer | Mark the starting bit separately from the input sequence. | Move the odd-length contradiction back beside the grammar exercise. | Label whether each emitted bit records the state before or after processing the corresponding input. | Preserve the change-bit trace. |
| 180 | Recovering a signal | Display p XOR (p XOR x) = x beside the changing state. | Trim the repeated account of the unchanged low input. | Explain how the recovered x supplies the initial parameter of the next recursive call. | Keep length preservation as a separate exercise. |
| 181 | A hidden initial bit | Put the two one-symbol runs with equal outputs side by side. | Move the warning about unknown initial state before the recognizer introduction. | Name the state at the boundary between the two concatenated runs. | Keep the dependence on the given starting state. |
| 182 | An invisible prefix | Tabulate the state after each of the four symbols. | Remove a repeated description of toggling twice. | Require the two prefix runs to end at the same state before appending the same suffix. | Retain the general suffix argument. |
| 183 | Pairing recognizers | Show a synchronized state pair after each input in the example. | Move the reachable-state estimate into a finite-case note. | Separate the general simulation equation from the finite product cardinality bound. | Keep parity and last bit as different tests. |
| 184 | Changing the acceptance test | Write the two predicates on the same final state pair. | Trim the duplicated simulation argument in the union case. | Clarify that the transition function is unchanged when acceptance changes. | Keep the transition to tapes with integer indices. |
| 185 | Writing one cell | Draw coordinates −1, 0 and 1 before and after the crossing. | Move the reminder about undoing writes beside the two-step exercise. | Specify whether the tape write happens at the old or the new head coordinate. | Retain the unchanged-cell assertion. |
| 186 | Returning home | Trace both writes and mark the first value that survives. | Move the tape scope note before the recognizer problem. | Label the collision in Figure 13.R as a hypothetical equality of prefix states. | Keep the common suffix 11. |
| 187 | Separating suffixes | List the zero count and one count in each of the two test words. | Trim the repeated numerical reading of four against six. | Distinguish the language of all balanced counts from the ordered block words used as witnesses. | Preserve the if-and-only-if test for blocks. |
| 188 | The assumed collision | Display the map from a prefix length to the resulting state. | Move the generic transducer scope note off this capstone. | Mark the collision hypothesis as pending until E.4 and link the unconditional result in E.6. | Keep the dependence of the suffix on the pair of lengths. |

## 14. Mathematical toolkit

| Page | Focus | Add | Cut or move | Revise | Keep |
| ---: | --- | --- | --- | --- | --- |
| 189 | Toolkit map | Link each appendix to the first lesson where it is used. | Merge the two overviews of arithmetic conventions. | List comparability, irreflexivity and strict preservation separately before cancellation. | Keep the distinction among arithmetic types. |
| 190 | A strict map | Label the two possible strict orderings of unequal inputs. | Move the logarithm note to Appendix B. | Explain how a strict inequality becomes impossible after substituting equal outputs. | Retain the affine example. |
| 191 | Offsets and bit lengths | Display the two equal truncated differences side by side. | Move the abstract-law reminder before the appendix break. | Identify the positive-input restriction for the bit-length formula. | Keep the table of powers of two. |
| 192 | Binary intervals | Mark 1023 and 1024 on adjacent half-open intervals. | Trim the repeated prose reading of both endpoints. | Label floor logarithm and bit length separately to account for the extra one. | Retain the doubled inequalities. |
| 193 | A register invariant | Show the register before and after reading one high-first digit. | Move the last unsigned-width comment to the previous solution. | Distinguish the initial seed contribution from the numerical value of the word. | Keep an arbitrary initial register. |
| 194 | Pausing a register | Write 3 → 7 → 14 → 29 with the input bit over each step. | Trim the second description of the same trace. | Explain why the suffix length supplies the exponent when joining two words. | Keep the arbitrary register in resume. |

## 15. Further proofs

| Page | Focus | Add | Cut or move | Revise | Keep |
| ---: | --- | --- | --- | --- | --- |
| 195 | Further proofs | Include strong induction in §5.2 among the explicit prerequisites for E.1. | Merge the two previews of the closing automaton argument. | Explain the E numbering and list the six extension topics together. | Keep the prerequisite guidance. |
| 196 | A prime divisor | State why the smaller divisor remains at least two in the induction branch. | Remove the unrelated scope sentence on finite machines. | Use the equality 721 = 7·103 to distinguish a new prime divisor from primality of the whole number. | Preserve the composite example. |
| 197 | Beyond any bound | Display the contradiction that a shared divisor of N! and N!+1 divides one. | Trim the second account of the finite-list argument. | Indicate how a maximum of a nonempty finite list would supply the forbidden bound. | Keep the positive factorial step. |
| 198 | A weighted Pascal row | Expand the partial polynomial through k = 2 to reveal the powers of y. | Move the numerical cube after the notation for both indices. | Name the row index n and the partial-degree index k separately. | Retain the explicit numerical terms. |
| 199 | Completing a row | Write out the term containing C(n,n+1) before it vanishes. | Combine the theorem summary and the takeaway where they repeat the same expansion. | State the natural-number domain of the formal result and identify the diagonal k = n. | Keep the specialization to Pascal totals. |
| 200 | Fibonacci indices | Align widths 0,1,2,3 with F(1), F(2), F(3), F(4). | Move the repeated tiling introduction into a backward link. | Mark the two base cases and the parameter held fixed in the addition proof. | Keep the stated convention F(0) = 0. |
| 201 | A split and a rectangle | Draw the crossing domino for the split into lengths three and four. | Trim the repeated numerical statement of the split. | Explain where the new square is attached in the successive Fibonacci rectangles. | Preserve the odd-index specialization. |
| 202 | Closing a gap | Keep both label rows inside the shaded area of Figure E.4. | Move the caption clear of the lower circles and the words “New label”. | Separate the shift n ↦ n+1 in the tiling identity from the deletion of label 2 below. | Retain the before-and-after labels. |
| 203 | Compressing labels | Tabulate the images of labels below and above the omitted value. | Trim the repeated enumeration of the same four labels once tabulated. | State why both surviving inputs must differ from the deleted label and how the mixed case separates them. | Keep the smaller codomain bound. |
| 204 | A finite collision | Show the index shift back from the compressed problem to the original sequence. | Move the empty-domain warning beside the base case. | Distinguish natural-label equality from equality in Fin n and name the conversion. | Keep the impossible n = 0 case explicit. |
| 205 | Which end comes first | Place the weights over 110 in each convention and compare six with three. | Trim the repeated description of the register steps. | Show how reversal moves the original head to the final update. | Keep a word changed by reversal. |
| 206 | An input adapter | Give a trace from high-first input through reversal to the low-first decoder. | Move the general advice on interfaces after the concrete adapter equation. | Label the two decoder names by section to avoid conflating their definitions. | Keep the double-reversal step. |
| 207 | A short failing input | Draw the n+1 zero prefixes including the empty one. | Move the acceptance decision below the collision construction. | Label i < j ≤ n and the common suffix directly in the word table. | Preserve both candidate lengths. |
| 208 | The one-state case | Show which of the empty word and a single zero fails for each acceptance choice. | Trim the second invocation of the collision theorem in the prose. | Distinguish the unrestricted impossibility result from the stricter length bound asked next. | Keep the requirement of a starting state. |
| 209 | The length bound | Display 2i < i+j < 2n under i < j ≤ n. | Combine the final two summaries of the quantifier order. | Write the universal machine choice before the existential word and identify how acceptance selects the latter. | Keep the return to §1.5. |

## Verification and subject index

| Page | Focus | Add | Cut or move | Revise | Keep |
| ---: | --- | --- | --- | --- | --- |
| 210 | Reproducing the checks | Give the source revision, expected count of 395 and the meaning of the axiom report. | Remove the duplicate command list from the opening paragraph. | Label the commands as applying to the downloaded standalone project and explain the separate replay step. | Keep the four resource links. |
| 211 | Subject index A–F | Add an entry for counterexample pointing to the reversed implication. | Consolidate the two compiler titles under a primary term with a cross-reference. | Indicate that the links land at lesson starts, including for results on a later page. | Keep the specific collision and finite-state entries. |
| 212 | Subject index F–S | Cross-link the two pigeonhole entries at pp. 73 and 202. | Consolidate the duplicate left-inverse headings with a see-also reference. | Distinguish the plane counting model from the particular graph problems and mark the triangle restriction. | Preserve the entries on dependence and independence. |
| 213 | Subject index S–W | Add a route back to the opening Pascal question and its two proofs. | Move a few S entries from the previous page to balance the final columns. | Add synonyms for strict growth, word order and witness dependence with lesson destinations. | Keep the separate truth-table and quantifier-order links. |
