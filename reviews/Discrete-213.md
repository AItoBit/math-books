# Discrete Mathematics with Lean 4

## Editorial review of the second edition

**December 2026 · 213 physical pages · English edition**

The strongest teaching sequence begins with a simple game on p. 12. Who chooses first? The question returns in the growth estimate on p. 40 and becomes the key to the finite-state lower bound on p. 209. Make that thread visible in the reading guide. It gives students a reason to remember the order of quantifiers long after the first logic exercises.

**Scope of the review** covers the printed mathematics, the correspondence apparent in the displayed Lean statements, navigation, examples, diagrams and exercise design. The page numbers below refer to the current PDF before any reflow. The source is the [second-edition PDF](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf), Git blob 771955aab95d16ace967acc860040253db75b9e9. This review does not certify a fresh Lean build.

The extracted text contains **188 distinct exercise identifiers**, each matched to a numbered solution, and **188 hint labels**. The PDF has 113 outline entries. Keep the paired exercises and the links back from solutions. Distinguish a missing explanation from a missing exercise when planning revisions.

## Corrections to make first

1. **Restore legibility.** Rendered pages 61, 136, 154 and 202 show diagrams covering their captions. Reserve the actual drawing height, including the lowest node, then place the caption with a clear gap. Recheck all four across print and narrow screens. On p. 61 the +3 progression runs across each row. On p. 154 the diagram uses two questions while the caption discusses depth four.
2. **Correct two instructions.** On p. 24 the suggested choice S belongs to the forward direction of the displayed equivalence. On p. 69 the instruction none denotes addition. A missing stack operand is a different condition and addTop leaves an undersized stack unchanged.
3. **Name what Lean proves.** On p. 17 a proof of evenness and a computation of the specific multiplier answer different questions. On pp. 108–110 the recurrence measures a budget. A full cost bound for a working merge sort requires a link to its implementation. On pp. 145–147 the derivation is about count triples. Include a separate geometric argument before asserting coverage of all plane embeddings.
4. **Give each page its own scope.** The same chapter-wide sentence appears on many pages even when the objects differ. For example, p. 159 needs the assumptions on ranks and parent edges, while p. 165 needs the full-branching code-tree hypothesis. Keep the short local warning and place chapter-wide conventions at the opening.

5. **Repair the return links.** The [exercise navigation table](discrete/edition-2-audit.md) lists 32 links to answers and eight links back to questions that reach a different page from the numbered item. Exercise 1.1.2 on p. 6 is an immediate test. Its solution begins on p. 7. Use the complete exercise identifier in each destination.

## A fuller undergraduate course

**First priority for depth.** Develop one running graph example across traversal, connected components, breadth-first search, shortest paths and spanning trees. On pp. 139–145 a path or a potential can certify an answer. Add an algorithm that produces the answer and prove its invariant, termination and cost. Extend the triangle example on p. 161 to a cut lemma and a general exchange proof for a minimum spanning tree.

**Second priority for breadth.** Add matching and Hall’s theorem after bipartite graphs, a counting proof by double counting incidence pairs after p. 151, and finite random variables with conditional expectation and a variance bound after p. 101. In computation, extend the product construction to language closure, equivalence of states and minimization. Introduce each extension through a small example whose tempting generalization fails.

**Practice design.** Keep the two existing exercises per lesson. At each chapter end add an unsignposted transfer problem, a false claim to repair and a mixed review retrieving one earlier result. Give each a first hint, an optional stronger hint, a full English solution and a named Lean statement. In print, place these solutions after the entire set. In the reader, expose each hint separately.

**Release check.** Rebuild the printed and web versions from the same statements. Match every numbered result to its complete Lean type and axiom report, including declarations used for examples. Check all reciprocal exercise links after pagination, render each diagram at normal and enlarged size, and test the download instructions with a clean copy of the exact archived project.

## Page guide

Read **Add** as new teaching material, **Trim** as a proposed cut or relocation and **Revise** as a specific correction or change in presentation. A suggestion to expand a proof describes work for the next edition.

[p. 1](#orientation) Orientation · [p. 5](#1-logic-and-proofs) 1. Logic and proofs · [p. 23](#2-sets-functions-and-matrices) 2. Sets, functions and matrices · [p. 38](#3-algorithms-and-growth) 3. Algorithms and growth · [p. 47](#4-number-theory-and-cryptography) 4. Number theory and cryptography · [p. 59](#5-induction-and-recursion) 5. Induction and recursion · [p. 71](#6-counting) 6. Counting · [p. 90](#7-discrete-probability) 7. Discrete probability · [p. 102](#8-advanced-counting-techniques) 8. Advanced counting techniques · [p. 120](#9-relations) 9. Relations · [p. 134](#10-graphs) 10. Graphs · [p. 152](#11-trees) 11. Trees · [p. 166](#12-boolean-algebra) 12. Boolean algebra · [p. 177](#13-models-of-computation) 13. Models of computation · [p. 189](#14-mathematical-toolkit) 14. Mathematical toolkit · [p. 195](#15-further-proofs) 15. Further proofs · [p. 210](#verification-and-index) Verification and index

## Orientation

### Page 1 · Pascal’s triangle

**Add** Label the apex row 0 and mark 1 + 3 + 3 + 1 = 8 beside row 3.

**Trim** Shorten the edition line by moving the toolchain to p. 4.

**Revise** Keep the linked question and print “§6.4, p. 78” so the route survives on paper.

### Page 2 · Course map

**Add** Give one destination per route, such as “Automata → p. 177”.

**Trim** Remove the self-link to Contents from this footer.

**Revise** List A–C and E.1–E.6 beneath chapters 14–15 to reconcile numbering with p. 4.

### Page 3 · A notation key

**Add** Pair 3 / 2 with its actual values in Nat and Rat and show one failed coercion.

**Trim** Move the catalogue of tactics to the facing proof.

**Revise** Split the dense blocks into symbols, readings and miniature uses. Print tactic names in their exact lowercase spelling.

### Page 4 · Running pack

**Add** Show the expected successful build message and one goal state with f, p and q in scope.

**Trim** Drop the repeated instructions to open the project.

**Revise** Make each route a numbered path with page references. Identify the compiler version next to the build command.

## 1. Logic and proofs

### Page 5 · The broken promise

**Add** Mark the false row with a cross that survives grayscale printing.

**Trim** Combine the two opening invitations to test a promise.

**Revise** Distinguish deciding each entry in a finite table from constructing a function on arbitrary evidence.

### Page 6 · Pairing the inputs

**Add** Place the two maps f ↦ (p ↦ q ↦ f ⟨p,q⟩) and g ↦ (h ↦ g h.1 h.2) side by side.

**Trim** Replace the chapter-wide scope line with the assumptions specific to pack.

**Revise** Move solution 1.1.1 alongside 1.1.2 so both questions can be attempted together.

### Page 7 · Necessary and sufficient

**Add** Write the two policy clauses with E, S and M directly beneath the telescope description.

**Trim** Remove the second explanation of the same two operating states.

**Revise** Highlight the unused sufficient clause in the fault proof. This sets up the weaker contract on p. 8.

### Page 8 · A feasible idle state

**Add** Compare the idle assignment with the failed-trigger assignment in adjacent rows.

**Trim** Trim the restatement of the chosen truth values in the first solution.

**Revise** Label which row establishes consistency and which refutes an implication between contracts.

### Page 9 · Distribution

**Add** Trace the Q branch through both sides using an explicit proof pair.

**Trim** Cut the paragraph that rehearses the proof immediately before it.

**Revise** Introduce absorption as the conventional name for the redundant alternative, with a pointer to Boolean circuits.

### Page 10 · From formulas to predicates

**Add** Label the precise direction needing excluded middle. Test x < 3 at x = 3.

**Trim** Remove the repeated final sentence about domains.

**Revise** Place a visible section break before 1.4 and bind x explicitly over Nat and Fin 3.

### Page 11 · A band of witnesses

**Add** Display 10 < 13, 13 < 15 and 3·13 + 1 = 40 as separate obligations.

**Trim** Shorten the aside about guessing the answer.

**Revise** Connect pointwise denial to the empty domain by asking which part of an existential proof cannot be constructed.

### Page 12 · Choosing a column

**Add** Add the two quantifier strings as labels on the diagonal picture.

**Trim** Delete the second verbal description of the diagonal.

**Revise** Show arrows from each row to its chosen cell, then circle a column and mark the uncovered row.

### Page 13 · Uniformity

**Add** Include the empty-row-set case with B also empty, where the local condition holds vacuously.

**Trim** Shorten the final sentence about a row selected later.

**Revise** Give both Boolean substitutions that force a uniform y to equal false and true.

### Page 14 · A change of rules

**Add** Show modus tollens in symbols alongside modus ponens.

**Trim** Cut the prose preview of the next page’s resolution proof.

**Revise** Separate the response game from the inference rules with a short challenge about a failed sensor.

### Page 15 · Resolution

**Add** Label the intermediate clause “remote or log” and underline its pivot in the next premise.

**Trim** Remove the assertion that every case was covered after the case split.

**Revise** Write the final simplification log ∨ log → log as its own inference.

### Page 16 · Constructing a half

**Add** Show the goal ∃ k, m + n = 2k before choosing any arithmetic tactic.

**Trim** Move the formula for the new half to p. 17 so readers can find it.

**Revise** Contrast the job of constructing the witness with the remaining equality that omega checks.

### Page 17 · Odd plus odd

**Add** Add the separate equality 42 = 2·21 to the formal example if the multiplier is part of the task.

**Trim** Drop the repeated explanation of the two extra units.

**Revise** Distinguish the printed parity conclusion from the stronger demand to identify a specific witness.

### Page 18 · Truncated subtraction

**Add** Illustrate why 2 − 5 = 0 would corrupt an unchecked cancellation.

**Trim** Condense the repeated advice about writing down witnesses.

**Revise** Mark 4 as excluded and included at the two adjacent endpoints with distinct open and filled circles.

### Page 19 · Existence and uniqueness

**Add** Show n = 2q + r and the two possible remainders before introducing Fits.

**Trim** Remove the duplicate verbal description of the interval for 37.

**Revise** Divide the proof into construction, exclusion of j > k and exclusion of j < k.

### Page 20 · The boundary test

**Add** List both closed intervals containing 2. Then show the pair of clauses defining One.

**Trim** Trim the advance explanation that two changes restore a value.

**Revise** Use the detector question as a fresh problem with the middle signal visibly hidden.

### Page 21 · Signals in a chain

**Add** Draw A — B — C, marking the forbidden third edge for 1.R.1.

**Trim** Move the first worked solution to the spare space opposite.

**Revise** Align the two proof directions so the report supplying presence and the one supplying exclusion exchange roles.

### Page 22 · Reconstruction

**Add** State the combined result (∃ B, One A B ∧ One B C) ↔ (A ↔ C).

**Trim** Replace the generic chapter scope note with the exact use of excluded middle here.

**Revise** Close the chapter by asking which direction survives without a decision on A and point back to p. 21.

## 2. Sets, functions and matrices

### Page 23 · Predicates as sets

**Add** Distinguish x ∈ S from S ∈ power T using the singleton on {0,1}.

**Trim** Move the matrix caveat to §2.6.

**Revise** Label the two changes of viewpoint, propext for truth values and funext for functions.

### Page 24 · Power-set inclusion

**Add** Supply boundary checks n = 5 and n = 6 for the two descriptions.

**Trim** Remove “reverse” from the second hint. It points in the wrong direction.

**Revise** For power S ⊆ power T → S ⊆ T, instantiate the inclusion at S. For the converse use transitivity.

### Page 25 · Images and preimages

**Add** Put x, f(x) and their types on a small mapping diagram.

**Trim** Defer difference until an argument needs it.

**Revise** Show membership in a preimage as direct substitution, contrasting the existential in an image.

### Page 26 · A lost witness

**Add** Show {0} beside the empty image of the intersection, with the two Boolean sources labeled.

**Trim** Shorten the first hint before it gives away witness reuse.

**Revise** Use ⊆ for the surviving claim and mark the failed reverse arrow in the picture.

### Page 27 · Undoing a map

**Add** Show what happens on 0 when subtraction precedes successor.

**Trim** Drop the repeated verbal list of shifted values already tabulated.

**Revise** Put domain and codomain on g ∘ f and f ∘ g so a one-sided inverse is unmistakable.

### Page 28 · Shift by three

**Add** Exhibit the missing range {0,1,2} and mark which one the formal example tests.

**Trim** Trim the tautology about a preimage belonging to the domain.

**Revise** Write the inverse law with truncated subtraction and identify where the lower bound is automatic.

### Page 29 · The empty sum

**Add** Trace total a 0, total a 1 and total a 2.

**Trim** Compress the two introductions to induction.

**Revise** Separate the pointwise calculation g(y) = g(f(r(y))) = r(y) from the function equality before changing topics.

### Page 30 · Splitting a prefix

**Add** Split 2 + 6 + 10 + 14 + 18 after 6 and annotate the offset of the second sum.

**Trim** Omit the second arithmetic shortcut if space is tight.

**Revise** Mark n as the induction variable and m as the fixed starting offset.

### Page 31 · From squares to diagonals

**Add** Draw the 2n + 1 border and a separate small diagonal membership table.

**Trim** Move the completed square solution back into the sums spread.

**Revise** Show explicitly how P → ¬P yields ¬P by applying the implication to a hypothetical proof twice.

### Page 32 · Missing subsets

**Add** Tabulate F(0), F(1), F(2) and the first three flipped entries.

**Trim** Shorten the singleton hint to “test one point”.

**Revise** Write the codomain of doubling as the even naturals before asking for surjectivity.

### Page 33 · Two coordinate systems

**Add** End the evens solution with the two inverse compositions on their proper domains.

**Trim** Move the observation about an omitted subset back to Cantor’s argument.

**Revise** Print the four stored entries as a 2 × 2 array beside the Lean representation.

### Page 34 · Composition order

**Add** Trace (3,2) → (5,3) → (8,5) beside the squared matrix.

**Trim** Keep the long normalization tactic out of the arithmetic explanation.

**Revise** Read SP aloud as applying P first and show both products acting on the same vector.

### Page 35 · Recording streams

**Add** Add one actual reading per source under the position table.

**Trim** Cut the repeated enumeration of even and odd slots.

**Revise** Rename the input instruments L and R to avoid confusion between instrument A and the common type A.

### Page 36 · Recovering streams

**Add** Write out 2i / 2 and (2i + 1) / 2 with both remainders.

**Trim** Reduce the duplicate arithmetic for positions 18 and 19.

**Revise** Refer to the left-inverse criterion on p. 28 beside the first exercise.

### Page 37 · Replaying a stream

**Add** Combine the two inverse identities into a bijection statement for pairs of streams.

**Trim** Trim the second use of the decoding procedure in the prose.

**Revise** Draw the round trips with different starting types and label which proves surjectivity.

## 3. Algorithms and growth

### Page 38 · Search contract

**Add** Display one empty-list and one head-match trace.

**Trim** Remove the repeated opening question about correctness.

**Revise** Mark the structural decrease separately from the membership equivalence so termination and correctness remain distinct.

### Page 39 · A repeated key

**Add** Highlight just the visited prefix for each search on [8,3,5,3].

**Trim** Trim the concatenation hint to leave the membership identity for discovery.

**Revise** Separate the Boolean result from the proposition stating that the result equals true.

### Page 40 · Growth witnesses

**Add** Put ∃ c > 0, ∃ N, ∀ n ≥ N above the first bound.

**Trim** Move the chunk solution to the search spread.

**Revise** Label the composite constant as a product and the threshold as a maximum, each tied to its source inequality.

### Page 41 · The startup cost

**Add** Write the two numerical comparisons at 23 and 24 together.

**Trim** Reduce the phase hint to a prompt about competing thresholds.

**Revise** Explain why minimality of 24 is relative to multiplier 8 and what changes if 9 is allowed.

### Page 42 · A comparison model

**Add** Justify strict multiplication by n with n = c + N + 1 > 0.

**Trim** Consolidate the two explanations of the cost unit.

**Revise** Align the branches of cost with those of scan and give the empty list its explicit zero cost.

### Page 43 · Worst-case inputs

**Add** Show the visited positions 1 versus 1,2,3,4 above the examples.

**Trim** Condense the hint that already specifies the entire worst-case family.

**Revise** Conclude with max cost n by citing both the universal bound and the family attaining it.

### Page 44 · Candidate intervals

**Add** Add a column giving 8, 4, 2 and 1 possible cuts along the trace.

**Trim** Trim the repeated explanation of the singleton case.

**Revise** Distinguish r − l from r − l + 1 and label seek’s arguments in order.

### Page 45 · Halving a width

**Add** Derive m − l = ⌊(r − l)/2⌋ and bound the other branch explicitly when m < r.

**Trim** Remove the duplicate full trace from the example and point to p. 44.

**Revise** Make the induction budget k + 1 visibly drop to k in both recursive calls.

### Page 46 · Five cuts, four replies

**Add** Draw the collision between cuts 0 and 1 after the two failed probes.

**Trim** Shorten the automatic lower-bound check for a natural b.

**Revise** Distinguish the exhibited failure of seek from the stronger decision-tree lower bound developed on p. 156.

## 4. Number theory and cryptography

### Page 47 · Packing and divisibility

**Add** Turn the packing witness 14·3 + 5·5 = 67 into a separate check 67·6 = 402.

**Trim** Remove the broad cryptography promise in the chapter title unless the chapter expands beyond reversible encoding.

**Revise** State d > 0 exactly where division with remainder begins. Divisibility itself allows d = 0.

### Page 48 · Zero as a divisor

**Add** Contrast 0 ∣ 0 with 0 ∤ 1 and show why quotient uniqueness needs positivity.

**Trim** Move the bit-order convention to the first worked binary example as a caption.

**Revise** Give m > 0 beside the remainder formula and explain which step of the prose uses it.

### Page 49 · Word length

**Add** Print the opposite readings of [1,0,1,1] under place weights 1,2,4,8 and 8,4,2,1.

**Trim** Remove one of the two consecutive warnings about reversal.

**Revise** Show the sharp bound 2·(2ᵏ − 1) + 1 = 2ᵏ⁺¹ − 1 in the induction step.

### Page 50 · The gcd property

**Add** Identify the decreasing argument r < b when b > 0.

**Trim** Shorten the padding discussion to a pair of words of unequal length representing 1.

**Revise** Separate the Euclidean explanation from the library divisibility result invoked by Lean.

### Page 51 · Euclid’s trace

**Add** List all common divisors of 84 and 30 as a check against the divisors of 6.

**Trim** Trim the line-by-line divisor test for 13 using a small remainder table.

**Revise** Explain why the order is divisibility when discussing gcd(0,0), since ordinary numerical size would fail.

### Page 52 · A wheel with fifteen positions

**Add** Label the five visited stops 0,6,12,3,9 with their step indices.

**Trim** Trim the direct computation at time 10,004 once its residue is clear.

**Revise** Indicate that the proof classifies this particular linear congruence and name the step where exhaustive enumeration suffices.

### Page 53 · From stops to banks

**Add** Give the address formula base + stride·lane before reducing modulo eight.

**Trim** Reduce the stride lists in prose where the figure supplies them.

**Revise** Mark the repeated banks in the stride-two row with paired symbols for grayscale readers.

### Page 54 · Periodic collisions

**Add** Write 3·3 = 9 ≡ 1 modulo 8 to justify recovering the lane residue.

**Trim** Trim the repeated subtraction of whole blocks in the example.

**Revise** Use congruences or integer differences in the stride-two proof so reversing the lanes cannot trigger truncated natural subtraction.

### Page 55 · Recoverability

**Add** Add arrows for message → encoding → message and point to §2.3.

**Trim** Replace “odd-stride result” with “stride-three result” unless all odd strides are proved.

**Revise** Title the section around the decoder contract and specify that injectivity alone establishes no confidentiality claim.

### Page 56 · Composing interfaces

**Add** Display the order of the two decoders on the reverse path.

**Trim** Condense the two toggle cases into a two-row truth table.

**Revise** Circle the unreachable pairs (false,true) and (true,true) and explain why either suffices as a witness.

### Page 57 · Synchronizing clocks

**Add** Use a two-row table for the times 2,7,12,17 and their residues modulo seven.

**Trim** Trim the enumeration once the proof turns to arbitrary t.

**Revise** Separate finding one coincidence from classifying all of them and label the role of coprimality.

### Page 58 · Successive coincidences

**Add** Supply an incompatible pair of readings, such as 0 modulo 4 and 1 modulo 6.

**Trim** Remove the repeated explanation of the first period in solution 4.R.1.

**Revise** Show that two distinct successful times differ by at least 35 with a comparison of their quotients.

## 5. Induction and recursion

### Page 59 · The square border

**Add** Point to the earlier proof on p. 31 and highlight the new induction objective.

**Trim** Remove the impression that the odd-sum identity is being introduced for the first time.

**Revise** Shade the two new strips differently and assign the corner to neither strip until the final +1.

### Page 60 · Concentric squares

**Add** Give the area check 144 − 64 = 80 alongside the odd increments.

**Trim** Cut the ambiguous suggestion that four one-sided extensions preserve concentricity.

**Revise** Distinguish a count by successive side lengths from the geometry of the concentric border.

### Page 61 · A complete tail

**Add** Write 11 − 3 = 8 next to the first non-base case.

**Trim** Remove “Each column” from the caption. The +3 arrows run horizontally.

**Revise** Fix the collision between nodes 10 and 13 and the Figure 5.2 caption. The residue classes run across rows. Label the rows and explain why n − 3 ≥ 8.

### Page 62 · A sharp threshold

**Add** Include the zero-large-pack case explicitly in the exclusion of seven.

**Trim** Replace the broad closing remark about residues with the exact reason the result starts at eight.

**Revise** Set out the descent proof with a hypothetical least witness opposite its smaller successor in the argument.

### Page 63 · A surplus tip

**Add** Draw a tip above (1,0) and a fork above the formula for combining child counts.

**Trim** Remove the prose preview that gives the entire surplus argument twice.

**Revise** Mark left and right in the uneven tree so the effect of mirroring remains visible.

### Page 64 · Mirror twice

**Add** Contrast preservation of one count with recovery of the ordered constructor tree.

**Trim** Move the comment on unary nodes to the extra-tip theorem it qualifies.

**Revise** Start §5.4 with a low-bit diagram and refer forward to the decoder comparison on p. 206.

### Page 65 · Repeated squaring

**Add** Trace the returning values 1, 3, 9, 243 and mark the extra odd-bit multiplications.

**Trim** Remove the earlier preview of the same exponent-five trace.

**Revise** State a separate operation-count question if speed is discussed. Correctness alone establishes the value.

### Page 66 · Padding and accumulators

**Add** Compare appending and prepending zero on the word [1,1].

**Trim** Compress the repeated padding induction using a reference to §4.2 and the decoder bridge in E.5.

**Revise** Label each trace column as state, decreasing counter or invariant, with a + 3n held at 11.

### Page 67 · Generalizing the accumulator

**Add** Show the failed fixed-a hypothesis next to the required instance at a + 3.

**Trim** Shorten the second trace once the first transition is clear.

**Revise** Separate termination by decrease of n from the induction proving the returned value.

### Page 68 · A stack machine

**Add** Define the suffix as the code still waiting to run and show the top-of-stack convention before the trace.

**Trim** Move the completed cancellation argument to the accumulator section.

**Revise** Mark the untouched stack tail in every row, linking the diagram to the quantified stack on p. 69.

### Page 69 · The instruction none

**Add** Give the behavior of addTop on zero or one stack entry and explain why compiled additions have two operands.

**Trim** Delete the phrase “a missing operand” when introducing none.

**Revise** Define none as the addition opcode. Distinguish an instruction with no literal payload from stack underflow.

### Page 70 · Swapping children

**Add** Add one nonempty-suffix trace to illustrate the quantification in compileOK.

**Trim** Trim the second specialization of the empty-context case.

**Revise** Identify the exact use of commutativity and ask why the analogous transformation would fail for subtraction.

## 6. Counting

### Page 71 · Cartesian products

**Add** Use [4,4] and [1] to display two positions producing one distinct pair.

**Trim** Merge the repeated questions about repetition and order.

**Revise** Show how a single mapped row contributes exactly the length of the cuts list.

### Page 72 · Reversing stages

**Add** Write the transposed first two results so readers can see the change in output.

**Trim** Condense the repeated product-rule invocation for an empty list.

**Revise** Ask explicitly whether equality of lengths implies equality of the ordered lists.

### Page 73 · An overloaded server

**Add** Show the nearly balanced assignment 5,5,5,4,4 to establish sharpness.

**Trim** Save the twelve-object equality case for the exercise.

**Revise** Translate “exceeds four” to “at least five” beside the witness returned by the theorem.

### Page 74 · The capacity inequality

**Add** Give a short direct induction proving the same sum bound.

**Trim** Condense the equality example to the list [3,3,3,3] and the single failed strict comparison.

**Revise** Display the two propositions and their contrapositives so students can follow the change in quantifier.

### Page 75 · Committees and roles

**Add** Introduce k! as the number of ways to order k named people and explain 0! = 1.

**Trim** Remove the prose listing of all six orders already present in the figure.

**Revise** Write the two counting recurrences in mathematical notation above their Lean definitions.

### Page 76 · The ordering factor

**Add** Derive the shift identity by counting an extra choice as either used or unused.

**Trim** Remove “when feasible” by using the addition-only identity for all j.

**Revise** Distinguish the informal bijection from the formal induction on recursive counts and detail the Pascal substitution.

### Page 77 · No candidates left

**Add** Demonstrate the two edge cases P(0,0) = 1 and P(0,1) = 0.

**Trim** Move the auxiliary shift explanation to its first use on p. 76.

**Revise** Indicate exactly why removing one candidate and one role preserves the strict shortage.

### Page 78 · Pascal prefixes

**Add** Label rowPart(n,k) as inclusive and show the prefix through k = 1 in row 3.

**Trim** Shorten the product expansion here and link to E.2 for the full identity.

**Revise** Associate each parent in the diagram with one of the two shorter prefix sums.

### Page 79 · The cover question

**Add** Write the complete step S(n + 1) = S(n) + S(n) with the out-of-range term marked zero.

**Trim** Move the polynomial aside after the answer to the cover question.

**Revise** Box the row-sum formula and explicitly return to the numbered rows on p. 1.

### Page 80 · Separators and trays

**Add** Show an end bar as well as an internal empty tray and state n ≥ b + 1 for positive loads.

**Trim** Avoid redefining the same Pascal count under another name without an equivalence lemma.

**Revise** Use b consistently for bars and b + 1 for trays throughout the example.

### Page 81 · The stars-and-bars count

**Add** In the step for ways(n + 1,b + 1), write C(n + b + 1,b + 1) + C(n + b + 1,b) before applying Pascal’s rule.

**Trim** Extract the auxiliary beyond argument into a reusable result.

**Revise** Make the order of the nested inductions explicit and identify the two zero boundaries.

### Page 82 · Positive loads

**Add** List the six positive triples as permutations of (3,1,1) and (2,2,1).

**Trim** Drop the switch to b as a tray count in the takeaway.

**Revise** Show that subtracting and restoring (1,1,1) are inverse operations, beside the reduced computation.

### Page 83 · Encoding allocations

**Add** Work the example (0,2,0) in both directions as a test of empty end trays.

**Trim** Replace repeated verbal descriptions of a run with a single run lemma reference.

**Revise** Label separately which composition gives identity on words and which gives identity on allocations.

### Page 84 · Preserving totals

**Add** State how restricting the inverse maps to n tiles and b bars recovers the original counting problem.

**Trim** Move the last sentence about equal labels next to the first mask example.

**Revise** Explain the transition from variable run lengths to one fixed Boolean slot per item.

### Page 85 · Coverage of masks

**Add** Underline the two directions of membership ↔ length n and identify where the head bit is chosen.

**Trim** Condense the listing of one-bit masks to keep the two-bit ordering visible.

**Revise** Label the length calculation as counting output entries before uniqueness is known.

### Page 86 · Exact enumeration

**Add** Exhibit a list containing all four two-bit words and one duplicate to separate coverage and uniqueness.

**Trim** Remove the suggestion that a length comparison alone rules out repeats without coverage.

**Revise** Mark the two within-block obligations and the across-block obligation in the Nodup proof.

### Page 87 · Prefixing distinct labels

**Add** Show the collision when the two prefix labels coincide.

**Trim** Factor the repeated two-block argument out of the mask proof once the general lemma is available.

**Revise** Introduce the job model with a five-dot diagram showing the two internal groups and cross pairs.

### Page 88 · Merging workloads

**Add** Give the consistency check 15 + 6 + 24 = 45 for the ten jobs.

**Trim** Replace the second enumeration of the pair types with their three counts.

**Revise** Explain why each cross pair has a unique first-group member, eliminating any factor of two.

### Page 89 · A balancing move

**Add** Show 5 and 2 jobs becoming 4 and 3, with conflict totals 11 and 9.

**Trim** Shorten the restatement of the recursive equation.

**Revise** Use the spare space for a descent argument showing why repeated improving moves terminate at loads differing by at most one.

## 7. Discrete probability

### Page 90 · Uniform shares

**Add** Draw the 6 × 6 outcome grid and shade the last row and column, counting the shared corner once.

**Trim** Keep the convention about exact rational numbers in the prerequisites and remove its two repetitions.

**Revise** Put 0 ≤ a ≤ t next to the probabilistic reading and explain that the rational identity permits a wider domain.

### Page 91 · Disjoint events

**Add** Count 6 + 6 − 1 favorable outcomes as a check on the complement calculation.

**Trim** Trim a repeated cancellation in the changing-units explanation.

**Revise** Distinguish the assumption justifying addition of event counts from the algebraic fraction identity checked in Lean.

### Page 92 · Observations with repeats

**Add** Run the event “even” on [2,2,3], marking the two sampled positions separately.

**Trim** Combine the repeated empty-list explanations.

**Revise** Show the type change from Nat counts to Rat shares and identify why normalization excludes the empty list.

### Page 93 · Independence

**Add** Add row and column totals to the four-cell table and display a feasible value of j.

**Trim** Defer detailed feasibility tests to the workshop on p. 95.

**Revise** Attach b > 0 to the conditional equation and explain why the product criterion itself does not divide.

### Page 94 · Two die events

**Add** Compare 2/3 with the unconditional 1/2 to decide independence in the example.

**Trim** Move the isolated workshop heading to the table test on p. 95.

**Revise** Contrast a disjoint pair of positive weights with a pair having a zero marginal.

### Page 95 · Feasible tables

**Add** Collect the four inequalities as max(0,a + b − 1) ≤ j ≤ min(a,b).

**Trim** Replace the words “above” and “below” with inclusive bounds so tables with empty cells remain admissible.

**Revise** Use one impossible table, for instance a = b = 0.8 and j = 0.4, and mark the negative cell.

### Page 96 · Base rates

**Add** Show the denominator 18 + 99 under the genuine count in the 2,000-item example.

**Trim** Remove the unnecessary change of batch size for the second prior.

**Revise** Place P(flag given mark) and P(mark given flag) in matching notation with their respective totals.

### Page 97 · No flags

**Add** Contrast amongFlags 0 0 = none with amongFlags 0 5 = some 0.

**Trim** Move the start of expectation onto the next spread.

**Revise** Replace “empty ... marked populations” with “no flags”. An unmarked population can still generate false flags.

### Page 98 · Expectation and variance

**Add** Give columns for x, w, wx and w(x − 3)² for both possible outcomes.

**Trim** Cut the repeated normalization definition from the preceding page.

**Revise** Mark equality of the two numerical answers as coincidental and distinguish the units of the two quantities.

### Page 99 · A Bernoulli variable

**Add** Check p = 0, 1/2 and 1 against p(1 − p).

**Trim** Remove the duplicate verbal definition of a zero-one trial.

**Revise** Annotate the three fair-bit scenarios with their joint weights 0, 1/4 and 1/2.

### Page 100 · Two indicators

**Add** Show the three probabilities for S = 0, 1, 2 and verify that they sum to one.

**Trim** Shorten the second explanation of the common mean.

**Revise** Relate admissible joint weights to p. 95 before interpreting the polynomial in j as a variance.

### Page 101 · Covariance correction

**Add** Tabulate variances 0, 1/2 and 1 for opposite, independent and identical fair bits.

**Trim** Replace the generic chapter footer with the conditions for the two-indicator model.

**Revise** Expose the intermediate second moment a + b + 2j before subtracting (a + b)² and isolating twice the covariance.

## 8. Advanced counting techniques

### Page 102 · The first tile

**Add** Show why width zero has one empty tiling before the recurrence starts.

**Trim** Remove the repeated paragraph announcing the same path through the chapter.

**Revise** Label the square-first and domino-first blocks by their remaining widths and their disjoint first symbols.

### Page 103 · The generator length

**Add** Pair each length-four output with its split into first tile and tail.

**Trim** Shorten the explanation of the five tilings already pictured on p. 102.

**Revise** Call the first result a length identity and defer the claim of exact enumeration to pp. 105–106.

### Page 104 · What counts as legal

**Add** Test [3] at width three and [1,1] at width three to separate two kinds of failure.

**Trim** Avoid repeating the strict-growth conclusion in the workshop opening.

**Revise** Print [] beside [[]] and explain which denotes an impossible specification and which lists the empty tiling.

### Page 105 · The membership equivalence

**Add** Show the recursive equivalence for a head of width one and a head of width two.

**Trim** Extract the auxiliary zero-width argument from the long case split.

**Revise** Add brief margin labels for empty word, impossible width, single square and inductive decomposition.

### Page 106 · Disjoint tiling blocks

**Add** Point to the distinct-prefix lemma on p. 87 and identify the labels 1 and 2.

**Trim** Trim repeated details of prefix injectivity once the lemma is cited.

**Revise** Derive r² − 5r + 6 = (r − 2)(r − 3) in integers before returning to natural sequences.

### Page 107 · Uniqueness of a recurrence

**Add** State the induction invariant as agreement at i and i + 1 together.

**Trim** Replace the second repeated multiplier calculation with the two characteristic-root equations.

**Revise** Write out the common 6a(i) term canceled from both sides to avoid hidden natural subtraction.

### Page 108 · The merging budget

**Add** Give one sorted pair of lists whose merge finishes early.

**Trim** Trim the repeated level subtotals already in the table.

**Revise** Use a distinct heading for the impossible initial data 1,0 and for the unrelated sorting budget. Keep the implementation caveat.

### Page 109 · Height and size

**Add** Write budget(h) + 2ʰ = h·2ʰ + 1 prominently. In prose “to the power h plus one” admits a second reading.

**Trim** Reduce the repeated verbal list of level costs to 8 + 12 + 14 + 15 = 49.

**Revise** Label the two copies of the previous budget and the root cost explicitly in the inductive equation.

### Page 110 · Reading coefficients

**Add** Define the shift by drawing 0,a₀,a₁,… under a₀,a₁,a₂,….

**Trim** Move the logarithm takeaway directly into the budget conclusion.

**Revise** Explain that each requested coefficient uses finitely many entries and no analytic convergence assumption.

### Page 111 · The geometric identity

**Add** Show 1, −2, 4, −8 above the matching shifted row.

**Trim** Remove the duplicate verbal evaluation of the same cancellation.

**Revise** Handle index zero separately before deriving a(n + 1) = r a(n) in the uniqueness exercise.

### Page 112 · From sums to tests

**Add** Use the first three cumulative coefficients to show why the difference returns the input.

**Trim** Trim the generic transition between the two workshops.

**Revise** Set out the four truth assignments with separate columns for union plus intersection and individual test totals.

### Page 113 · Repeated observations

**Add** Mark both occurrences of 2 and show the numerical identity 3 + 2 = 2 + 3.

**Trim** Shorten the enumeration of the head cases by referring to p. 112.

**Revise** Label the third-test task as a one-entry identity and offer aggregation as a second step.

### Page 114 · Three tests

**Add** Write the exact contribution of a triple success, 3 − 3 + 1 = 1.

**Trim** Drop repeated descriptions of the two periods before the day count.

**Revise** Mark day 15 twice in the schedule and underline that day 0 lies outside the sample.

### Page 115 · Overlap correction

**Add** List the eight free days as an independent check on the first cycle.

**Trim** Move the repeated verbal list of occupied days into a single annotated calendar.

**Revise** Show the change in each counter from day 14 to 15 and explain why the overlap appears on the right.

### Page 116 · Two shifted rows

**Add** Attach the recurrence relation to the zero in the degree-four column.

**Trim** Move the paragraph about cutting a strip to the exercise where the cut is used.

**Revise** Clarify that the formal schedule result concerns periods three and five. Present the least-common-multiple observation as an extension.

### Page 117 · Recovering T

**Add** Show the coefficient equations at degrees zero, one and two side by side.

**Trim** Trim the repeated expansion of the initial sequence.

**Revise** Describe multiplication by 1 − x − x² as a defined operator on sequences, with uniqueness proved next.

### Page 118 · Where a domino crosses

**Add** Draw the strip cut with and without a straddling domino and label lengths m and n.

**Trim** Cut the second verbal account of the split from the solution.

**Revise** Explain how the combinatorial split motivates the identity and how the formal recurrence argument proves it.

### Page 119 · Integer and natural counts

**Add** Finish the chain from exact enumeration to list length to recurrence to integer coefficient.

**Trim** Replace the generic merging-budget scope line with the precise cast used here.

**Revise** Show explicitly that the natural-to-integer conversion preserves the addition in the inductive step.

## 9. Relations

### Page 120 · Active points

**Add** Draw an isolated vertex beside a loop and identify the active subset.

**Trim** Remove the repeated definition of a binary relation in consecutive paragraphs.

**Revise** Show that reflexivity on the active part supplies no loop at an isolated vertex.

### Page 121 · Nearby and transitivity

**Add** Use 0,1,2 as a labeled chain and cross out the missing end-to-end relation.

**Trim** Shorten the repeated symmetry check for the single-loop relation.

**Revise** Give the active subset of each example to tie the counterexamples back to p. 120.

### Page 122 · Lossless joins

**Add** Write course → room above the dependency and mark its failure in the two-student data.

**Trim** Trim the duplicate prose listing of the spurious rows.

**Revise** Separate the always-valid original-to-join inclusion from the reverse implication requiring the dependency.

### Page 123 · A fabricated row

**Add** Print the two supporting Boolean triples directly above the proposed joined triple.

**Trim** Drop “one student per room label” if readers could mistake this for the dependency on the course column.

**Revise** Show which original row is recovered when switching the determined attribute from room to student.

### Page 124 · Composition as a matrix

**Add** Give a finite matrix example with two intermediate choices, arithmetic entry 2 and Boolean entry true.

**Trim** Trim the repeated existential reading of the product.

**Revise** Distinguish the arbitrary-domain relation Then from a finite matrix algorithm and fix the row convention before transposition.

### Page 125 · Regrouping moves

**Add** Write the three-step path x → u → v → z before rearranging witnesses.

**Trim** Remove the second explanation of row orientation once the path is labeled.

**Revise** Show the extra diagonal entries that a zero-length walk adds to the A–B–C chain.

### Page 126 · The least closure

**Add** Collect containment, reflexivity, transitivity and minimality as four distinct checks.

**Trim** Move the direct-edge example before the minimality proof.

**Revise** Indicate why induction on the second trip fits the final-edge constructor used to concatenate journeys.

### Page 127 · Equivalence classes

**Add** Show a pair of different representatives with identical clock classes.

**Trim** Shorten the transition from the increasing-station example to labels.

**Revise** Mark the exact symmetry and transitivity applications turning a common member into equality of classes.

### Page 128 · Forgetting a label

**Add** Give an example of a strict enlargement by composing an identity label with parity.

**Trim** Cut the repeated division of 29 once its remainder is displayed.

**Revise** Conclude the partition proof by adding coverage via reflexivity to the overlap result.

### Page 129 · Resource orders

**Add** Draw both incomparable points and their coordinatewise maximum (4,5).

**Trim** Trim the repeated verbal definition of comparison by coordinates.

**Revise** Distinguish antisymmetry from asymmetry by testing a request against itself.

### Page 130 · A least upper bound

**Add** Compare (6,9) with (8,13) for alternative use and simultaneous exclusive use.

**Trim** Replace the second restatement of the maximum criterion with a pointer to exercise 9.6.1.

**Revise** Show precisely how testing the criterion at Join itself supplies the two upper-bound inequalities.

### Page 131 · Changing representatives

**Add** Label both within-component paths and the one connecting path in a directed picture.

**Trim** Use one setting throughout the opening instead of switching from streets to rooms.

**Revise** State that R already allows composite journeys before the proof invokes transitivity.

### Page 132 · Component tickets

**Add** Show how membership at a third vertex gives the pointwise equivalence needed for ticket equality.

**Trim** Move the isolated workshop introduction next to the first label lemma.

**Revise** Define the set of valid tickets as the image of the vertex-to-predicate map.

### Page 133 · Ordering the components

**Add** Give an unrealized predicate as a test of why reflexivity needs actual component labels, for example the empty predicate on a nonempty graph.

**Trim** Trim the repeated verbal list of order laws.

**Revise** Distinguish an order on the image of Ticket from an order on the entire function type and map each law to its proof.

## 10. Graphs

### Page 134 · Directed reports

**Add** Compare a loop, one arrow and opposite arrows before and after applying Near.

**Trim** Replace the broad overview of graph types with the reporting example.

**Revise** Give the precise definition of simple used here and explain why opposite reports produce only one adjacency.

### Page 135 · One-way hearing

**Add** Write the directed answers for 7 and 8 beside their undirected adjacency.

**Trim** Trim the repeated numerical check of the reverse report.

**Revise** State the inclusion conclusion explicitly so the meaning of minimality is clear.

### Page 136 · Alternating sides

**Add** Annotate the five-cycle with 0,1,0,1,0 and cross the final edge.

**Trim** Move the degree definition to the handshaking discussion.

**Revise** Move the Figure 10.2 caption below nodes E and D, which currently cover its text. State that the two-move lemma needs no finiteness assumption.

### Page 137 · Odd closed walks

**Add** Show how pairs of steps return to the initial bit and leave one impossible step.

**Trim** Reduce the repeat of the triangle argument in the workshop.

**Revise** Distinguish a closed walk of length five from a simple five-cycle and propose the general odd-length induction.

### Page 138 · Relabeling vertices

**Add** Display the two 2 × 2 adjacency matrices for Up and Down.

**Trim** Condense the repeated row-permutation discussion.

**Revise** Trace the inverse at both endpoints before rewriting the adjacency equivalence.

### Page 139 · Composing relabelings

**Add** Label the maps A → B → C and their reverses with f,p,q,g.

**Trim** Move the first lines on walks to the next page.

**Revise** Identify precisely which inverse equation cancels at each stage of the composite.

### Page 140 · Closed sets

**Add** Draw the Rail route 1 → 3 → 5 and put station 4 outside the odd class.

**Trim** Avoid a second full proof preview in the opening sentence.

**Revise** Explain how the walk constructor here extends at a different end from the one in §9.4.

### Page 141 · Constructing a barrier

**Add** Pair “cannot reach y” with the concrete decidable test “odd” for this example.

**Trim** Trim the preview that gives away both lengths in exercise 10.5.2.

**Revise** Emphasize the difference between proving a closed set exists and computing one from a graph.

### Page 142 · Edges versus vertices

**Add** Provide parallel rows for the five vertex visits and four emitted edges.

**Trim** Move the first exercise solution opposite its companion.

**Revise** Show which lists are compared by permutation and where a separate validity check is needed.

### Page 143 · Two incompatible lengths

**Add** Write tail length = 4 and tail length + 1 = 3 together.

**Trim** Shorten the aside about cycles while retaining the convention about repeated starts.

**Revise** Introduce shortest paths with two columns, candidate upper bound and certified lower bound.

### Page 144 · Potentials

**Add** Draw the three road edges with prices 9,3,4 and node values 0,3,7.

**Trim** Cut the repeated verbal description of the same two tight edges.

**Revise** Display the two inequalities before cancellation of the intermediate potential. No signed subtraction is needed.

### Page 145 · A plane count model

**Add** Draw the point, path and closed triangle beside the table with the outer face labeled.

**Trim** Remove the repeated paragraph stating the leaf and split increments.

**Revise** Keep the scope restriction next to Counts and identify the missing construction from an arbitrary embedding.

### Page 146 · Face lengths

**Add** Show 3f ≤ 2e together with f + v = e + 2 and eliminate f line by line.

**Trim** Avoid repeating the path construction after its picture.

**Revise** Make the face-bound hypothesis a separate input and explain how a bridge is counted twice on a face boundary.

### Page 147 · Dense candidates

**Add** Add the test case of a four-cycle. Its two faces meet 4f ≤ 2e with equality, illustrating the extra hypothesis.

**Trim** Trim the preview of the repeating schedule before students construct it.

**Revise** Label the two exclusions by their different face-length assumptions so neither is mistaken for an unconditional planarity theorem.

### Page 148 · The schedule optimum

**Add** Place the two-slot obstruction and the three-slot construction side by side.

**Trim** Replace the repeated triangle proof with a reference to §10.2 when the models agree.

**Revise** Explain why injectivity of renaming matters by merging the colors of adjacent jobs.

### Page 149 · A roster for a multigraph

**Add** Write the flattened endpoints of one loop and one ordinary edge.

**Trim** Trim the duplicated statement about the infinitely repeating schedule.

**Revise** Distinguish endpoint occurrence counts from the simple-graph neighbor count used earlier.

### Page 150 · One new endpoint

**Add** Add a roster with one vertex accidentally listed twice and compute the excess.

**Trim** Remove the extra verbal inventory once the endpoint list is shown.

**Revise** Explain why the one-endpoint lemma counts roster occurrences before imposing the roster condition.

### Page 151 · The parity obstruction

**Add** Go one step further and derive the even number of odd-degree vertices by separating even and odd contributions.

**Trim** Compress the repeated explanation of the degree total 13.

**Revise** State that parity is necessary and pose a separate realizability question with the graph model fixed.

## 11. Trees

### Page 152 · Rooted trees

**Add** Illustrate a node with three children as a shape outside this datatype.

**Trim** Remove the suggestion that every rooted graph tree automatically fits these constructors.

**Revise** Distinguish general graph trees from the finite rooted trees with at most two ordered children proved about here.

### Page 153 · Unary links

**Add** Give a table of changes in leaves, links and forks for one new root of each type.

**Trim** Trim the repeat of the two-child surplus proof from §5.3.

**Revise** Call out the unary case as the new step and label what remains invariant when a link is inserted.

### Page 154 · Binary interviews

**Add** Give the two-question example its own caption, “Four possible answer strings”.

**Trim** Remove the depth-four, twenty-outcome sentence from the two-level illustration and use it on p. 156.

**Revise** Move the caption down. Its text runs directly through leaf labels 00, 01, 10 and 11.

### Page 155 · A leaf bound

**Add** Annotate the three-verdict tree with leaf depths 1,2,2 and maximum depth 2.

**Trim** Shorten repeated prose about how yes and no choose branches.

**Revise** State the separate assumption that each distinguishable case reaches a different verdict before interpreting the leaf count.

### Page 156 · Twenty cases

**Add** Place 2⁴ = 16 < 20 ≤ 32 = 2⁵ beside the lower bound.

**Trim** Defer the traversal introduction until after the sharpness calculation.

**Revise** Distinguish capacity of a complete tree from existence of suitable questions in a given interview.

### Page 157 · Traversal order

**Add** Draw the two different trees whose inorder output is [1,2].

**Trim** Replace the second verbal list of traversal conventions with three aligned outputs.

**Revise** Mark the reversal of concatenation order where the reflected right subtree moves to the front.

### Page 158 · Reflected inorder

**Add** Show a labeled example with a repeated value to test equality of lists.

**Trim** Cut the second explanation of exchanging the same two children.

**Revise** Mark the switch from recursive tree data to a parent function on an ambient vertex set.

### Page 159 · A decreasing rank

**Add** Show a purported parent map with decreasing rank that requests an absent edge.

**Trim** Shorten the broad spanning-tree claim before the proof.

**Revise** State the lemma as termination of parent chains. A separate edge-membership argument links the certificate to the host graph.

### Page 160 · Predecessor chains

**Add** Trace 3 → 2 → 1 → 0 and state why p(0) is immaterial.

**Trim** Trim the repetition of the predecessor calculation in the first solution.

**Revise** Separate the infinite line example from the finite edge-count conclusion, which requires finiteness and distinct selected edges.

### Page 161 · Three stations

**Add** Show which of the three possible trees survives a drop of the first 7 to 6, making the optimal choice unique.

**Trim** Avoid giving both optimal choices again in the caption.

**Revise** Label the omitted edge in each sketch and explain why every pair of triangle edges connects all stations.

### Page 162 · Omitting a maximum

**Add** Expand both cost comparisons in both directions of the equivalence.

**Trim** Move the repeated 3,7,7 solution beside the earlier table.

**Revise** Distinguish the weak comparisons certifying optimality from the strict ones required for uniqueness.

### Page 163 · Binary code trees

**Add** Draw paths 0,10,11 and label each leaf with its depth.

**Trim** Merge the repeated explanations of how many extensions a leaf admits.

**Revise** Explain why a leaf cannot prefix another leaf and identify the full-branching assumption used for equality.

### Page 164 · A common depth

**Add** List 000,001,010,011 under prefix 0, and the two extensions of each other prefix.

**Trim** Defer the answer about zero remaining bits from the hint to the solution.

**Revise** Show where the height bound excludes the branch-at-zero case and why the inequality keeps it.

### Page 165 · From slots to fractions

**Add** Calculate 4/8 + 2/8 + 2/8 = 1 for the running code.

**Trim** Drop the unrelated three-station qualification from the chapter-wide footer here.

**Revise** Name the Kraft equality for full finite binary trees and state what remains to cover arbitrary prefix-free codes.

## 12. Boolean algebra

### Page 166 · Boolean function tables

**Add** Pair input labels 0,1 with output strings 00,01,10,11.

**Trim** Remove the second preview of the adder before the function-count problem.

**Revise** Distinguish four inputs for a two-bit function from four possible functions on one bit.

### Page 167 · The equality detector

**Add** Identify the output string 1001 in input order 00,01,10,11.

**Trim** Trim the repeated truth-table check after symmetry is established.

**Revise** Give each unary output string its function name, with identity and negation labeled against the input order.

### Page 168 · Selector expansion

**Add** Draw the false and true branches with restricted functions F false and F true.

**Trim** Shorten the selector introduction to leave room for a worked minterm.

**Revise** State the expansion as a choice between functions of the remaining argument, then specialize to XOR.

### Page 169 · Four minterms

**Add** Trace the active term for input (true,false) through rows.

**Trim** Trim the repeated claim that only one pattern matches.

**Revise** Separate equality of the restricted functions from pointwise equality of their outputs. Show the evaluation step.

### Page 170 · NAND as a basis

**Add** Draw the tied-input inverter and mark both copies of the shared signal in the half adder.

**Trim** Move the numerical example of 1 + 1 beside the corresponding table row.

**Revise** Connect the three implemented connectives explicitly to the formula construction in §12.2.

### Page 171 · The half adder

**Add** Show input total, low bit and twice the carry on each of the four rows.

**Trim** Trim the repeated case analysis once the arithmetic table is present.

**Revise** Count the shared NAND once when discussing the network and distinguish formula size from circuit size.

### Page 172 · Consensus

**Add** Outline the two overlapping covers on the Karnaugh map using distinct line styles.

**Trim** Cut the paragraph that gives the consensus argument before its proof.

**Revise** Label the Gray order 00,01,11,10 and explain why the two end columns are adjacent too.

### Page 173 · Necessary inputs

**Add** Give the two rows (0,1,0) and (1,1,0) with their contrasting outputs.

**Trim** Avoid implying a lower bound on all gate counts from dependence on x.

**Revise** Rename exercise 12.4.2 “Why x cannot be omitted” and separate it from deletion of a particular term.

### Page 174 · Local conservation

**Add** Include the outgoing carry as a final weight-eight contribution in the trace for 7 + 1.

**Trim** Trim the second statement of the invariant before its proof.

**Revise** Specify that ripple returns a natural value including the last carry and accepts already aligned pairs.

### Page 175 · From a stage to a word

**Add** Write the substitution low + 2·carryOut = x + y + carryIn directly under the expanded recurrence.

**Trim** Move the complete choice of induction variable out of the first hint.

**Revise** Label 100 as conventional high-bit-first display beside the low-first input representation.

### Page 176 · Changing the carry

**Add** Give the empty-word outputs and a nonempty example where every low bit flips.

**Trim** Combine the repeated conclusions about generalizing the carry.

**Revise** Connect the generalization to the changing accumulator on p. 67 and identify what a fixed-width truncation would discard.

## 13. Models of computation

### Page 177 · Words and derivations

**Add** Display the grammar with ε, wrapping and concatenation and a symbol key for the parentheses.

**Trim** Trim the catalogue of machine models from the opening.

**Revise** Place )( beside () to separate even length from derivability.

### Page 178 · Induction on a derivation

**Add** Draw adjacent parse trees for (()) and ()().

**Trim** Cut the duplicate verbal steps for constructing a single pair.

**Revise** Show the new half-length witness in each constructor case, including addition for concatenation.

### Page 179 · A change detector

**Add** Label the initial bit before the first column and separate the old state from the emitted bit.

**Trim** Shorten the repeat of the parity contradiction for length three.

**Revise** Give the Mealy transition and output rules side by side to distinguish the two roles.

### Page 180 · Undoing changes

**Add** Feed the emitted 0101 back through undo starting at 0 to recover 0110.

**Trim** Condense the repeated list of rises and falls once the trace is complete.

**Revise** Identify the new common initial bit for the two recursive calls before applying induction.

### Page 181 · Recognizing concatenations

**Add** Write the fold equation with q, intermediate state and final state explicitly labeled.

**Trim** Remove the repetition of both single-bit counterexamples after their outputs coincide.

**Revise** Explain that concatenation works on any state type and finiteness enters the later lower bound.

### Page 182 · Indistinguishable futures

**Add** Place the two runs with common suffix in parallel, marking the state at the splice.

**Trim** Trim the second case check for the prefix 11 after showing the toggle table.

**Revise** Derive the contrapositive used in §13.R, from different final decisions to different prefix states.

### Page 183 · A product machine

**Add** Give all intermediate state pairs for 1101, including the initial pair.

**Trim** Replace the second description of independent evolution by an arrow diagram.

**Revise** Distinguish the full Cartesian state count mn from the number of reachable pairs.

### Page 184 · Intersection and union

**Add** Show the two accepting predicates on the same pair of final states.

**Trim** Combine the duplicate simulation steps across the two solutions.

**Revise** End the recognizer section with a note on where finiteness matters, then introduce the tape model separately.

### Page 185 · Writing on a tape

**Add** Draw cells −1,0,1 before and after the write and head move.

**Trim** Trim the repeated explanation of motion after the picture.

**Revise** Mark the written coordinate as the old head. Clarify that the statement covers a local update without a complete control program.

### Page 186 · A return trip

**Add** Show the second written coordinate h + 1 and both final cell contents.

**Trim** Remove the repeat of the head-coordinate arithmetic after identifying the untouched cell.

**Revise** Start §13.R with an alternating accepted word and distinguish the target language from the special family of block words.

### Page 187 · Distinguishing suffixes

**Add** Show the two prefix states, their common suffix 1111 and their different required verdicts.

**Trim** Shorten the explanation of counting constant blocks after writing both counts.

**Revise** Frame the collision property as a hypothesis and link it to the explicit finite-state proof on pp. 207–209.

### Page 188 · Finite memory

**Add** State the contradiction as an injection from natural prefix lengths into states.

**Trim** Replace a general reading of “every prefix” with the exact family of all-zero prefixes.

**Revise** Explain that a distinguishing suffix may depend on the pair of lengths and preview the quantitative bound in E.6.

## 14. Mathematical toolkit

### Page 189 · A toolkit map

**Add** List the first page that actually uses each of A, B and C.

**Trim** Remove the repetition of chapter prerequisites already given in the opening guide.

**Revise** Use the natural and integer versions of one subtraction to motivate why order hypotheses are stated explicitly.

### Page 190 · Cancellation by strict order

**Add** Give a short example with incomparable inputs on which strict preservation is vacuous.

**Trim** Shorten the scaling arithmetic after the strict inequality is established.

**Revise** Annotate the contradiction with the precise places where comparability and irreflexivity enter.

### Page 191 · Binary intervals

**Add** Add the pair 15,16 as a self-test below the completed 7,8,9 table.

**Trim** Condense the closing paragraph on arithmetic laws to a single warning about truncated subtraction.

**Revise** Explain why the bit length is one more than the exponent for positive integers and specify a separate convention for zero.

### Page 192 · The power-of-two boundary

**Add** Write 2⁹ ≤ 1023 < 2¹⁰ ≤ 1024 < 2¹¹ with the central equality marked.

**Trim** Compress the repeated application of the interval characterization to adjacent values.

**Revise** State the standard bounds used in the forward direction and show how strict growth excludes a different exponent.

### Page 193 · Reading high bits first

**Add** Trace a nonpalindromic word under both reading conventions before introducing the register invariant.

**Trim** Trim the second description of register updates for the same two bits.

**Revise** Write the induction hypothesis at both needed starting registers, isolating the factor from the initial seed.

### Page 194 · Pausing a register

**Add** Give a second seed for the same word. Increasing the initial register by 1 adds 8 to the result.

**Trim** Use a nonpalindromic follow-up, such as 110, to diagnose reversal. The current example reads the same both ways.

**Revise** Highlight why the suffix length, rather than the prefix length, determines the shift in the concatenation formula.

## 15. Further proofs

### Page 195 · A prime beyond a bound

**Add** Map E.1–E.6 to their earlier results and explain the jump from appendix C to E.

**Trim** Remove one of the two summaries of the final proof sequence.

**Revise** Restate the prime predicate and clarify why a prime divisor of N! + 1 suffices.

### Page 196 · A prime divisor

**Add** Spell out why a proper divisor d with 1 < d < n qualifies for strong induction.

**Trim** Shorten the exploratory account of factoring once 721 = 7·103 is visible.

**Revise** Label the transfer of divisibility from the smaller factor back to n and connect it to §4.1.

### Page 197 · Infinitely many primes

**Add** Show explicitly that a common divisor of N! and N! + 1 divides 1.

**Trim** Merge the repeated finite-list argument in the closing paragraphs.

**Revise** Explain how a maximum of a nonempty finite list gives the bound, and handle an empty list separately.

### Page 198 · Weighted Pascal sums

**Add** Expand H(n,2) = y² + C(n,1)xy + C(n,2)x² to illustrate the moving exponent.

**Trim** Avoid a fresh recurrence for c without identifying its exact relationship with choose on p. 75.

**Revise** State the natural-number scope beside the title and label which index is held fixed during induction.

### Page 199 · The diagonal formula

**Add** Print H(n + 1,n + 1) = xH(n,n) + yH(n,n) before the final factorization.

**Trim** Remove the duplicate concluding statement of the binomial theorem in prose.

**Revise** Show how the zero beyond the row converts the partial sum to a multiple of y and make the x = y = 1 specialization explicit.

### Page 200 · An index shift

**Add** Tabulate strip lengths 0 to 4, their counts and matching Fibonacci indices.

**Trim** Remove the repeated account of the one-term offset.

**Revise** Draw the crossing-domino split and say explicitly what happens when one side has no cell available.

### Page 201 · The rectangle of squares

**Add** Draw the growing rectangle through sides 2,3 and 5 and annotate the added square.

**Trim** Trim the duplicated account of exchanging the two square terms.

**Revise** Separate the seven-cell example into 15 uncrossed and 6 crossed tilings, with total 21.

### Page 202 · Compressing labels

**Add** Mark the deleted 2 with a hollow cross and show where reinsertion recovers the original labels.

**Trim** Remove the repeated list of survivors already displayed in Figure E.4.

**Revise** Fix the visible collision between the “New label” row and its caption. Reserve full height for both rows and their arrows.

### Page 203 · Deleting one label

**Add** Show the within-side and across-gap cases of injectivity as three short inequalities.

**Trim** Replace the second full enumeration of the same five labels with a boundary example deleting 0.

**Revise** Distinguish the claim that compressed labels are below n from the claim that collisions reflect original equality.

### Page 204 · Finite pigeonholes

**Add** Trace n = 2 with labels 1,0,0 to exhibit the recursive branch after deletion.

**Trim** Shorten the second explanation of impossible Fin 0 inputs.

**Revise** Label the index shift back from the compressed problem, where a collision in the tail becomes a pair of positive indices.

### Page 205 · Three bit conventions

**Add** Align 110 with positional weights 4,2,1 and 1,2,4, obtaining 6 and 3.

**Trim** Avoid repeating the direct trace in both the introduction and solution.

**Revise** Name the precise append law from p. 194 that turns the last bit of the reversed word into a register update.

### Page 206 · The input adapter

**Add** Write the chain from power algorithm to exponent decoder to low-first value to register reading.

**Trim** Trim the repeated case descriptions once the two recursive clauses are aligned.

**Revise** Identify the use of reversing twice and flag that the adaptation occurs exactly once between interfaces.

### Page 207 · A short failure

**Add** List the n + 1 prefixes starting with ε and ending with n zeros.

**Trim** Reduce the duplicated preview of the entire suffix proof before the collision theorem.

**Revise** Separate the existence of equal prefix states from the later choice of the word on which the machine errs.

### Page 208 · A single state

**Add** For one state, compare ε and the single bit 0 and show how acceptance picks the erroneous word.

**Trim** Shorten the repeated explanation of the unique state index.

**Revise** Make explicit that a supplied initial state excludes n = 0 and keep the strict length target visible.

### Page 209 · The final bound

**Add** Show 2i < i + j ≤ 2n − 1 and label each candidate word by length.

**Trim** Merge the two closing references to the quantifier lesson on p. 12.

**Revise** End with the precise order “for every machine and accepting set, there exists a failing word” and call out the case split on acceptance.

## Verification and index

### Page 210 · Verification

**Add** Give the edition identifier, exact archive revision, expected success output and an example of a declaration with its reported dependencies.

**Trim** Remove the duplicated sequence of commands in the first paragraph.

**Revise** Explain separately what the build, axiom report and independent checker establish, and where readers must still compare English and Lean.

### Page 211 · Index A–F

**Add** Add exact targets for compiler correctness on p. 69 and the covariance correction on p. 101 alongside the lesson starts.

**Trim** Reduce the cluster of headings alphabetized under the article A.

**Revise** Index binary search and binary codes by subject and use the full lesson titles as secondary entries.

### Page 212 · Index F–S

**Add** Give direct references to normalized event weights on p. 92 and feasible joint cells on p. 95.

**Trim** Consolidate duplicate left-inverse and memory-bank entries while retaining useful aliases.

**Revise** Disambiguate the load form of pigeonholes on p. 73 and the finite-label argument on pp. 202–204 with reciprocal links.

### Page 213 · Index S–W

**Add** Add searchable terms for zero-length words, XOR and the width-zero tiling.

**Trim** Remove leading articles from the binomial and merging entries when sorting.

**Revise** Use the spare column for a symbol finder covering ∀, ∃, ↔, ∣, Fin, list concatenation and the two bit orders.
