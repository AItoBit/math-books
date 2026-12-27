# Discrete Mathematics with Lean 4 · Second edition review

[Reviewed PDF](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf) · 213 physical pages · 27 December 2026

SHA-256 `8706c3a27fa40698078ed16b88c02941e0e7da72391edd7e1d6df4ade5026ea1`

This review uses physical page numbers from the linked edition. Earlier reports describe different layouts. Each entry describes an observation and a proposed revision. The recommendations are separate from the published textbook.

## Revision priorities

### Correct the mathematical guidance

Reverse the hint on power sets (p. 24) and direct the induction to the final edge of the second trip (p. 126). On p. 93 give a nonempty event of mass zero. On p. 134 require a closed set to separate the two endpoints. State both balance conditions on p. 177 and restrict the final claim on p. 188 to prefixes of zeros.

### Make figures carry the argument

Restore the missing dice grid on p. 90. Reserve a separate caption area on pp. 61, 136, 154 and 202. On p. 154 the drawing and caption count different depths. Print the figures at actual size, then verify every edge, label and caption in grayscale.

### Match the English claim to the Lean type

The calculation on p. 82 counts the reduced problem. Prove the two inverse maps that justify the reduction. On pp. 140–141 explain which cut the code constructs and how concatenation proves closure. Give each extension its own hypotheses and a separate proof before extending a coverage claim.

### Give a beginner a continuous path

Add the section letters to the contents, pair each new type with a calculation, and move repeated openings into cross-references. Link both ways between the first hint and its proof. Rebuild the index around concepts, with separate destinations for definitions, worked examples and counterexamples.

## Suggested course extensions

**1   Counting as a method**

Develop positive compositions by bijection for arbitrary finite parameters. Follow with inclusion–exclusion for a finite family, then count surjections two ways. Check empty domains, impossible allocations and the one-box case.

**2   From certificates to algorithms**

Prove breadth-first search correct on a finite graph by a distance-layer invariant. Extend the three-station comparison to a spanning-tree exchange proof. Include disconnected input and tied edge weights, with explicit conclusions in each case.

**3   Probabilities as finite measures**

Construct a finite weighted sample space. Derive conditional probability, total probability, Bayes’ rule and linearity of expectation from sums. Use nonempty null events to show precisely where normalization fails.

**4   From examples to general languages**

Connect the grammar to the prefix-balance characterization in both directions. Prove the finite-state product construction and derive a general distinguishability bound. Require a witness suffix for each pair being separated.

**5   A cumulative assessment**

Ask students to model a transport network with a failed link. Combine reachability, a counting argument, a conditional probability and a certificate that can be checked in Lean. Give a marking guide with separate credit for the model, proof and code.

## Opening pages

### Page 1 · The question on the cover

Pascal’s triangle invites exploration, but the green entries are unexplained. The marked diagonal lists 1 through 7, whereas the question concerns whole rows.

**Proposed edit**

Add the caption “Each interior entry adds its two parents. For example, 1 + 3 = 4.” Outline that triple and print p. 78 beside the Section 6.4 link.

### Page 2 · Finding a route

The contents use chapter numbers 14 and 15, whereas the study routes send the student to A, B, C and E.6. A first-time reader cannot locate these references from the contents alone.

**Proposed edit**

Append the actual section letters to both chapter titles and add a separate linked entry for “Choose a route”, p. 4.

### Page 3 · Reading Lean syntax

The guide introduces many unfamiliar names together. “Decide” and “Omega” at the starts of sentences can look like literal Lean commands to beginners.

**Proposed edit**

Set the commands decide, omega and grind in lowercase monospace. Put the Nat, Int and Rat arithmetic examples in a three-row table showing the expression, type and result.

### Page 4 · First runnable proof

The proof is practical, but the suggested swap gives no expected diagnostic. Long unlinked strings of section numbers make the independent routes hard to follow.

**Proposed edit**

Show “expected P, obtained Q” next to the first component of the swapped pair. Link each route’s first stop and group subsequent stops by the skill they develop.

## 1. Logic and proofs

### Page 5 · What breaks an implication?

Two opening paragraphs ask almost the same question. The table correctly identifies the single failing row, but students have no concrete promise to test against it.

**Proposed edit**

Replace the second prompt with “If a ticket is scanned, the gate opens.” Have the reader identify a violation and explain why an unscanned ticket with an open gate is compatible.

### Page 6 · Packaging two assumptions

The proof of pack repeats p. 4 verbatim. The transition to the empty premise then relies on omega without showing the contradiction’s role in the proof.

**Proposed edit**

Keep the short proof here with labels for each direction. Replace the duplicated explanation with the intermediate goal False from 8 < 3 and explain why eliminating it permits any conclusion.

### Page 7 · Necessary and sufficient conditions

The telescope policy introduces two directions at once, yet interlock uses only the first. The repeated chapter scope says little about that dependency.

**Proposed edit**

Label h.1 “exposure requires both checks” and h.2 “passing both checks triggers exposure”. In the scope note state explicitly that removing the trigger still preserves the fault guarantee.

### Page 8 · Consistency and safety

The idle example and weaker contract both set exposure to false. It is easy to miss the single change that makes one acceptable to the full policy.

**Proposed edit**

Place the two assignments in adjacent rows and mark which clause fails. With shutter and stability both true, show that the trigger demands exposure, then link that row to diagnose.

### Page 9 · Distributing evidence

The second explanatory paragraph anticipates almost the whole argument. The unfamiliar rintro pattern then compresses several steps into one line.

**Proposed edit**

Use that space for one worked pattern expansion. Introduce the pair, project p and the disjunction, then split the latter. Label each resulting goal with the side of the output disjunction to construct.

### Page 10 · The use of excluded middle

The text identifies a classical split but the distinction between the two directions of the equivalence can be missed when reading the listing.

**Proposed edit**

Annotate the forward arrow with “choose P or ¬P” and the reverse arrow with “inspect the supplied disjunction”. Add a one-line exercise replacing Classical.em P with an explicit decision as a hypothesis.

### Page 11 · Existential evidence

The example finds 13 by solving a linear equation. Its final by decide hides exactly which facts the student must certify and may suggest that uniqueness is required.

**Proposed edit**

Write out 10 < 13, 13 < 15 and 3 × 13 + 1 = 40 as a checklist. Point out that these checks already finish existence even if another answer were possible.

### Page 12 · Quantifier order

Figure 1.5 uses numeric labels, but the example on the next page quantifies over Bool. Readers must infer the correspondence while learning how to alternate quantifiers.

**Proposed edit**

Label the rows and columns false and true, or supply a mapping. Trace both diagonal marks and identify the specific missing mark in each column before asking for the formal counterexample.

### Page 13 · Uniform witnesses

The diagonal argument invokes transitivity while leaving the reversal of one equality implicit. The Lean proof uses symm at precisely this point.

**Proposed edit**

Show false = y and true = y on separate lines, then chain false = y = true. Ask why choosing y separately for each row prevents this chain from forming.

### Page 14 · From witnesses to resolution

The text switches from a failed row to three inference rules. Its final paragraph discusses “the first” and “the second” premise before their precise forms appear on the next page.

**Proposed edit**

Display P ∨ Q and ¬P ∨ R directly above the paragraph. Underline the opposite literals and write the target Q ∨ R underneath, keeping the complete proof on p. 15.

### Page 15 · Resolving twice

The logging example changes the meanings of L, R and G while the nested call to resolve hides the intermediate disjunction. Tracking the two eliminations mentally is unnecessarily demanding.

**Proposed edit**

Add a two-line derivation. Eliminate L to obtain R ∨ G, then eliminate R to obtain G ∨ G. Spell out why either branch supplies G.

### Page 16 · Beginning direct proofs

The introduction gives away a + b + 1 before asking readers to construct the parity witness. The new definitions are separated from their first application by a page turn.

**Proposed edit**

Move EvenN and OddN before the prose example. Leave a blank in (2a + 1) + (2b + 1) = 2(____) and invite a prediction before p. 17.

### Page 17 · An explicit parity certificate

The prose calculates 21, whereas pairExample proves an existential and a separate numerical equality. Its type alone does not expose a value extracted from oddPair.

**Proposed edit**

Distinguish tracing the paper construction from checking the resulting equality. Add the direct witness ⟨21, rfl⟩ alongside the call to oddPair so students can compare the two certificates.

### Page 18 · Intervals and lower halves

The number line ends with an open circle at 6. The caption says each even endpoint belongs to the interval on its right, which is invisible at that edge.

**Proposed edit**

Extend the figure by a dotted segment starting with a closed point at 6 for k = 3. Define the two pieces as k and n − k, then check n = 5.

### Page 19 · Existence of a unique half

The existence proof appeals to division with remainder before its mathematical justification. Uniqueness is much more explicit than existence.

**Proposed edit**

Add a short induction. Begin with 0 = 2·0. From 2k the successor is 2k + 1, and from 2k + 1 it is 2(k + 1). Both displayed forms give Fits immediately.

### Page 20 · Exactly one signal

The interval counterexample is effective. In the ensuing detector model the informal word “or” must acquire an exclusivity condition, unlike the inclusive disjunction on p. 5.

**Proposed edit**

Insert a four-row table for One and ordinary disjunction. Highlight the case where both signals fire, and ask which clause of One rules out that row.

### Page 21 · A chain of detectors

The two endpoint implications use different parts of the two reports. The nested eliminations compress the role of exclusivity into expressions beginners may read as bookkeeping.

**Proposed edit**

Draw the two paths A implies ¬B implies C and C implies ¬B implies A. Mark the first step of each path “exclusion” and the second “at least one”.

### Page 22 · Recovering a hidden signal

The chapter ends with substantial white space and an informal mention of a converse. A learner might infer that equivalent endpoints force both reports for any previously fixed middle signal.

**Proposed edit**

Print (A ↔ C) ↔ ∃ B, One A B ∧ One B C. Contrast the working choice B = ¬A with A = B = C = True, which violates both reports.

## 2. Sets, functions and matrices

### Page 23 · Sets as predicates

The heading “membership tests” can imply that all predicates compute a yes or no answer. The prose corrects this but gives no visible contrast in types.

**Proposed edit**

Pair a predicate S of type A → Prop with a Boolean test t of type A → Bool. Write the extra specification t x = true ↔ S x and explain what that proof contributes.

### Page 24 · Power-set inclusion

The hint to Exercise 2.1.2 reverses the directions. Choosing S itself proves the forward implication of the displayed equivalence on p. 25. The reverse implication instead needs an arbitrary subset.

**Proposed edit**

Replace the hint with “Forward, use S ⊆ S. Backward, let U ⊆ S and compose with S ⊆ T.” Check the revised order against powerOrder.

### Page 25 · Preimages and intersections

The proof says the two membership formulas coincide but never prints the common expression. The contrast between extensional and definitional equality is a key new idea here.

**Proposed edit**

Display both sides evaluated at x and reduce each to U(f x) ∧ V(f x). Contrast rfl here with p. 23, where a pair of implications first had to establish agreement.

### Page 26 · Images and collisions

The nested angle brackets in collision can hide the elementary obstruction. Both image memberships have witnesses, but the witnesses differ.

**Proposed edit**

Draw true and false pointing to the same output 0. Put the empty intersection and its empty image underneath. Mark the two separate inputs in the listing and the impossible shared input in the conclusion.

### Page 27 · Which inverse acts first?

Figure 2.3 gives three successful round trips in one direction. The failure in the opposite direction is asserted but never shown in the table.

**Proposed edit**

Add a reverse row beginning at 0. The predecessor gives 0 by truncation, then successor gives 1. Label the composites g ∘ f and f ∘ g with their respective domains.

### Page 28 · Shift by three

The example proves zero is absent from the image. The next page assumes the learner has already identified every omitted value and knows why left inverses can differ there.

**Proposed edit**

Ask for the full image and supply the short argument. Every x + 3 is at least 3. For y ≥ 3 the input y − 3 maps back to y.

### Page 29 · From inverses to sums

The definition uses length n with final index n − 1. In Nat the subtraction at zero gives zero, so the phrase “0 through n − 1” can incorrectly suggest one term.

**Proposed edit**

Use “all i satisfying 0 ≤ i < n” as the primary definition. Display total a 0 = 0 and total a 1 = a(0) beside it.

### Page 30 · Splitting finite sums

The worked arithmetic example pairs extremes. It verifies the value 50 but misses a chance to demonstrate the new shifted-index lemma.

**Proposed edit**

First split at m = 2 and n = 3. Show (2 + 6) + (10 + 14 + 18) = 8 + 42, then retain the pairing argument as a second check.

### Page 31 · Cantor’s diagonal

The phrase “opposite membership decision” suggests a decision algorithm is available for every F. The Lean construction takes only a proposition and negates it, even for undecidable membership.

**Proposed edit**

Replace that phrase with “define D(x) to mean ¬F(x,x)”. Display the two arrows P → ¬P and ¬P → P, then derive ¬P before applying the second.

### Page 32 · Enumerating the evens

Exercise 2.5.2 introduces remainder notation before Chapter 4. Students who know the existential definition EvenN must infer why the alternate test describes the same target.

**Proposed edit**

Introduce m % 2 as the remainder in m = 2q + r with r equal to 0 or 1. Derive the equivalence with EvenN and point to the split on p. 19.

### Page 33 · Two-state matrices

The chapter promises a counting interpretation for matrix multiplication but immediately expands scalar expressions. Whether rows denote sources or destinations remains unclear.

**Proposed edit**

Label entry M(i,j) as the number of moves from j to i for column vectors. For a fixed departure and arrival, mark the two possible intermediate states and add their products.

### Page 34 · Matrix composition

Squaring the same matrix cannot reveal an order error. The first exercise does reveal one, but its final Lean line checks only inequality of the products.

**Proposed edit**

Keep the worked square. Supplement orderMatters with the two actual output columns on (1,0) and label each arrow “swap” or “project” so the witness in the prose is explicit.

### Page 35 · Interleaved streams

The table uses A and B for the instruments immediately after A is introduced as the common type of their readings. The letters have competing meanings.

**Proposed edit**

Rename the instruments Left and Right in the table. Include a row of readings L(0), R(0), L(1), R(1), L(2), R(2) so quotient and remainder can be read together.

### Page 36 · Function equality in pairs

The recovery proof opens with two kinds of extensionality, both easy to overlook in a first course. The chapter repeats the name recover from p. 28 in another context.

**Proposed edit**

Before the listing, split the pair equality into two stream equalities and then into equalities at index i. Print the relevant namespace or fully qualified link for each recover theorem.

### Page 37 · Bijection of recordings

The two solutions establish injectivity and a right inverse but the promised bijection is left to the reader to assemble.

**Proposed edit**

Finish with a boxed two-line conclusion. The recovery identity makes weave injective by cancellation. The replay identity gives the preimage separate s for every s, proving surjectivity. Link both lines to the general inverse rules.

## 3. Algorithms and growth

### Page 38 · Search and termination

The shrinking-list explanation is given twice. The crucial correspondence between the list constructors and the membership cases is embedded in the tactic simp.

**Proposed edit**

Replace the repeated explanation with k ∈ [] being impossible and k ∈ (x :: xs) ↔ k = x ∨ k ∈ xs. Identify the exact branch in which the induction hypothesis becomes usable.

### Page 39 · Tracing linear search

The paragraph counts comparisons for a hit and a miss, but tracePair certifies only the two Boolean answers. A novice could mistake the evaluation for a cost proof.

**Proposed edit**

Add a trace with inspected prefixes [8,3] and [8,3,5,3]. Label the comparison counts as predictions, then refer to cost on p. 42 for their formal test.

### Page 40 · Quantifiers in growth bounds

Two paragraphs warn against a variable multiplier. The role of the threshold is less clear, particularly when either function vanishes at small inputs.

**Proposed edit**

Replace the repeated warning with f(n) = n + 1 and g(n) = n. Show that c = 2 works from N = 1 and that no c works at n = 0.

### Page 41 · Choosing a growth constant

The example establishes the best starting point for c = 8. The wording “How late” can be read as a question about a largest admissible threshold, which does not exist.

**Proposed edit**

Ask for the earliest valid threshold with the multiplier fixed. Compare c = 9, for which 24 ≤ 2n gives N = 12. Explain why any later start also works.

### Page 42 · A worst-case cost model

The chapter switches from bounds on functions of n to costs on individual inputs. The mathematical connection between these two levels remains verbal.

**Proposed edit**

Define W(k,n) as the greatest comparison count over lists of length n for fixed key k. Use the bound on this page and the attaining list on p. 43 to justify existence of this maximum.

### Page 43 · Tightness of the search bound

The proof gives a worst case for every length and the takeaway warns against reversing fullMiss. The reader can now extract a stronger characterization of all worst cases.

**Proposed edit**

Add a challenge with solution. For nonempty lists, equality with length holds precisely when every entry before the last differs from k. Explain why the last comparison may succeed or fail.

### Page 44 · Binary-search invariant

The term “monotone” may suggest increasing Boolean values, yet the predicate changes from true to false. The phrase “two to the power k − 1” also leaves exponent grouping unclear.

**Proposed edit**

Say “a nonincreasing Boolean test with first false index b”. Print the bound as 2^(k − 1) and write m = ⌊(l + r)/2⌋ above the trace.

### Page 45 · Why the interval shrinks

The proof delegates both width estimates to integer division and omega. The crucial rounding argument is exactly what students need to reconstruct for a different endpoint convention.

**Proposed edit**

Set d = r − l. The left width is ⌊d/2⌋. When the right branch is possible its width is d − ⌊d/2⌋ − 1 ≤ ⌊d/2⌋. Compare that common bound with 2^k.

### Page 46 · Insufficient probes

The example proves this algorithm fails at one cut. The hint on p. 45 also suggests a lower bound for all deterministic binary strategies, which is a separate assertion.

**Proposed edit**

Add the decision-tree argument. Two replies allow at most four transcripts. Five possible cuts force a shared transcript, so one output must be wrong. Label this general lower bound separately from insufficient.

## 4. Number theory and cryptography

### Page 47 · Multiples and remainders

The zero-divisor caveat appears twice while uniqueness in the division algorithm receives no justification. The tray model already supplies an intuitive route to that result.

**Proposed edit**

For d > 0 place n in one interval [dq,d(q + 1)). Explain why consecutive intervals do not overlap and why the offset is the unique remainder. Link back to Fits on p. 18.

### Page 48 · Positive clock sizes

The prose requires m > 0 while the proof term for revolutions leaves _hm unused. Readers may wonder why the formal calculation accepts a broader input range.

**Proposed edit**

Explain that the library identity still reduces at m = 0 because the added term vanishes. Keep positivity for the interpretation as a clock and the inequality r < m.

### Page 49 · Bit weights and word length

Two digit orders occur within a few lines. The value 13 is correct, but reading the same symbols in the other convention yields 11, an easy error to miss.

**Proposed edit**

Put the weights 1, 2, 4, 8 directly above the four bits, then show the reversed weights beneath them. Identify which end of the list the recursion removes.

### Page 50 · The gcd at zero

The phrase “greatest common divisor” can suggest numerical maximality even at (0,0), where every positive integer divides both inputs. The page uses divisibility as its ordering.

**Proposed edit**

State explicitly that “greatest” here means every common divisor divides g. Contrast (0,12) with (0,0), and give a one-line reason why the latter has no greatest common divisor in ordinary numerical order.

### Page 51 · Uniqueness of the gcd

The solution invokes antisymmetry of divisibility on Nat as a black box. This is the step that turns the universal property into actual equality.

**Proposed edit**

Add a short proof. If one number is zero, its divisibility of the other forces both to be zero. Otherwise both multiplication witnesses are positive, giving opposite numerical inequalities and hence equality.

### Page 52 · Arrival on a wheel

“Five more turns” can mean five full revolutions or five advances of six stops. The calculation uses advances, and the chart labels these as units of time.

**Proposed edit**

Use “step” for one advance and “revolution” for 15 stops throughout. Add columns 5 and 6 to the trace to show the return to positions 0 and 6.

### Page 53 · Bank collisions in a finite model

Figure 4.5 marks repeated residues by color alone. The shared scope note mentions stride three even though this page explicitly compares strides two and three.

**Proposed edit**

Connect matching columns in the stride-two row, such as lanes 0 and 4. State that the picture fixes base zero and that p. 54 treats arbitrary bases, with no timing assumptions.

### Page 54 · Differences of lane numbers

The proof uses address differences without specifying their domain. Unordered i and j make a literal translation using truncated natural subtraction misleading.

**Proposed edit**

Either work with integer differences explicitly or assume i ≤ j by symmetry before subtracting. For stride three, lanes 1 and 5 use different banks even though 1 − 5 truncates to 0 in Nat.

### Page 55 · The round-trip condition

“The odd-stride result” sounds more general than spread, which fixes stride three. The second half of the page repeats the left-inverse argument from Section 2.3.

**Proposed edit**

Use “the stride-three result”. Introduce RoundTrip as the earlier left-inverse law with the substitutions f = enc and g = dec. Retain the explicit boundary on what functional correctness establishes.

### Page 56 · Unused outputs

The spare example gives a particularly clear distinction between a left inverse and a right inverse. The prose never computes what happens to the unused output when the operations are reversed.

**Proposed edit**

Trace (true,true) through projection and re-encoding. Its image is (true,false). Mark which coordinate changes, then ask why this does not contradict recovery for every original Boolean.

### Page 57 · Two clock readings

The claim about multiples of 35 precedes the calculation that explains it. Coprimality is named without a definition in this section.

**Proposed edit**

Define coprime by gcd equal to 1. After deriving t = 35k + 17, write a second success as u = 35j + 17 with u ≥ t. Then u − t = 35(j − k) proves the gap directly.

### Page 58 · Successive coincidences

The final parity example shows an incompatible pair of readings. It may leave readers thinking any shared factor prevents synchronization.

**Proposed edit**

Pair it with compatible clocks of periods 4 and 6, both reading 1. List 1, 13 and 25, and verify that adding 12 preserves both readings. Ask why 24 is also a period.

## 5. Induction and recursion

### Page 59 · The growing square

The lesson returns to the odd-sum identity from p. 31 and promises a geometric interpretation. The page shows no diagram and introduces a new recursive function for the same sum.

**Proposed edit**

Draw a 3 × 3 square with two new strips of three and a separate corner. Show that odds n and total (fun i ⇒ 2i + 1) n have matching initial values and recursions.

### Page 60 · Borders and concentric squares

The four odd increments correspond to enlarging side length by one at a time. A centered grid of tiles naturally grows outward by two units of side length per complete ring.

**Proposed edit**

Distinguish these constructions. A centered 8 × 8 square grows to 10 × 10 by adding 36 tiles and to 12 × 12 by adding 44. Pair the four odd increments to recover those counts.

### Page 61 · Strong induction diagram

The bottom row of Figure 5.2 extends beyond its shaded area and obscures the caption. The caption refers to columns although the repeated +3 steps run horizontally.

**Proposed edit**

Increase the figure’s reserved height and move the caption below all three circles on the last row. Use “Each row stays in one residue class, for example 8 → 11 → 14.”

### Page 62 · Descent and well-ordering

The hint advises selecting a least witness, while the written and formal solutions use strong induction. Both approaches merit comparison because they express the same obstruction in different terms.

**Proposed edit**

Insert a second proof. If any witness exists, let m be the least. The hypothesis gives a smaller witness, contradicting minimality. Then identify where the induction hypothesis supplies the corresponding contradiction in descent.

### Page 63 · An ordered binary tree

The uneven example describes a mirror that is hard to parse from nested constructors alone. Readers also meet the word “full” before seeing how unequal the branches can be.

**Proposed edit**

Draw the tree and its mirror side by side. Label the root’s left and right children and record three tips and two forks under each. Distinguish the ordered shapes despite the matching counts.

### Page 64 · Counts and shape

The statement that recovering shape is stronger than preserving a count is correct, but the page does not illustrate how much information counting discards.

**Proposed edit**

Use the two trees from p. 63 as a counterexample to “same tip count implies same ordered tree”. In the next paragraph call the head the low bit to keep the direction of reading unambiguous.

### Page 65 · Repeated squaring

The digit example 101 is unchanged when reversed. It cannot catch the place-value error that the low-first convention is intended to prevent.

**Proposed edit**

Add a second trace with [false,true,true]. The tail returns 3, then 27, then 729 for base 3. Contrast this with exponent 3 if a reader takes the leftmost bit as the highest.

### Page 66 · Finding an invariant

Figure 5.5 verifies the invariant numerically but the text presents a + 3n before explaining how one might discover it.

**Proposed edit**

Begin with a candidate a + cn. For n > 0 compare (a + 3) + c(n − 1) with a + cn. Equality forces c = 3. Then use the table to distinguish the preserved expression from the decreasing counter.

### Page 67 · Generalizing the accumulator

The proof correctly generalizes a. A beginner may still miss the difference between an induction hypothesis valid at the initial a and one valid at the next state.

**Proposed edit**

Display the needed instance run n (a + 3) = (a + 3) + 3n just before the tactic proof. Underline the changed argument and identify the role of generalizing a.

### Page 68 · Reading the stack trace

Figure 5.R gives a complete instruction trace without first naming the source expression. The distinction between an existing stack and a future instruction suffix is easy to lose.

**Proposed edit**

Place 2 + (3 + 5), initial stack [9] and empty suffix immediately above the table. Mark 9 as an existing entry and point out where each subexpression finishes.

### Page 69 · The addition instruction

“A missing operand” makes none sound like an underflow error, although none is the addition opcode and the stack may contain two valid operands. Option also appears without a short key.

**Proposed edit**

Introduce the instruction type before exec. Write “some n means push n. none means add the top two stack values.” Explain separately what addTop does if fewer than two values are present.

### Page 70 · Reordering subexpressions

The exchange argument uses both the compiler theorem and commutativity, which serve different purposes. Students could infer that any binary operator allows the same exchange.

**Proposed edit**

Trace a nonempty continuation, such as adding the compiled result to the 9 from p. 68. Then compare 5 − 2 with 2 − 5 on Nat and identify the step that would fail for subtraction.

## 6. Counting

### Page 71 · What a product counts

The introduction repeats its checklist about order and repetition. The unusual argument order grid ys xs places cuts first in the call while fabrics appear first in each pair.

**Proposed edit**

Replace the second checklist with a tiny example using fabrics [4,4] and cuts [1]. It produces two occurrences of the same pair. Label the outer iteration and the argument order explicitly.

### Page 72 · Changing the order of choices

The example prints only the original list. The exchange proof establishes equal lengths, leaving the difference in enumeration order and coordinate order entirely verbal.

**Proposed edit**

Print the swapped result [(1,4),(1,7),(2,4),(2,7)] immediately below the original. Ask the reader to find the image of (4,2) and explain why it changed position.

### Page 73 · Server loads and sharpness

The example correctly forces a server to receive five jobs. The reader might wonder whether the two remaining jobs above 21 force a sixth job on some server.

**Proposed edit**

Exhibit [5,5,5,4,4]. Its sum is 23, its length is five, and no server receives six. Label this witness as the reason the guaranteed maximum cannot be raised.

### Page 74 · Capacity by contraposition

Exercise 6.2.2 asks for the contrapositive, its hint proposes induction, and the solution uses the earlier overflow theorem. The competing instructions obscure how the proof methods are related.

**Proposed edit**

Change the first hint to “Assume the sum is too large and obtain a violating member.” Retain the induction hint as a second method and give the step a + sum(xs) ≤ k + length(xs)·k.

### Page 75 · Committee counts

Figure 6.3 gives a clear two-person example. The jump from that table to the recursive definitions leaves the two summands in choose unnamed and k! unexplained in prose.

**Proposed edit**

Choose C as the distinguished candidate. Partition the committees into AC, BC and the remaining AB. Label these branches “include C” and “exclude C”, and define factorial as the product of successive role counts.

### Page 76 · Ordering factor

The natural proof switches to a subtraction formula restricted to feasible requests. The formal theorem uses a stronger additive identity for every m and j, explained only in the next takeaway.

**Proposed edit**

Move the explanation of shift before its first use. Partition all m extensions of each j-list into j forbidden repetitions and the legal extensions. State what happens when there is no j-list.

### Page 77 · Boundary cases for selections

The two results handle k > n and k = n separately. Their connection to the last nonzero entry in a row of committee counts remains unstated.

**Proposed edit**

Use orders and fullOrder to obtain n! = C(n,n)n!. Justify cancellation by positivity of factorial, including 0! = 1. Then ask how tooMany forces the next committee count to vanish.

### Page 78 · Prefixes of Pascal’s triangle

The sentence “A term x can come from either choosing a distinguished factor or leaving it alone” obscures which power is being counted. The code also introduces c after choose on p. 75.

**Proposed edit**

Write “For x^(k+1), choosing x from the distinguished factor leaves k further choices. Choosing 1 leaves k + 1.” Identify c as the same recurrence used for committees.

### Page 79 · Answer to the cover question

The proof establishes doubling through the shifted prefix. Its final interpretation assumes familiarity with polynomial evaluation, even though a direct subset argument is available.

**Proposed edit**

Add the direct answer. Each old subset yields exactly two new subsets by excluding or including the new element. Removing that element recovers the old subset. Refer back to the cover and keep the algebraic proof.

### Page 80 · Counting separators

Figure 6.5 uses numbered positions beginning at 1. The text moves immediately to a recurrence in two parameters and leaves much of the lower page unused.

**Proposed edit**

Add the boundary pictures for one tray and for zero tiles. Give the pair of branches for two tiles and one bar, showing the three allocations (0,2), (1,1) and (2,0).

### Page 81 · Stars and bars

The proof interleaves a bijective explanation with nested induction. The Lean statement identifies two recursive counts, while the actual encoding of allocations comes later.

**Proposed edit**

Label the two arguments separately. Explain why the zero-tile branch requires C(b,b) = 1 and why beyond supplies the extra zero. Link the reader to the inverse maps on pp. 82–84.

### Page 82 · Positive occupancy

The proof removes a compulsory tile from each tray. The Lean declaration reduced evaluates ways 2 2 but does not state the correspondence with positive allocations of five tiles.

**Proposed edit**

Give the forward and inverse maps (a,b,c) ↦ (a − 1,b − 1,c − 1) and (u,v,w) ↦ (u + 1,v + 1,w + 1). Add the positivity hypotheses to a separate formal equivalence.

### Page 83 · Inverse maps for separator words

The two directions occupy nearly the entire page, but the headings do not distinguish injectivity from surjectivity. Their inductions also run over different data.

**Proposed edit**

Label recoverTrays “induct on the remaining trays” and recoverWord “induct on the word”. Apply both to the boundary case of two empty trays separated by a single bar.

### Page 84 · Restricting the bijection

The inventory lemma counts symbols after encoding. The prose immediately concludes that the inverse maps also preserve fixed totals, without showing how this follows for an arbitrary word.

**Proposed edit**

Set (a,xs) = splitWord w. Replace w by encode a xs using recoverWord, then apply inventory. Write out both resulting count equalities before switching to masks.

### Page 85 · What membership proves

The example says the length-one output contains false and true, though its entries are singleton lists. This distinction matters because masks returns a list of lists.

**Proposed edit**

Write masks 0 = [[]] and masks 1 = [[false],[true]] side by side. Ask why the first has length one and why both of its brackets matter before doubling the output.

### Page 86 · Duplicate-free enumeration

The takeaway says comparison of counts rules out repeats without restating the indispensable coverage hypothesis. A list can have the correct length and still omit an expected word.

**Proposed edit**

Use [[false],[false]] at length one. It has two entries but misses [true]. Then state explicitly that coverage together with equal finite counts excludes duplication, and distinguish the direct Nodup argument.

### Page 87 · A reusable prefix lemma

The proof of distinctBlocks almost repeats uniqueMasks. Its real extra content is that the two input families may differ, including in their lengths.

**Proposed edit**

Show the specialization with false, true and two copies of masks n. Then give a second application with unequal families and explain why distinct heads alone separate the blocks.

### Page 88 · Merging workloads

The solution computes the 21 conflicts and 24 separated pairs. The relation between these counts and the division-free formula can be shown without another recurrence.

**Proposed edit**

Draw the 10 × 10 grid of ordered job pairs in four blocks. Identify the ten diagonal cells and the two 6 × 4 cross-block rectangles. Explain why every unordered pair appears twice.

### Page 89 · Improving a split

The page ends after one local move, with space to explain why an optimal assignment follows from the same reasoning. The printed theorem certifies a single strict improvement.

**Proposed edit**

Trace (8,2) → (7,3) → (6,4) → (5,5) with costs 29, 24, 21, 20. Prove that the load gap falls by two and that every balanced split of a fixed total has the same cost.

## 7. Discrete probability

### Page 90 · A missing dice grid

The text refers to an “unshaded five-by-five corner” and eleven other cells, yet the printed page has no six-by-six grid. The geometric explanation depends on a figure the student cannot see.

**Proposed edit**

Insert the grid with both dice labeled 1 through 6. Shade row six and column six with a single mark at their intersection. Caption the two counts 36 − 25 and 6 + 6 − 1.

### Page 91 · Counts versus formal shares

The declaration disjointSum concerns rational addition. It contains neither events nor a disjointness hypothesis, which readers must supply before interpreting a + b as a union weight.

**Proposed edit**

Use the two six-events as a counterexample to naive addition. Their shared double six would be counted twice. State explicitly which part of the argument is about sets and which part is checked by disjointSum.

### Page 92 · Sampling a list

The opening asks readers to sample uniformly from any finite list. The count theorems allow an empty list, for which a uniform choice of position is impossible.

**Proposed edit**

Add “Choose a nonempty finite list” to the experiment. Keep splitCount and bounded unrestricted. Show how a positive length and a cast from Nat to Rat let unitInterval apply to the observed fraction.

### Page 93 · Conditioning on zero mass

The four cell formulas are repeated. The sentence “A zero conditioning column has no outcomes” fails for weighted spaces that include outcomes of weight zero.

**Proposed edit**

Replace the second list of cells with “A column of total mass zero cannot be normalized, even if it contains outcomes.” Illustrate with two points weighted 1 and 0, conditioning on the second alone.

### Page 94 · Independence of a complement

Exercise 7.2.1 is titled “Condition on the complement”, but its assertion remains valid at b = 1 when that conditional probability is undefined. The workshop heading stands alone at the foot of the page.

**Proposed edit**

Rename the exercise “Independence from the complement”. Ask separately why conditioning needs b < 1. Move the workshop title to p. 95 with its theorem.

### Page 95 · Feasible probability tables

The words “above” and “below” can suggest strict inequalities, although feasible includes equality throughout. The later formula for posterior switches from a, b and j to three new names.

**Proposed edit**

Print max(0,a + b − 1) ≤ j ≤ min(a,b). State that equality permits an empty cell. Label p, hit and stray with 100/10000, 90/100 and 495/9900 from the sorter table.

### Page 96 · Which population is sampled?

The worked example changes 10,000 observations to 2,000, and the exercise hint then suggests 10,000 while its solution uses 200. This distracts from the change in prior.

**Proposed edit**

Keep 10,000 as the common population. Compare 90/(90 + 495) = 2/13 with 900/(900 + 450) = 2/3. Explain that only the proportions of marked and unmarked items changed.

### Page 97 · An undefined proportion

The workshop promises a distinction between no observed flags and a genuine fraction of zero. Its three test cases include no flags and two positive fractions, so one promised case remains unseen.

**Proposed edit**

Add amongFlags 0 5 = some 0 alongside amongFlags 0 0 = none. Explain that five flags with no genuine marks give a well-defined answer, while an empty flagged group cannot be sampled.

### Page 98 · Linearity and probability laws

Law is an unrestricted list of rational pairs. The theorem covers the empty list and negative weights, although neither describes an ordinary probability distribution.

**Proposed edit**

Label avg a weighted sum first. Before the two-point example verify that both weights are nonnegative and total one. Include a short check showing that doubling all weights doubles avg and destroys normalization.

### Page 99 · The distribution of a sum

The table reports three variances before the derivation. The coefficient a + b − 2j for exactly one success is given without displaying its two disjoint components.

**Proposed edit**

Add the equality P(S = 1) = (a − j) + (b − j). Include the weights at 0, 1 and 2 for the independent case, namely 1/4, 1/2 and 1/4.

### Page 100 · Holding marginals fixed

The page verifies the identical and complementary cases from Figure 7.R. The middle row, which provides the natural comparison for the covariance calculation, has no corresponding worked check here.

**Proposed edit**

Insert the independent case with j = 1/4. The squared deviations from one are 1, 0 and 1, so the weighted variance is 1/2. Ask the reader to predict the sign of each correction.

### Page 101 · Variance and covariance

The solution invokes the second-moment identity without deriving it, then introduces the word covariance in the takeaway. The page leaves enough room to supply both arguments.

**Proposed edit**

Expand E[(S − m)²] as E[S²] − 2mE[S] + m² using total mass one. Define covariance as E[XY] − E[X]E[Y]. For indicators XY is one precisely on joint success, so E[XY] = j.

## 8. Advanced counting techniques

### Page 102 · The first tile determines the branch

The empty-strip convention is stated twice. Figure 8.1 lists the counts but does not show why the two recursive blocks are exhaustive and disjoint.

**Proposed edit**

Replace the repeated sentence with a small branching figure for width four. A square leaves width three and a domino leaves width two. Link the two groups of three and two completions to p. 103.

### Page 103 · Generator length and legal objects

The theorem size counts generated entries. Calling them all tilings already assumes both coverage and uniqueness, which the subsequent workshop proves separately.

**Proposed edit**

Introduce three questions beside the worked list. How many entries appear? Does membership exactly express legality? Can an entry repeat? Link these to size, exactTiles on p. 105 and distinctTiles on p. 106.

### Page 104 · An independent legality test

The workshop defines a legal strip but gives no example separating the width condition from the allowed-piece condition. Most of the page below the definition is empty.

**Proposed edit**

For target width four, compare [1,2,1], [1,3] and [1,2]. The second has the right total but an illegal piece, and the third has legal pieces but the wrong total. Add Legal 0 [].

### Page 105 · Exact generation by induction

The phrase “prefixes precisely these two lists” blurs two families of suffixes with two individual words. The proof also compresses both implications into one description.

**Proposed edit**

Write separate soundness and completeness paragraphs. In one direction prepend the allowed width to a legal suffix. In the other remove the head, compute the remaining width and invoke strong induction on that smaller width.

### Page 106 · Uniqueness for a recurrence

The tiling proof repeats the distinct-prefix argument of p. 87. The next section explains uniqueness of natural solutions, which readers might mistake for existence for arbitrary starting values.

**Proposed edit**

Reuse distinctBlocks with labels 1 and 2. Use the saved space to test a(0) = 1 and a(1) = 0. The recurrence demands a(2) + 6 = 0, so no natural sequence has those data.

### Page 107 · Two initial values

The uniqueness proof invokes cancellation without displaying the equal summand. The exercise spells out powers in a way that obscures the formula.

**Proposed edit**

Show a(n+2) + 6b(n) = 5b(n+1) = b(n+2) + 6b(n). Cancel on the right, then set the candidate in type as a(n) = 2ⁿ + 3ⁿ. Ask why the same argument cannot start with a(0) alone.

### Page 108 · Existence and the merge budget

The nonexistence example is easy to miss in the transition from recurrence solutions to a new sorting problem. Figure 8.3 leaves readers to infer how the columns interact.

**Proposed edit**

Give the contradiction a(2) + 6 = 0 its own line. Add a total row of 17 and a sentence deriving the middle subtotal from two merges of four items, at most three comparisons each.

### Page 109 · Induction on merge height

The theorem is phrased entirely in words, and the proof jumps from the expanded cost to the induction result. The correction term is the key idea.

**Proposed edit**

Write B(h) + 2ʰ = h·2ʰ + 1 and group the next expression as 2(B(h) + N) + 2N − 1. Substitution now takes one line. Mark the use of N ≥ 1 next to the subtraction.

### Page 110 · Formal multiplication

The transition to power series presupposes a rule for multiplying coefficient sequences, so the role of the shift can seem arbitrary.

**Proposed edit**

Define the coefficient of degree n in AB as the finite sum of a(k)b(n−k) for 0 ≤ k ≤ n. With B = 1 − rx only k = n and, for n ≥ 1, k = n−1 survive. Derive factor from this line.

### Page 111 · The geometric series

“Constant series one” could mean the sequence of all ones to a reader just learning the difference between a series and its coefficients.

**Proposed edit**

Display (1, r, r², …) and its product (1, 0, 0, …) side by side. Use r = 1 to contrast these two sequences, then keep the negative example to demonstrate why the coefficient type matters.

### Page 112 · Recovering coefficients

The inverse proof jumps from equality of functions to a recurrence in one line of Lean. The following counting section repeats its introduction in prose.

**Proposed edit**

Explain congrFun h (n+1) by writing a(n+1) − r·a(n) = 0. Replace the four verbal test cases below with a two-column indicator table, reserving separate rows for 01 and 10.

### Page 113 · Counting repeated entries

The sample has no entry that passes only the parity test. The requested three-test identity is left implicit, including the side on which the triple term belongs.

**Proposed edit**

Add 4 to the sample as a quick variation, giving 3 + 3 − 2 = 4 successes. State the exercise target as union plus all three pair counts equals all three singles plus the triple count.

### Page 114 · From tests to schedules

The sieve relies on divisibility by 15 without explaining why the overlap has that period. This step carries the arithmetic content of the application.

**Proposed edit**

Given d = 3k and 5 dividing d, use coprimality to infer that 5 divides k. Include the immediate converse. Point to days 3, 5 and 15 as representatives of the three occupied cases.

### Page 115 · The quotient step

The proof of the closed counter repeats the update rule but leaves the change in the quotient unproved. Four levels of case splitting obscure the small number of cases that matter.

**Proposed edit**

Write n = 3q + r with r in {0, 1, 2}. Tabulate the new quotient q, q, q+1, respectively. Label the final case as exactly the day on which the counter advances.

### Page 116 · A formula for free days

The exercise promises a count but the displayed code gives only an additive identity. The next section also reveals the strip-cut argument before the exercise is posed.

**Proposed edit**

Solve explicitly for F(n) = n + ⌊n/15⌋ − ⌊n/3⌋ − ⌊n/5⌋ and test n = 16, giving nine free days. Move the crossing-domino paragraph to the solution on page 118.

### Page 117 · Tiling coefficients

The page calls t(7) a tiling count before tying the integer recurrence to the concrete generator. The printed definition of op hides why its first two cases differ.

**Proposed edit**

Label 21 as the coefficient and point to page 119 for its interpretation. Annotate op at degree one with “no term from the double shift” and at degree zero with “no shifted terms.”

### Page 118 · Two proofs of the cut identity

The combinatorial solution and the induction in Lean are complementary, but the omitted base calculations make the second argument hard to reconstruct.

**Proposed edit**

Name the two sides L(n) and R(n). Show that both give T(m+1)+T(m) at zero and 2T(m+1)+T(m) at one. Then state the recurrence common to L and R, linking it to the two recursive calls.

### Page 119 · From legal words to coefficients

The page leaves ample room below the conversion proof. Its last line concerns a numerical count, so readers must reconstruct how legal tilings and multiplicities entered the argument.

**Proposed edit**

Use the space for a worked chain from legal words through exactTiles, distinctTiles and size to coefficientCount. List the three width-three words 111, 12 and 21 and recover the same coefficient from Figure 8.R.

## 9. Relations

### Page 120 · Reflexivity on the support

Two consecutive paragraphs define a binary relation. The project example could also be misread as claiming that sharing a project is transitive.

**Proposed edit**

Keep one definition and draw three people with projects AB and BC. Explain why A and C need not share one. Then use a separate two-person group and one isolated person to illustrate the theorem under both hypotheses.

### Page 121 · Two counterexamples

The examples each violate a different condition, but their conclusions sit far apart and the final reminder discusses only the isolated point.

**Proposed edit**

Add a two-row comparison. Nearby is reflexive and symmetric, yet fails transitivity at 0, 1, 2. The singleton relation is symmetric and transitive, yet lacks the diagonal at 0. Have readers identify the active set in each case.

### Page 122 · A lossless join

The combined table shows extra rows without showing the projected tables that generate them. It is also easy to mistake a sufficient dependency for a necessary one.

**Proposed edit**

Display SC = {(Ada, Logic), (Ben, Logic)} and CR = {(Logic, 1), (Logic, 2)}. Trace Ada’s spurious row through both. Explain why the complete four-row table rejoins losslessly even though Logic has two rooms.

### Page 123 · Boolean witnesses for a join

The example gives only the endpoints of the supporting rows. Lab also silently treats the course bit as irrelevant, although this matters to the counterexample.

**Proposed edit**

Write both triples (false, true, false) and (true, true, true), underline their common middle entry and mark which coordinates survive. For the second solution, supply the missing reverse implication using witnesses c and a.

### Page 124 · Boolean matrix products

Despite the heading, the reader sees no matrix. Tick has a unique successor, so its square cannot illustrate the difference between counting and testing for existence.

**Proposed edit**

Replace the repeated explanation of Boolean products with row (1, 1) and column (1, 1). The ordinary dot product is 2. The Boolean product is true, with either index serving as witness. Retain the finite-index qualification.

### Page 125 · Composition and closure

Nested existential witnesses occur in a different order from the written walk. The next section uses another representation of the same chain without showing how it is built.

**Proposed edit**

Draw x → u → v → z with the first two arrows bracketed, then the last two. For the station example, write extend (extend (stay A) AB) BC and identify BC as the edge removed by induction.

### Page 126 · Concatenating trips

The hint for Exercise 9.4.1 points toward the trip whose first edge comes first. That is the first trip, whereas extend removes the last edge and the given proof inducts on the second trip.

**Proposed edit**

Replace the hint with “Which trip contains the final edge of the concatenation? Remove that edge and keep the first trip available.” Annotate the stay case with the unchanged first trip p.

### Page 127 · A barrier and an overlap

The travel problem allows any strictly increasing transfer rule. The displayed noDrop theorem specializes to the relation containing every increasing pair. The broader conclusion is available directly from least.

**Proposed edit**

State the general version with R a b implying a < b. Compose this implication with a < b implying a ≤ b in the containment argument. Label noDrop as the special case and retain the independent class-overlap argument below.

### Page 128 · Coarsening a partition

The solution gestures toward a constant map without showing two classes actually merging. The opening clock example already supplies an intuitive model for the converse.

**Proposed edit**

Take f(n) = n mod 12 and g(k) = k mod 2. The hours 5 and 7 differ under f and coincide under g after f. Ask what happens if g is injective on the labels actually used.

### Page 129 · Resource order

The table records a join but omits competing upper bounds. Readers may read “least” as just one machine for which no coordinate can be reduced.

**Proposed edit**

Add (5, 6) as another feasible machine and (4, 4) as a failed one. Show that every common upper bound needs at least four cores and five memory units, which forces (4, 5) below each of them.

### Page 130 · Universal property of the join

The two exercises establish leastness but omit its useful consequence, uniqueness. The final scheduling comparison repeats the previous page.

**Proposed edit**

Replace the repeated takeaway with a three-line corollary. If J and K are both least upper bounds, leastness gives Fits J K and Fits K J. Apply antisymmetry to conclude J = K. Link each step to the corresponding exercise.

### Page 131 · Changing representatives

The prose switches from road networks to floors before giving the floor travel rule. The stability statement also omits its transitivity hypothesis in the local English wording.

**Proposed edit**

State “Assume R is transitive” at the theorem. Draw the forward route u → x → y → v and its counterpart x → u → v → y. Move the floor analogy inside the example, after defining the allowed travel.

### Page 132 · Equality of component labels

The heading “Antisymmetry on component labels” precedes the definition of the order relation. The exercise proves equality from two trips, an ingredient of the order proof on the next page.

**Proposed edit**

Retitle the exercise “Mutual reachability gives equal tickets.” Explain that funext compares the labels at z and propext converts the two membership implications into equality. Reserve the order law for the workshop conclusion.

### Page 133 · The order on actual labels

The Lean signature of before accepts arbitrary predicates. The theorem quantifies over labels represented by vertices, a restriction whose necessity is easy to overlook.

**Proposed edit**

Show that on a nonempty reflexive graph the empty predicate cannot equal a ticket, since each vertex belongs to its own ticket. Thus before fails reflexivity on that predicate. Mark the represented domain explicitly beside componentOrder.

## 10. Graphs

### Page 134 · Certificates of nonreachability

“A closed set proves it is not” omits the separation requirement. The entire vertex set is always closed, even if every pair is connected.

**Proposed edit**

Say that a set closed under outgoing edges certifies failure of a route only when it contains the source and excludes the target. Cross-reference the proof on page 140. Replace the repeated report paragraph with a one-way arrow and a discarded loop.

### Page 135 · Minimality of undirected adjacency

The backward branch uses two different symmetries in a single sentence. Learners can miss that moving the report itself backwards is unavailable.

**Proposed edit**

For an incoming report D y x, write x ≠ y, then y ≠ x, then E y x by keep, finally E x y by symmetry. Reuse 7 and 8 to show that requiring reciprocal reports would remove this edge.

### Page 136 · Bipartition and the five-cycle

The D and E vertices in Figure 10.2 overlap the caption. The text asserts that the five-cycle is triangle-free without showing why.

**Proposed edit**

Increase the figure height until all vertices and labels clear the caption. Point out that each vertex has exactly two neighbors and those neighbors are nonadjacent. Then apply twoMoves twice to the four-edge chain from A to E.

### Page 137 · Odd closed walks

The triangle proof and the five-step workshop repeat the same calculation with different lengths. The general mechanism is within reach here.

**Proposed edit**

Finish with induction on the number of edge pairs in a walk. Each pair preserves the initial side by twoMoves. One remaining edge changes it, so an odd walk cannot end at its start. Mark this extension separately from the checked special cases.

### Page 138 · Relabeling rows and columns

The lesson explains a matrix permutation without displaying the matrix. The claim that a row-only swap can change the graph has an immediate visual demonstration.

**Proposed edit**

In vertex order false, true give Up the rows 01 and 00. Swap rows alone to get 00 and 01, producing a loop. Swap columns as well to obtain 00 and 10, exactly Down. Keep this beside reflection.

### Page 139 · Composing isomorphisms

The symbols p and q enter the exercise before their domains have been fixed. The opening paragraph of §10.4 is separated from its walk definition.

**Proposed edit**

Give the forward maps f from U to V and p from V to W, with inverses g and q. Display g(q(p(f(x)))) = x. Keep the §10.4 heading with its first constructor on the next page if reflow permits.

### Page 140 · Choosing a separating set

The hint in 10.4.2 suggests all vertices reachable from x. This valid construction requires appending an edge, whereas Walk provides a constructor for prepending one and the solution uses a different set.

**Proposed edit**

Suggest the vertices from which y is unreachable. Ask how prepending an edge could defeat membership. Contrast step with the final-edge constructor extend on page 125 to explain the choice.

### Page 141 · Two different cuts

The worked solution gives no bridge back to the suggested forward-reachability set. Students who followed the hint may think their proof failed.

**Proposed edit**

Add the alternative proof. For a walk from x to u and an edge from u to v, append that edge by induction on the walk. Thus the destinations reachable from x form a closed set, and the original hypothesis excludes y.

### Page 142 · Edge and vertex coverage

The Euler example and Hamilton exercise present two permutations of different kinds of object. A reader can mistakenly treat the vertex permutation as a sufficient test for a Hamilton path.

**Proposed edit**

Show the invalid order 1, 2, 0. Its vertices permute V, but (1, 2) is missing from E. Contrast the valid 1, 0, 2 route and identify Valid as the condition that eliminates the first ordering.

### Page 143 · Lengths and potential bounds

The contradiction 4 + 1 ≠ 3 may suggest that simultaneous Euler and Hamilton coverage is universally impossible. The result depends on the selected graph.

**Proposed edit**

Extract the necessary condition that the vertex count equal the edge count plus one. Give the directed chain 0 → 1 → 2 as a graph on which one route passes both tests. Then introduce weighted routes with a separate heading.

### Page 144 · A feasible potential

The hint asks for subtraction even though the entire development uses natural numbers. Truncated subtraction can hide a violated inequality when testing a candidate.

**Proposed edit**

Show the three inequalities directly as 3 ≤ 0 + 3, 7 ≤ 3 + 4 and 7 ≤ 0 + 9. Try replacing 7 by 8. The middle check fails, a fact a zero truncated difference could conceal.

### Page 145 · Plane moves and connectivity

The introduction repeats the two changes twice and does not immediately emphasize that the moves keep the construction connected.

**Proposed edit**

Replace the second description with two isolated points. Their counts (2, 0, 1) violate v + f = e + 2. Explain why the two moves cannot create a separate component and distinguish the construction from arbitrary plane drawings.

### Page 146 · The extra face hypothesis

The new inequality 3f ≤ 2e is stated clearly but the move rules alone do not ensure it. The table on the preceding page already supplies a counterexample.

**Proposed edit**

Use the first leaf row to check 3·1 > 2·1. Explain why the unbounded face traces the lone edge twice. Return to the triangle to see 3·2 = 2·3 and identify precisely where edgeLimit uses the hypothesis.

### Page 147 · Testing dense graph counts

The first contradiction skips the face count requested by the hint. The second uses a stronger bound without relating it to the graph’s structure.

**Proposed edit**

Derive f = 7 and 21 > 20 for the five-vertex graph. For the other example give f = 5 and 20 > 18. Explain the relevance of bipartiteness and of excluding two-edge face boundaries before invoking four sides.

### Page 148 · Two slots versus three

The Boolean obstruction duplicates the triangle argument on page 137. A reader may not recognize the same proof beneath the changed predicate names.

**Proposed edit**

Show that Proper E p for a Boolean palette unfolds to SplitBy E p, and reuse triangle. Spend the freed lines on the first seven slots, 0, 1, 2, 0, 1, 2, 0, marking why repeated labels are far enough apart.

### Page 149 · Color names and roster entries

The scheduling conclusion does not explicitly use rename to exclude every palette of size at most two. The next section states the endpoint convention twice.

**Proposed edit**

Close the coloring proof by embedding any such palette into the Booleans and applying noTwo. Replace the repeated endpoint paragraph with a comparison of the roster [0, 1, 2] and endpoint list [0, 0, 0, 1, 0, 1].

### Page 150 · What one endpoint contributes

The worked example has a valid roster, so the count factor in bump can look unnecessarily complicated. Its importance becomes visible only with repeated or missing entries.

**Proposed edit**

For roster [0, 0, 1], prepend endpoint 0 to an empty list. The total rises by two. Prepending 2 instead leaves it unchanged. State that bump applies in both cases even though the handshaking theorem needs a roster condition.

### Page 151 · Parity of the degree sum

The example rules out one impossible list. There is room to turn that computation into a general test and distinguish the simple graph setting.

**Proposed edit**

Pair the contribution of every even degree with zero modulo two. Each odd degree contributes one, so an even degree sum forces an even number of odd-degree entries. As a caution, [2] is possible with a loop but impossible on one simple vertex.

## 11. Trees

### Page 152 · Graph trees and rooted syntax

The passage from connected acyclic graphs to unique root paths and then to a recursive datatype omits a useful justification. The nodes in Tree also have ordered children.

**Proposed edit**

Explain that connectivity supplies a walk, repeated segments can be removed, and two distinct simple paths would create a cycle between a divergence and a reunion. Specify that the constructors describe finite rooted shapes with at most two ordered children.

### Page 153 · The extra leaf

The example gives a useful uneven tree only in prose and constructor notation. Readers need to keep four structural counts in mind for the following exercises.

**Proposed edit**

Draw the four-vertex tree beside small. Place a count of the outgoing edges next to each vertex, giving 2, 0, 1, 0. The total is three, which lets readers test both requested identities before beginning induction.

### Page 154 · An inconsistent decision tree

The four leaf labels of Figure 11.2 cover the caption. The drawing shows depth two and warns about five outcomes, while the caption discusses depth four and twenty outcomes.

**Proposed edit**

Reserve enough height for the leaf circles and a separate caption. Caption the drawing “Two yes-or-no questions give at most four terminal answers.” Move the twenty-outcome comparison to Exercise 11.2.1, where the depth-four bound is actually used.

### Page 155 · Depth as a varying budget

The proof correctly generalizes the budget, but a student may not see why induction with a fixed n would fail. The example uses unequal branch depths.

**Proposed edit**

Show that a bound of k+1 at the root gives each child at most k questions, so a hypothesis fixed at k+1 is too weak. Mark the example’s three answer strings Y, NY, NN and connect their lengths to depth.

### Page 156 · Attainability of twenty leaves

The lower bound for twenty outcomes and sharpness at powers of two leave open whether exactly twenty leaves are possible at depth five.

**Proposed edit**

Start with sixteen leaves at depth four. Expand four different leaves into binary questions, each adding a net one leaf. This gives exactly twenty leaves at depth five. Retain the qualification about restrictions on the questions one may ask.

### Page 157 · Traversal of a labeled tree

Tree has acquired different constructors since §11.1. Here nil represents an empty subtree, whereas the old leaf counted as a vertex. The printed snippets hide the namespace change.

**Proposed edit**

Identify the new type and write node nil a nil for a labeled leaf. Under the sample show the reflected preorder [4, 9, 1], which reverses [1, 9, 4] and illustrates the theorem directly.

### Page 158 · Reflecting twice

The two proofs rely on different kinds of equality. A student might infer the stronger tree identity from the list identity despite the warning on the previous page.

**Proposed edit**

Start each solution with its empty-tree case. Then reuse the two distinct trees with inorder [1, 2] to explain why identical outputs cannot prove twice. Add the reflected inorder [9, 4, 1] for the running example.

### Page 159 · Descending parent ranks

“Any nonroot parent has rank at most n” can be read as excluding a parent that is itself the root. The required fact concerns the parent of a nonroot vertex.

**Proposed edit**

Write “If y differs from r and d(y) ≤ n+1, then d(p(y)) < d(y), hence d(p(y)) ≤ n, even when p(y) is r.” Note that the proof does not need d(r) = 0.

### Page 160 · From parent chains to edges

The takeaway jumps from no mutual selections to a count of distinct undirected edges. A second issue is that lineClimb records parent pointers without explicitly carrying the Link check.

**Proposed edit**

For two distinct sources choosing the same unordered edge, show each must be the other’s target. Invoke noPair. Trace 3 → 2 → 1 → 0 and use line.1 to check adjacency and line.2 to justify descent.

### Page 161 · A triangle network

The figure shows two edges both labeled 7. Without distinct edge names the reader cannot tell which is second and which is third in the Lean enumeration.

**Proposed edit**

Mark the base a and the two slopes b and c. Put the omitted edge and retained total side by side for each choice. Explain why any two distinct triangle edges share a vertex and collectively meet all three stations.

### Page 162 · Maximum cost and ties

The criterion establishes optimality for a named third edge. The tie proof must also justify the second choice and distinguish two labels with equal weights.

**Proposed edit**

For (3, 7, 7), write cost(first) = 14 and cost(second) = cost(third) = 10. Point out which of these comparisons follow from criterion and which are checked by cases. Explain why second ≠ third is a separate assertion.

### Page 163 · What the code tree represents

Two consecutive paragraphs repeat the extension count. The exponent in “2 raised to the power n − k” can be mistaken for subtraction outside the power. The datatype omits unary nodes.

**Proposed edit**

Use 2^(n−k) consistently. Specify that every internal node has both children. Contrast the prefix-free family {0, 10} with {0, 10, 11} to explain why exact filling requires the full tree used here.

### Page 164 · Counting extensions

The example gives the three contributions but no sample extensions. The code counts recursively and does not itself enumerate strings or test prefix freeness.

**Proposed edit**

Display 000, 001, 010, 011 under 0, then 100, 101 under 10 and 110, 111 under 11. Explain why the first differing bit keeps the groups disjoint. Label the formal result as the recursive slot identity.

### Page 165 · Kraft equality and inequality

The solution concerns a budget shorter than the height, while the final paragraph returns to equality without restating the necessary height condition. Much of the page remains unused.

**Proposed edit**

Restore n ≥ height t before dividing. Show (4 + 2 + 2)/8 = 1 for the running code, then delete 11 to obtain 3/4. Explain that arbitrary incomplete prefix codes require an additional representation or a separate counting argument.

## 12. Boolean algebra

### Page 166 · Rows versus functions

The same four strings 00, 01, 10 and 11 denote input assignments in one paragraph and pairs of output values in the next. The chapter introduction repeats its adder goal.

**Proposed edit**

Replace the second introduction with a small legend distinguishing (x, y) from (f(0), f(1)). Separate the data comparison x == y, which returns a bit, from x = y, which states a proposition.

### Page 167 · Classifying bit functions

The four uses of rfl in equalityGate compress all the evaluation work. The identification of four possible unary functions is repeated almost verbatim from page 166.

**Proposed edit**

Evaluate agree false true explicitly and point to the second rfl. Replace one repeated list with the general count. For k inputs there are 2ᵏ rows and two independent output choices per row, giving 2^(2ᵏ) functions.

### Page 168 · Minterms and selectors

“Taking the disjunction of selected rows” leaves the selection rule implicit. An all-false table selects nothing, a boundary case that first-time readers may find puzzling.

**Proposed edit**

Say to include exactly the minterms whose table value is true and stipulate that an empty disjunction is false. Use XOR to derive (¬x ∧ y) ∨ (x ∧ ¬y) and compare it directly with mux x y (!y).

### Page 169 · Eliminating a selector

The takeaway promises a saving of every node below a duplicated branch. The theorem proves functional independence, and actual node savings depend on which subgraphs are already shared.

**Proposed edit**

Specify that equal branches let us bypass the selector. Draw a selector whose two arrows already lead to the same subgraph. In this example removing the selector saves one node while leaving all descendants in use.

### Page 170 · Completeness of NAND

Section 12.2 proves reconstruction for two bits and expansion in one bit. The text proceeds to arbitrary positive finite arity without giving the induction or constructing constants.

**Proposed edit**

Keep an input x available. Form true as NAND(x, NAND(x,x)), then negate it to get false. Repeated selector expansion reduces any truth table to constants. Substitute the three proved identities at each step and distinguish this argument from the finite gate checks.

### Page 171 · Counting shared gates

The prose counts shared signals but does not state the resulting cost of a complete NAND half adder. The carry is written using a primitive AND in the equation.

**Proposed edit**

Sketch the four NAND gates for low and add a fifth gate NAND(t,t) for the carry. Explain that this count assumes reusable wires. Keep the arithmetic identity separate from any claim about minimal gate count.

### Page 172 · Reading the Karnaugh map

The map uses the order 00, 01, 11, 10 but leaves the product groups unmarked. It is difficult to see why the vertical pair under 11 adds no coverage.

**Proposed edit**

Outline the horizontal 01–11 pair for x = 0 and the 11–10 pair for x = 1. Label them ¬x ∧ z and x ∧ y. Explain that the first and last columns are also adjacent in this ordering.

### Page 173 · Essential literals and inputs

The first exercise excludes one proposed deletion. The other product has no matching witness, so the example does not yet establish irredundancy of both terms.

**Proposed edit**

Add x = 0, y = 0, z = 1. Only ¬x ∧ z contributes on that row. Compare this single-row deletion test with the two-row test for dependence on x and keep both distinct from global circuit minimality.

### Page 174 · Reading a full adder

The footer says the evaluator returns the final carry, which may suggest a one-bit result. The Lean type is Nat and the return value includes every low bit as well.

**Proposed edit**

Change the scope note to “The evaluator returns the full sum, including the last carry.” Extend Figure 12.R with output 1000₂ and mark the carry’s weight as eight. Say explicitly that position zero is processed first.

### Page 175 · Induction with a varying carry

“Quantify over the carry before starting induction” can lead students to fix c too early. The proof needs an induction hypothesis applicable to the newly computed high bit.

**Proposed edit**

Give the induction predicate P(w) as “for every c, ripple w c equals the projected sum plus v(c).” Show the application to hi x y c and then the regrouping low + 2·high before invoking stage.

### Page 176 · Overflow and a unit increment

Three paragraphs repeat the role of the carry while most of the page remains empty. The result would change under fixed-width arithmetic.

**Proposed edit**

Retain one summary and compare the two-bit inputs 11 and 00. With incoming carries zero and one the full results are 3 and 4, while truncating to two bits yields 3 and 0. State exactly which pair oneMore compares.

## 13. Models of computation

### Page 177 · Balanced words

The prefix condition is introduced as a stronger invariant than even length. Alone it does not imply even length, since a single opening parenthesis satisfies the prefix condition.

**Proposed edit**

State the joint invariant. Every prefix has nonnegative opening balance and the complete word has balance zero. Wrapping raises interior balances by one, and concatenation begins its second word at balance zero. Mark even length as a consequence.

### Page 178 · Induction on derivations

The two-pair example does not illustrate the warning about ambiguous splits. The distinction between constructing a derivation and recognizing a unique parse deserves a concrete example.

**Proposed edit**

Contrast joining () to () with adjoining the empty word to an existing derivation of ()(). Both builds yield the same list. Explain that the induction follows the construction rules and makes no demand for a unique parse.

### Page 179 · A changing bit

Figure 13.2 lists three transitions with no time column. Its heading could be read as a complete truth table, which would then be missing the pair 00.

**Proposed edit**

Call it a trace of input 110 from state 0, with output 101. Add an initial 0-input transition to match the four-bit example on page 180, or give the complete transition table separately in a fixed row order.

### Page 180 · Decoding a change signal

The example computes only the forward output although the theorem is about decoding. It does not show how the decoder updates its own state after the first step.

**Proposed edit**

Run undo on 0101 from zero. The recovered bits are 0, 1, 1, 0, and each becomes the next state. Use the same intermediate values to illustrate why the induction hypothesis must permit an arbitrary starting bit.

### Page 181 · Running a recognizer in parts

The concise proof invokes List.foldl_append, but readers new to folds may struggle with the order of its arguments and the difference between state and output.

**Proposed edit**

Write the equations run(q, ε) = q and run(q, aw) = run(step(q,a), w) next to the definition. Split 1011 as 10 followed by 11 and give the intermediate toggle state, preparing the next example.

### Page 182 · Distinguishing prefixes

The final inference moves from equal final states to agreement on acceptance. The predicate relating states to decisions has not yet been made explicit in this proof.

**Proposed edit**

Introduce an acceptance predicate P. Equal states give the same truth value for P after every common suffix. For toggle, contrast prefixes ε and 1 followed by 0, then state why different decisions already require distinct prefix states.

### Page 183 · Pairs of recognizers

The last-bit machine needs a convention on empty input. The example uses initial false without saying how that affects the recognized language. The bound on pairs is repeated on page 184.

**Proposed edit**

Specify that ε is rejected by the last-bit test when the start is false. Trace 1101 through the pairs (1,1), (0,1), (0,0), (1,1). Mark exactly which component stores parity and which stores the most recent bit.

### Page 184 · Intersection and union

Both solutions correctly use the same rewrite, but the example on page 183 passes both tests. The practical difference between the two languages remains invisible.

**Proposed edit**

With both starts false, feed 11. The parity state ends false and the last-bit state ends true, so the union accepts and the intersection rejects. Use two identical machines with identical starts to illustrate why off-diagonal pairs may be unreachable.

### Page 185 · Writing and moving

The two Boolean arguments of tick represent unrelated choices, and the example crosses zero using true false. Beginners can easily exchange the symbol and direction flags.

**Proposed edit**

Label the arguments “write true” and “move left” beside the call. Draw cells −1, 0 and 1 before and after the tick, with a separate head marker. This makes the unchanged negative cell and the write at zero immediately visible.

### Page 186 · The position of the second write

“Second head position” could refer to the position after the second tick, which equals h. The proof needs the position immediately before that write.

**Proposed edit**

Replace the hint with “Which cell is scanned after the first move and before the second write?” For Figure 13.R, spell out the two completed words 0011 and 00011, so the incompatible verdicts can be read directly.

### Page 187 · What finiteness supplies

“Call Q finite if” introduces a collision property in place of the usual finite enumeration. The proof uses precisely that property, and the later appendix establishes it for Fin n.

**Proposed edit**

Name the hypothesis the repetition property and display the forward link to page 204. In the block example give i = 0 as well, so the empty suffix and the accepting empty word are covered before the universal argument.

### Page 188 · State separation

The line “Every prefix here is distinguishable” needs its restriction to strings of zeros. The language permits prefixes such as 01 and 10 that no common suffix can distinguish.

**Proposed edit**

Say that any two different zero-block prefixes can be distinguished. Give 01 and 10 as a contrasting pair, since each has the same two counts. End with the finite version preview, where only the first n+1 zero-block prefixes are needed.

## 14. Mathematical toolkit

### Page 189 · Minimal hypotheses for cancellation

“These are precisely the assumptions required” risks treating this sufficient package as a necessary condition for injectivity. The paragraph also leaves irreflexivity implicit until the next page.

**Proposed edit**

Name comparability of distinct inputs, irreflexivity and strict preservation separately. Say they suffice for this proof. On a two-element set with no comparisons, the identity is still injective, showing why necessity would be too strong.

### Page 190 · The role of classical reasoning

The prose quietly moves from ruling out inequality to equality on an arbitrary type. Lean marks the step explicitly with Classical.byContradiction, and the proof takes no decidable equality argument.

**Proposed edit**

Add the intermediate conclusion ¬(x ≠ y). Explain where classical reasoning removes the double negation. For the natural-number example apply the result once, concluding that 3x + 2 = 3y + 2 forces x = y.

### Page 191 · Truncation and the binary boundary

The switch from a truncated difference to a total logarithm offers a useful comparison of boundary conventions. The text mentions the value at zero without giving it.

**Proposed edit**

Add Nat.log2 0 = 0 and explain why it cannot satisfy 2⁰ ≤ 0. Keep zero outside the positive-integer interval theorem. Add a row for 1 to Figure B, showing floor logarithm zero but a one-digit numeral.

### Page 192 · Locating the binary interval

The forward proof appeals to standard bounds, and the reverse proof silently reuses a library comparison that already carries much of the result. Readers cannot tell what is assumed.

**Proposed edit**

State the imported comparison n.log2 < k exactly when n < 2ᵏ for n positive. Derive both interval endpoints from it or prove existence independently by observing that the powers start at one, increase strictly and exceed n by exponent n+1.

### Page 193 · The register invariant

The two uses of the induction hypothesis are compressed into one sentence. Their different starting values are the key to separating the seed from the bit contribution.

**Proposed edit**

Let m be the tail length and T its value at seed zero. Display 2ᵐ(2r+d)+T and 2ᵐd+T on successive lines. Their difference is 2^(m+1)r. Label these expressions as the runs from r and from zero.

### Page 194 · Concatenating binary numerals

The sample 101 is unchanged by reversal and therefore cannot reveal a reader’s accidental use of the low-bit-first convention. The exercise gives no numerical test of the shift.

**Proposed edit**

Split 110 as 11 followed by 0. The calculation is 2¹·3 + 0 = 6. Contrast the split 1 followed by 10, giving 2²·1 + 2 = 6. Both demonstrate why the suffix length supplies the exponent.

## 15. Further proofs

### Page 195 · Where the appendix belongs

The sequence jumps from Appendix C to E.1 with no explanation of D. The footer on the prime proof discusses finite machines instead of the local arithmetic assumptions.

**Proposed edit**

Explain the numbering gap in the course map or renumber the supplement with redirects. Replace this footer with the bridge to §4.3. If p ≥ 2 and d divides p, then 1 ≤ d ≤ p, so both divisor tests agree.

### Page 196 · Finding a proper divisor

The strong-induction proof folds two negations into the phrase “otherwise choose a divisor.” The code uses two classical steps to extract that witness.

**Proposed edit**

Expand the negated condition as existence of d dividing n with d ≠ 1 and d ≠ n. For n = 12 choose d = 6, then a prime divisor 3 of 6. Use this chain to illustrate the smaller induction argument and divisibility transitivity.

### Page 197 · Unboundedness implies infinitude

The last two paragraphs repeat the same finite-list argument. The checked theorem produces a prime above a given number, and the remaining passage to lists deserves a precise construction.

**Proposed edit**

Merge the endings and define the bound by folding maximum from zero over the list. Show that each entry is at most that bound, including the vacuous empty case. Mark the finite-list conclusion as a corollary of beyond.

### Page 198 · A weighted Pascal recurrence

The heading can suggest a theorem for arbitrary scalars, while poly is defined on natural numbers. The new coefficient function c repeats the earlier recurrence, and the finite-sum interpretation is left implicit.

**Proposed edit**

State the domain in the introduction. For fixed n display H(n,2) = y² + C(n,1)xy + C(n,2)x². Explain by induction on k why the recurrence builds precisely the specified sum. Link c to the earlier coefficient definition.

### Page 199 · The diagonal binomial identity

The final summary and takeaway both cite x = y = 1. The proof of the boundary identity quietly generalizes from a single off-diagonal entry to all entries above the row.

**Proposed edit**

Keep one row-sum observation. Show why proving C(n,n+1) = 0 alone leaves C(n,n+2) uncontrolled at the next step. Highlight the stronger induction claim for every k > n, then display H(n+1,n+1) = (x+y)H(n,n).

### Page 200 · The Fibonacci shift

Two consecutive paragraphs repeat the shift from tilings to Fibonacci numbers. Its proof appears only on page 202, after the addition formula has already used it for motivation.

**Proposed edit**

Move the shift theorem immediately after the definition of fib, or add a forward pointer. Give the boundary case n = 0 separately, where no domino can cross and the product containing F(0) vanishes without introducing a negative strip length.

### Page 201 · A rectangle of squares

The proof always calls one side shorter, although F(1) and F(2) coincide. The initial rectangle also has one zero side. These cases are simpler algebraically.

**Proposed edit**

State the identity F(n)F(n+1) + F(n+1)² = F(n+1)F(n+2) before the picture. Draw the extension from a 2 by 3 rectangle to a 3 by 5 rectangle and refer to the side of length F(n).

### Page 202 · Closing a gap in labels

In Figure E.4 the “New label” text and lower circles overlap the caption. The explanation also removes the first label before mentioning the possibility that it appears again.

**Proposed edit**

Give the diagram enough vertical space for two complete rows and a separate caption. First test for another occurrence of the initial state. Only in the no-repeat branch may its label be removed from the remaining range.

### Page 203 · Injectivity after deletion

The example repeats exactly the central deletion shown in Figure E.4. The proof warns about truncation at a = 0 without exhibiting the collision that the hypothesis prevents.

**Proposed edit**

Replace the repeated example in prose with closeGap 0 0 = closeGap 0 1 = 0. Explain why excluding the deleted label restores injectivity. Keep the existing calculation as a check of the central case, labeled with its figure reference.

### Page 204 · A finite collision

The longest proof on this page simultaneously renumbers inputs and outputs. The prose does not give the new function explicitly, so the two index shifts can blur together.

**Proposed edit**

Write g(i) = closeGap(f(0), f(i+1)) before the Lean block. With labels [2, 0, 1, 0], obtain [0, 1, 0]. The collision at 0 and 2 lifts to positions 1 and 3. Identify the two roles of compress.

### Page 205 · Which values agree

“They agree once the input order is right” can suggest that the power routine returns the decoded integer. The introduction also reveals both answers to the worked example.

**Proposed edit**

Distinguish the three numerical readers from the exponentiation routine. Write decode(w) = value(w) = run(reverse(w),0) as the target and say that power returns x raised to this common value. Reserve the numerical results for the example.

### Page 206 · An input adapter

The proof reverses the word twice and rewrites a theorem backwards. It is easy to lose which representation the user supplies and which the power algorithm consumes.

**Proposed edit**

Trace x = 2 and input 110. Reversal gives 011 in low-bit-first order, whose value is six. The output is 64. Without the adapter the routine would use exponent three and return eight. Locate the reverse rewrite beside this calculation.

### Page 207 · A bound on the error length

The paragraph does not order the colliding indices. The strict comparison with 2n depends on choosing the smaller index for the suffix.

**Proposed edit**

State 0 ≤ i < j ≤ n before the table. Derive 2i ≤ 2n − 2 and i + j ≤ 2n − 1 for n positive. Label the shared suffix as i ones to make the strict bound visible.

### Page 208 · A one-state machine

The example proves a collision but stops short of an actual recognition failure. An empty suffix tests the boundary case.

**Proposed edit**

Compare ε with the one-symbol word 0. Both reach the unique state. If it accepts, 0 is an error. If it rejects, ε is an error. Both lengths are strictly less than two. Distinguish the one-state case from the absent start at n = 0.

### Page 209 · Order of quantifiers

Two final paragraphs repeat the conclusion. The arbitrary proposition P in the theorem also makes existence of a short witness distinct from an executable procedure to select one.

**Proposed edit**

Replace the repetition with the quantifier order “for each transition, start and acceptance test there exists an error word.” Contrast the two one-state machines with opposite constant decisions. Explain that computing which branch fails requires an effective acceptance test.

## Verification and further study

### Page 210 · Reproducing the verification

The commands appear twice, while the expected evidence after each command is missing. “In print, choose an exercise heading” describes a PDF interaction that paper readers cannot perform.

**Proposed edit**

Keep the command block once. Identify the compiled module, the axiom report and the independent checker output, plus where to look for failures. Give paper readers exercise numbers and page references, and reserve the clickable instructions for PDF users.

## Subject index

### Page 211 · Subject index A–F

Full lesson titles beginning with the article A crowd the first column. Readers searching for terms such as binary search and formal series must guess the exact chapter wording.

**Proposed edit**

File “A binary search guarantee” under Binary search, page 44. Add Formal power series, pages 110–112, and Euler invariant, pages 145–147. Keep title-based navigation in the contents and use this space for terms and proof locations.

### Page 212 · Subject index F–S

Memory banks appears twice with the same destination. Two adjacent finite pigeonhole labels also lead to page 202, while the proof itself starts on page 204.

**Proposed edit**

Merge duplicate headings and add subentries under Pigeonhole principle for the counting form on page 73, compression on page 203 and the finite proof on page 204. Add separate references for the power-series factor on page 110 and the product automaton on page 183.

### Page 213 · Subject index S–W

The last page has room for precise references. Truncated subtraction points only to the introduction on page 189, and the specific counterexample is two pages later. Late technical terms are hard to find.

**Proposed edit**

Add Truncated subtraction, example 191, Tape update 184–186, Transducer 179–181, and Walk, closed-set criterion 140–141. Index XOR on pages 168 and 171. Use the remaining space for links back to the course map and verification instructions.
