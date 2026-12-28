# Discrete Mathematics with Lean 4 · Review of the second edition

[Reviewed PDF](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf) · [Lean manuscript](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/MathBooks/Discrete.lean) · [Reader](https://aitobit.github.io/math-books/read/discrete/)

This register refers to the **213 physical pages** of the December 2026 edition at commit `fd23d63`. The exercises, worked answers and formal arguments already make this a useful course. The most important revision is to show the bridge from a general claim to the exact proposition proved. Each entry below gives an addition, a cut or relocation and a concrete revision. Suggested cuts are editorial choices. Keep a correct proof accessible when moving it out of the first reading path.

## Priorities for the next edition

1. **Correct misleading instructions.** On p. 24 the subset used as a witness belongs to the forward direction. On p. 55 the proved stride is three. On p. 61 addition by three moves across a row. Check the induction hint on p. 126 against the actual induction variable.
2. **Restore the diagrams.** Check pp. 61, 136, 154 and 202 at print scale. The diagrams intrude into captions. Size each drawing from the lowest label and circle, then start the caption below that boundary. Apply the same dimensions to SVG. Restore the third station on p. 161.
3. **Link by exercise number.** All 94 pairs share a destination for answers and a return destination for questions. Of the 188 links in each direction, 32 open a different page from the requested answer and 8 return to a different question page. Use separate anchors for every question and every answer. The register identifies all 40 page differences.
4. **Distinguish a calculation from its application.** Trace one explicit input through each proposed representation. Show why the representation preserves the property, and give a counterexample when a missing hypothesis matters. In particular distinguish counting leaves from identifying outcomes, and even length from a prefix invariant.
5. **Build a second reading path.** Put the question before the hint and keep the first line of reasoning beside the diagram. Move longer Lean listings behind a link while retaining a printable proof appendix. End each chapter with a cumulative problem that changes one hypothesis. Give a worked solution, a precise Lean statement and a return link to the earlier lemma.

## A model revision for the decision tree on p. 154

There are five possible cuts. A yes or no answer can split the possibilities into two groups. After two questions there are at most four answer strings, 00, 01, 10 and 11. If two cuts produce the same string, a reader given that string cannot identify both correctly. So some input needs at least three questions. This is a lower bound. To see it is attainable for five ordered positions, first separate the first two positions from the last three. One more comparison handles the smaller group. In the larger group isolate one position, then compare the remaining pair if necessary. Only now generalize the count to depth d and ask what a procedure must prove about its leaves.

## Evidence and limits

The linked PDF has 1,180 internal annotations and 429 URL annotations. All internal destinations refer to existing pages. The link inspection compared question and solution locations separately. Run `python3 tools/check_discrete.py` in the pinned checkout. The standalone build, axiom checks and kernel replay succeeded on Lean 4.36.0 for all 395 declarations, including 188 exercises in 94 lessons. Only the standard permitted dependencies were accepted. This does not certify the drawings, pedagogical choices, real-world models or informal claims beyond those statements.


## Orientation

### Page 1 · Pascal’s triangle

- **Add** — Label the top row n = 0 and explain how adding adjacent entries produces an interior entry below.
- **Remove or move** — Move “Std” into the software note on p. 4, where its role can be explained.
- **Revise** — Keep the cover question and its link. Print “§6.4, pp. 78–79” beside it so a paper reader can find the doubling proof.

### Page 2 · Course map

- **Add** — Give the opening pages for the notation guide, first runnable proof and study routes separately.
- **Remove or move** — Move the blanket direction to select a chapter into a small navigation key for the linked edition.
- **Revise** — List the lettered sections under Chapters 14 and 15. Readers following the references to C and E.6 on p. 4 need to know which chapter contains them.

### Page 3 · Notation and proof methods

- **Add** — Give a typed comparison of false, False and (false = true). Explain which is a Boolean value and which expressions are propositions.
- **Remove or move** — Move the ticket analogy next to the proof it motivates on p. 4.
- **Revise** — Print the actual lowercase tactic names decide, omega and grind in code type. Distinguish testing a closed Boolean expression from supplying a proof of a proposition.

### Page 4 · First proof and study routes

- **Add** — Print the full name MathBooks.Discrete.S1_1.pack and the expected successful build outcome. Identify Std as the standard library.
- **Remove or move** — Move a short preview of structural induction from §5.3 into the computing route before scanSpec on p. 38.
- **Revise** — Link the numbered stops directly and insert §5.5 on accumulator invariants before the compiler example in 5.R. Retain the component-swap experiment.

## Logic and proofs

### Page 5 · Truth of a conditional

- **Add** — Ask readers to predict the row for a false premise and justify it using the promise analogy before viewing the table.
- **Remove or move** — Cut the repeated invitation to decide which observations break a promise in the second introductory paragraph.
- **Revise** — Replace the enumeration of all four rows in the prose with an explanation of why a false premise imposes no obligation. Let the figure supply the four values.

### Page 6 · Two ways to pass assumptions

- **Add** — Explain why a contradiction can close an arbitrary goal. Show False.elim applied to the contradiction in the empty-premise example.
- **Remove or move** — Replace the repeated full listing of pack from p. 4 with a reference and the two intermediate proof states.
- **Revise** — Give Exercise 1.1.2 its own PDF destination on p. 7. Both questions currently lead to Solution 1.1.1 on p. 6.
- **Navigation** — Solution 1.1.2 belongs on p. 7. The link opens p. 6.

### Page 7 · Necessary and sufficient conditions

- **Add** — Add a two-row key mapping safety to Policy’s first projection and automatic triggering to the second.
- **Remove or move** — Move the final solution of §1.1 beside its question if space is freed on p. 6.
- **Revise** — State a stronger version of interlock that accepts only E → S ∧ T. Recover the printed theorem with h.1 to show exactly which assumption the proof leaves unused.

### Page 8 · Consistency and failure diagnosis

- **Add** — Put the idle and weak-contract assignments side by side, with a truth value for each policy clause.
- **Remove or move** — Move the hint giving away both successful checks below the second question, beside the worked solutions.
- **Revise** — Ask which clause fails when the shutter is open and tracking is stable but the sensor remains idle. Contrast this with the closed-shutter case that satisfies both clauses.

### Page 9 · Distributivity and absorption

- **Add** — Derive the row count by making two independent choices per variable, including the one empty assignment for k = 0.
- **Remove or move** — Shorten the paragraph immediately before the theorem. It already gives nearly the entire distributivity proof.
- **Revise** — Annotate the first rintro pattern to show where it splits a pair and where it branches on a disjunction. Track the same proof p into both cases.

### Page 10 · Classical reasoning and predicates

- **Add** — Give one explicit counterexample x = 3 to the unbounded natural-number claim and write the bounded version over Fin 3 using x.val.
- **Remove or move** — Move the least-element example to a worked comparison of Nat and Int or drop the unfinished comparison.
- **Revise** — Mark the forward arrow of clause as classical and its reverse as constructive. Explain how the contradiction np p closes the latter branch.

### Page 11 · Existence and pointwise denial

- **Add** — Expand the witness check for 13 into the two strict inequalities and the equation. Connect the three checks to the nested conjunction.
- **Remove or move** — Move the observation that the argument works over an empty domain into the lead-in to Exercise 1.4.1.
- **Revise** — Show the type of the pair supplied to h in noWitness, then contrast this with unpacking the witness in the other direction.

### Page 12 · Empty domains and variable choices

- **Add** — Exhibit two disjoint singleton predicates with separate witnesses. Ask why those witnesses cannot replace the implication used in sameObject.
- **Remove or move** — Move the claim that no column works to after the reader has inspected Figure 1.5.
- **Revise** — Label both axes with the Boolean values used on p. 13, or supply a 0/1 to false/true key. Connect a full column to a single choice of y.

### Page 13 · One witness or many

- **Add** — Write the equality chain false = y = true and label the equality that must be reversed in the Lean proof.
- **Remove or move** — Remove the final qualification about a row chosen after the argument is written. The quantifier order already records that dependence.
- **Revise** — Show the goal just before and just after opening the existential in uniform. Point out that x has yet to enter the context.

### Page 14 · Unbounded responses and resolution

- **Add** — Display the two premises P ∨ Q and ¬P ∨ R before discussing the first and second premises.
- **Remove or move** — Move the case-by-case preview of the proof to p. 15 beside resolve, making room for the rule statements.
- **Revise** — Write modus ponens and modus tollens symbolically and give one instance of each. Use the same letters so students can follow the change in the direction of inference.

### Page 15 · Resolving two clauses

- **Add** — Write the intermediate clause R ∨ G explicitly between the two resolution steps in logging.
- **Remove or move** — Move the statement about covering all possible pairs into a short explanation of why the Q branch needs no second split.
- **Revise** — Break the nested application into two named lines. Explain that eliminating G ∨ G with the identity function on each side produces G.

### Page 16 · From inference to parity

- **Add** — Supply a concrete valuation breaking resolution when the second premise has the wrong sign. Set P true and Q and R false.
- **Remove or move** — Move the formula for the new half of an odd sum to the proof on p. 17 so readers can derive it first.
- **Revise** — Pair the definitions EvenN and OddN with witnesses for 0 and 1. Specify which part of each proof requires a chosen multiplier and which part omega can settle.

### Page 17 · Parity witnesses

- **Add** — After tracing the sum 17 + 25, ask what the two conjuncts of pairExample certify separately.
- **Remove or move** — Move the first worked solution below a clear answer divider to give both exercises equal prominence.
- **Revise** — Distinguish tracing the construction of 21 by hand from extracting a number from the existential proof. Lean verifies the displayed equation independently by reflexivity.
- **Navigation** — Solution 1.7.2 belongs on p. 18. The link opens p. 17.

### Page 18 · Truncation and half-open intervals

- **Add** — Show the cancellation chain 2(b − a) = 2b − 2a = (m + n) − m = n after establishing a ≤ b.
- **Remove or move** — Move the sentence about uniqueness depending on the open endpoint into the discussion of the boundary exercise.
- **Revise** — Give the filled left endpoints and hollow right endpoints an explicit key. Label the second piece n − k so the interval test connects to the promised partition.

### Page 19 · Existence and uniqueness of halves

- **Add** — Give the division identity n = 2(n / 2) + n % 2 and the bound n % 2 < 2 as the arithmetic facts used for existence.
- **Remove or move** — Move the repeated comparison for 37 into an application of splitUnique and a direct check of Fits 37 18.
- **Revise** — Show how assuming j < k gives 2(j + 1) ≤ 2k ≤ n, contradicting the strict upper bound. This makes the discrete step in uniqueness explicit.

### Page 20 · Boundary tests and detector reports

- **Add** — Add the two allowed assignments for a single detector, then ask for the possible triples consistent with two reports.
- **Remove or move** — Move the prediction that two changes recover the starting value to the end of the argument on p. 21.
- **Revise** — Set the entire inequality chain in Solution 1.8.2 on its own line. Keep 2(j + 1) together so its strict comparison can be read at a glance.

### Page 21 · Eliminating a middle signal

- **Add** — Give a proof outline with two columns, marking which detector supplies exclusion and which supplies existence in each direction.
- **Remove or move** — Move the full triangle solution to p. 22 beside the reconstruction, making room for the paired outline.
- **Revise** — Label the orientation of eqv.mp and eqv.mpr in triangle. Follow the order C, A in the forbidden pair to explain why the two branches build it differently.
- **Navigation** — Solution 1.R.2 belongs on p. 22. The link opens p. 21.

### Page 22 · Reconstructing a chain

- **Add** — Display the combined result (∃ B, One A B ∧ One B C) ↔ (A ↔ C), with a proof joining endpoints and reconstruct.
- **Remove or move** — Replace the chapter-wide truth-table footer with a note identifying the single call to excluded middle in this construction.
- **Revise** — Give the two assignments a reader can use to test the proof. Explain why the branch ¬A rules out C by applying the backward implication of h.

## Sets, functions and matrices

### Page 23 · Sets and predicate equality

- **Add** — Write the types of an element x, its set S and the power set of S next to the singleton example.
- **Remove or move** — Remove the opening promise to follow an ID through later representations unless a recurring ID example is carried through the chapter.
- **Revise** — Describe a sequence or a numerical matrix as a function taking values in a number type. Reserve “predicate” for a function returning a proposition when explaining the change of codomain.

### Page 24 · Power-set inclusion

- **Add** — Write the proposed equivalence symbolically in the same order as powerOrder on p. 25.
- **Remove or move** — Remove “reverse” from the hint to Exercise 2.1.2. Choosing S itself proves the forward direction as printed.
- **Revise** — Use “From inclusion of the power sets, test the subset S. For the other direction, take an arbitrary U ⊆ S.” Point the exercise title to Solution 2.1.2 on p. 25.
- **Navigation** — Solution 2.1.2 belongs on p. 25. The link opens p. 24.

### Page 25 · Images and preimages

- **Add** — Expand the application h S in powerOrder as “S is a subset of itself, so S belongs to the power set of T.”
- **Remove or move** — Move the definitions of union and difference to a point where readers use them, leaving intersection in focus here.
- **Revise** — Place the common predicate U(f(x)) ∧ V(f(x)) under both sides of preMeet. Contrast this use of rfl with the extensional equality on p. 23.

### Page 26 · A collision of sources

- **Add** — Draw two arrows from the distinct Boolean inputs to zero and label each source with its singleton.
- **Remove or move** — Move the explicit instruction to reuse the witness in Exercise 2.2.1 to a second, optional hint.
- **Revise** — State the surviving inclusion in symbols. Ask whether the counterexample violates it or the opposite inclusion, so readers can test the direction before attempting a proof.
- **Navigation** — Solution 2.2.2 belongs on p. 27. The link opens p. 26.

### Page 27 · Injectivity and inverse order

- **Add** — Display f(x) = y = f(z) before invoking injectivity. Label the reversal of the second equation in ex.trans ez.symm.
- **Remove or move** — Move the last sentence about writing down the domain of each identity into the figure as a pair of labels.
- **Revise** — Add a second path in Figure 2.3 starting from target 0, subtracting one and then taking the successor. The output 1 makes the failed identity visible.

### Page 28 · Recovering inputs

- **Add** — Give the value of the proposed left inverse at 0, 1 and 2, which lie outside the image.
- **Remove or move** — Drop the broad sentence that subtraction is always applied to a value of at least three. Restrict that observation to evaluating the composite on a shifted input.
- **Revise** — Call the example “A shift with a left inverse” and show why the missing value rules out any right inverse.
- **Navigation** — Solution 2.3.2 belongs on p. 29. The link opens p. 28.

### Page 29 · Inverse uniqueness and induction

- **Add** — Specialize total to length three and show exactly which indices appear. Print the general induction pattern P(0) and P(n) → P(n + 1).
- **Remove or move** — Merge the two overlapping explanations of the base case and the step.
- **Revise** — Specify indices as 0 ≤ i < n. This handles length zero without relying on a reader’s interpretation of n − 1 under truncated natural subtraction.

### Page 30 · Splitting finite sums

- **Add** — Write the five-term split for m = 2 and n = 3 using the actual sequence in the example, with partial totals 8 and 42.
- **Remove or move** — Move the pairing-of-extremes shortcut to an optional second calculation after exercising the new split lemma.
- **Revise** — In the successor case, highlight the local index n and its matching global index m + n. Explain why the two groupings differ by associativity alone.
- **Navigation** — Solution 2.4.2 belongs on p. 31. The link opens p. 30.

### Page 31 · Cantor’s diagonal

- **Add** — Write the critical specialization F(d)(d) = D(d) beside congrFun row d. State what Iff.of_eq converts.
- **Remove or move** — Remove “membership decision” from the general description. The proof uses a predicate and its negation without requiring an algorithm for membership.
- **Revise** — Phrase the construction as D(x) meaning ¬F(x)(x). Separate defining that predicate from assuming surjectivity to obtain the impossible index d.

### Page 32 · Singletons and infinite subsets

- **Add** — Check directly that the proposed diagonal differs from row n at n, so the reader sees why identifying all naturals actually defeats the list.
- **Remove or move** — Move the divisibility hint for Exercise 2.5.2 after a short reminder that the target consists only of even naturals.
- **Revise** — Expand the two steps of singletonInj. Evaluating at a gives equality between the propositions a = a and a = b. Transport reflexivity across it.
- **Navigation** — Solution 2.5.2 belongs on p. 33. The link opens p. 32.

### Page 33 · Even numbers and matrix entries

- **Add** — Label the three conjuncts of evens as landing in the target, reaching every target and avoiding repetitions.
- **Remove or move** — Move the closing observation about diagonalization back beside initialSegments on p. 32. Close this example with the role of the restricted codomain.
- **Revise** — Write M and N in square arrays, explicitly naming the second matrix’s entries e, f, g, h. Label rows as destinations and columns as sources for the counting interpretation.

### Page 34 · Matrix composition

- **Add** — Give a two-state example with exactly two possible intermediate states. Show why the number of two-step routes is a sum of two products.
- **Remove or move** — Remove the repeated first-coordinate expansion from the prose here and refer to the displayed calculation on p. 33.
- **Revise** — Show the second coordinate explicitly and identify which associativity and distributivity rules justify collecting its terms before simp completes both coordinates.
- **Navigation** — Solution 2.6.2 belongs on p. 35. The link opens p. 34.

### Page 35 · Column tests and interleaving

- **Add** — Show the four equalities extracted by the two column tests. Give the instrument streams separate names such as u and v.
- **Remove or move** — Cut the repeated list of positions 0 through 5 in the prose since the figure already shows all six.
- **Revise** — Change Figure 2.R’s source labels A and B to u and v. Both instruments return values of the same type A, so using A as one instrument name is confusing.

### Page 36 · Recovering the two streams

- **Add** — Give a small table of remainders and quotients at 2i and 2i + 1, each paired with the corresponding branch of weave.
- **Remove or move** — Move the two numerical answers into the table as a final worked row for i = 9. Retain the general proof.
- **Revise** — Explain how Prod.ext reduces pair equality to two function equalities and how funext turns each of those into equality at an arbitrary index.

### Page 37 · Replay and bijectivity

- **Add** — Finish with a single statement that pairs injective with the explicit surjectivity witness separate s. Link the latter to the right-inverse theorem on p. 28.
- **Remove or move** — Replace the chapter-wide footer on matrices and diagonalization with a scope note about streams indexed by all natural numbers.
- **Revise** — Display both index identities used by omega in replay, including why a nonzero remainder modulo two must be one. Ask what would change for a finite recording of odd length.

## Algorithms and growth

### Page 38 · Linear search correctness

- **Add** — Display the membership rule k ∈ (x :: xs) ↔ k = x ∨ k ∈ xs. State the tail induction hypothesis in full.
- **Remove or move** — Combine the two explanations of the decreasing list length. Keep one termination argument immediately beside scan.
- **Revise** — Identify which disjunct survives when h rules out equality. This explains the different simplifications in the last two branches of scanSpec.

### Page 39 · An unsuccessful scan

- **Add** — Give the two Boolean traces with remaining suffixes, marking which entries were never inspected in the successful search.
- **Remove or move** — Move the declaration that ++ denotes concatenation to the exercise margin, with a pointer to p. 3.
- **Revise** — Annotate cases e with the equation available in the true branch. Explain how scanSpec changes that equation into the precise membership forbidden by absent.
- **Navigation** — Solution 3.1.2 belongs on p. 40. The link opens p. 39.

### Page 40 · Eventual bounds

- **Add** — Justify the rule for membership in a concatenated list by splitting an occurrence according to its position. Give the boundary case of an empty left part.
- **Remove or move** — Condense the repeated warnings that the multiplier is fixed, retaining the quadratic example.
- **Revise** — Use f ∈ O(g) when discussing growth classes or explain the customary equals sign at first use. Put the order of c, N and n beside the witness construction for transitivity.

### Page 41 · Startup cost and phase addition

- **Add** — Contrast the pair (8, 24) with (9, 12) for the same cost function. Verify both pairs to separate a valid threshold from a least threshold at a fixed multiplier.
- **Remove or move** — Move the complete choice of multiplier and threshold in the first hint to a second hint.
- **Revise** — Replace the appeal to independence with the algebraic reason for addition. The pointwise estimates hold together once n reaches the later threshold.
- **Navigation** — Solution 3.2.2 belongs on p. 42. The link opens p. 41.

### Page 42 · A lower-growth obstruction

- **Add** — Show that n ≤ n² for n ≥ 1 alongside the disproof of n² = O(n). These two statements demonstrate the asymmetry claimed in the takeaway.
- **Remove or move** — Remove the second definition of a comparison as one cost unit. Keep the explicit exclusion of node reads and Boolean returns.
- **Revise** — Place the scan and cost branches side by side to justify why the cost recurrence follows exactly the search path.

### Page 43 · Attaining a worst case

- **Add** — Turn upper and tight into one displayed maximum statement for a fixed key and length. Include the empty-list case in the statement.
- **Remove or move** — Move the observation that the first list contains a duplicate into the final diagnostic question about last-position hits.
- **Revise** — Highlight why fullMiss needs absence from the tail as well as a mismatched head. Trace the two List.mem_cons branches back to those distinct obligations.

### Page 44 · Binary-search invariant

- **Add** — Show a separate column of candidate counts 8, 4, 2, 1 in Figure 3.R. Define the floor midpoint in the mathematical text.
- **Remove or move** — Remove the ambiguous phrase “two to the power k − 1”. It can be read as subtracting one from the full power.
- **Revise** — Write N ≤ 2^k and k ≥ 1 ⇒ ⌈N/2⌉ ≤ 2^(k − 1). Explain that seek continues through its remaining rounds even when only one candidate survives.

### Page 45 · Halving with a strict bound

- **Add** — Set w = r − l. The lower interval has width ⌊w/2⌋ and the upper interval, when selected, has width w − ⌊w/2⌋ − 1. Both are below 2^k when w < 2^(k + 1).
- **Remove or move** — Move the repeated three-probe narrative into Figure 3.R on p. 44.
- **Revise** — Label correct as a result about the returned cut. Give a separate recurrence for the number of test calls if claiming a formal cost guarantee.

### Page 46 · Insufficient rounds

- **Add** — Exhibit cuts 0 and 1 following the same two false answers on [0, 4]. Only one of them can be the returned lower bound.
- **Remove or move** — Replace the repeated comparison between five and four candidates with the actual unresolved pair after the second probe.
- **Revise** — Separate failure of this run from a universal lower bound. If retaining the broader observation, explain why a depth-two binary decision tree has at most four leaves.

## Number theory and cryptography

### Page 47 · Divisibility and remainders

- **Add** — Give quotient and remainder notation as n = dq + r with 0 ≤ r < d for d > 0. Distinguish the role of a full tray in the model.
- **Remove or move** — Merge the two remarks about divisibility at d = 0 and place them beside the definition of the witness.
- **Revise** — Specify natural coefficients in the lemma heading. Explain that ac_rfl reorders the factors after distributing d over the two summands.

### Page 48 · Whole turns and binary digits

- **Add** — Explain why the proof uses the hypothesis m > 0 to interpret a clock even though the library identity is more general. Identify the unused parameter _hm.
- **Remove or move** — Move the low-bit introduction together with its first numerical example on p. 49, or bring that example here.
- **Revise** — Clarify the distinction between unique quotient and remainder at one step and multiple binary lists for the same number when high zeros are permitted.

### Page 49 · Bounds from word length

- **Add** — Put weights 1, 2, 4, 8 directly beneath the four Boolean entries in the example. Work one case of the induction with the bit equal to one.
- **Remove or move** — Move the advance claim about appending a high zero until after the padding question.
- **Revise** — Change “its largest possible value is” to “the inductive bound gives v ≤ 2ᵏ − 1”. Attainment is a separate statement that can be demonstrated by a word of all ones.
- **Navigation** — Solution 4.2.2 belongs on p. 50. The link opens p. 49.

### Page 50 · The gcd property

- **Add** — Justify the remainder step over natural numbers. With a = du and qb = dv, handle d = 0 separately and use qb ≤ a for d > 0 before taking the difference.
- **Remove or move** — Move the primeTest definition closer to the finite-divisor exercise on p. 51, so the common-divisor proof follows the division discussion directly.
- **Revise** — Name the invariant that the pair before and after each division has exactly the same common divisors. Explain what happens when both inputs are zero.

### Page 51 · Euclid and a finite divisor test

- **Add** — Show how any positive common divisor is bounded by the positive number it divides, using a multiplier at least one. Explain the inclusion of zero in Fin 14.
- **Remove or move** — Move the closing observation about gcd(0,0) into the uniqueness proof as a boundary check.
- **Revise** — Associate each listed remainder in the proof for 13 with its divisor. Mark where direct computation ends and where divisibility antisymmetry enters the distinct uniqueness problem.

### Page 52 · Arrival times on a dial

- **Add** — Show that adding five turns advances the wheel by 30 positions, then ask which of the first five times reaches nine before revealing the table.
- **Remove or move** — Remove the unused reduction to 2x ≡ 3 modulo 5 unless the change of modulus is justified.
- **Revise** — Give the proof in two parts. Establish that the table covers every natural time by division by five, then identify the unique successful row and verify its converse.

### Page 53 · From clock readings to bank labels

- **Add** — Define a lane as one participant in a group of simultaneous accesses. State explicitly that the addresses are measured in words.
- **Remove or move** — Remove the two repeated sequences of bank numbers from the paragraph above Figure 4.5. Let the figure carry those values.
- **Revise** — Clarify that the two rows compare selected strides at base zero. Use matching symbols beneath equal bank labels to make the repeated stride-two pattern visible without color.

### Page 54 · Equality of bank numbers

- **Add** — Give a short proof of base cancellation by adding a common offset that brings the base to residue zero. State why this works for all bases.
- **Remove or move** — Move the table-building instruction out of the proof hint for all stride-two collisions. The window on p. 53 is evidence for a conjecture only.
- **Revise** — Use congruences or order the two indices before discussing their difference. An unrestricted natural-number subtraction can truncate and lose the comparison.
- **Navigation** — Solution 4.5.2 belongs on p. 55. The link opens p. 54.

### Page 55 · Limits of the stride result

- **Add** — Show why the i < 8 and j < 8 assumptions matter by comparing lanes 0 and 8. Both select the same bank at stride three.
- **Remove or move** — Remove the phrase “odd-stride result”. The declaration spread specifies stride three.
- **Revise** — Describe the transition to reversible encoding as a fresh application of §2.3. Keep the fixed-key assumption and explicitly match the two functions in RoundTrip to a left inverse and its map.

### Page 56 · Two-stage conversions

- **Add** — Draw the type sequence A → B → C and the return sequence C → B → A. Mark the inner pair of operations canceled first in layers.
- **Remove or move** — Remove the suggestion that a right inverse could control unused outputs of the example spare.
- **Revise** — Conclude that no right inverse exists there. If one existed, applying it to (true, true) would provide a preimage, contradicting the second conjunct proved by spare.

### Page 57 · Two clock periods

- **Add** — Define coprimality via gcd 1 and verify it for 5 and 7. State the sense of uniqueness intended, namely one residue in each period.
- **Remove or move** — Move the claim that joint divisibility implies divisibility by 35 until after the complete calculation, where the resulting common residue explains it.
- **Revise** — Display the four trial times against their clock readings. Distinguish discovering 17 by inspection from proving it is the first solution by the remainder bound.

### Page 58 · Consecutive coincidences

- **Add** — Write t = 35a + 17 and u = 35b + 17. If t < u then a < b, giving u ≥ 35(a + 1) + 17 = t + 35.
- **Remove or move** — Move Exercise 4.R.1’s prompt here from p. 57 so the two questions are together before either answer.
- **Revise** — State the incompatible readings in the takeaway as two explicit congruences and identify their common parity requirement.
- **Navigation** — Question 4.R.2 belongs on p. 58. The link opens p. 57.

## Induction and recursion

### Page 59 · Odd sums revisited

- **Add** — Show a 3 × 3 square enlarged to 4 × 4, distinguishing the two strips from their shared corner. Explain why the two strips have length three.
- **Remove or move** — Replace the second preview of the compiler with a question about the current induction hypothesis.
- **Revise** — Connect odds n to total (fun i => 2*i+1) n on p. 31. Derive their equality from the two square identities and explain why the same recurrence appears twice.

### Page 60 · Area difference and increments

- **Add** — Illustrate how a concentric increase of side length by two adds one complete ring. The two rings contain 36 and 44 tiles.
- **Remove or move** — Move the claim about arbitrary positive increments into an optional generalization specifying a zero initial sum.
- **Revise** — Distinguish the four one-sided extensions from the two concentric rings in the picture. Both ways give 80, but a one-unit increase cannot keep both squares centered on the same tiling.

### Page 61 · Three residue classes

- **Add** — Add separate labels to the two obligations for n − 3 in allLarge. The reduced request must be smaller and still at least eight.
- **Remove or move** — Move the caption below the entire drawing. The circles for 10 and 13 currently cover part of its text in print.
- **Revise** — Increase the figure height from 75 to 100 points in the PDF and SVG. Use “Each row continues by adding three.” The connecting lines run horizontally.

### Page 62 · Sharpness and descent

- **Add** — Combine gap and allLarge into the precise threshold statement. Explain why every proposed starting point below eight includes the unattainable request seven.
- **Remove or move** — Remove the claim that the witness for order47 records the small packs first. Only the small-pack count is quantified, since four large packs are fixed.
- **Revise** — Give a least-witness argument alongside the induction solution or align the hint with the strong induction actually used.

### Page 63 · Induction over ordered trees

- **Add** — Draw the uneven tree and its mirror. Mark which subtree supplies ha and which supplies hb in the general fork case.
- **Remove or move** — Trim the paragraph that solves the extra-tip problem before the definitions. Retain the single question of how the surplus changes.
- **Revise** — Display (forks a + 1) + (forks b + 1) = (forks a + forks b + 1) + 1 immediately before the final arithmetic step.

### Page 64 · Preserving counts and structure

- **Add** — Use the uneven tree from p. 63 to show that equal tip counts can accompany different ordered shapes.
- **Remove or move** — Move the unary-node warning to the balance theorem, where the full-binary assumption matters directly.
- **Revise** — Contrast the proof obligations for sameTips and twice. The former needs a commuted sum, while the latter restores the original child order using both induction hypotheses.

### Page 65 · Repeated squaring

- **Add** — Show that decode here agrees with value from §4.2, accounting for the placement of the added bit. Provide a short induction establishing the connection.
- **Remove or move** — Cut the opening trace for exponent five and retain the complete numerical trace beneath the theorem.
- **Revise** — Use a second, asymmetric bit list to test the low-first convention. Reversing [true, false, true] has no effect, so that example alone cannot expose a reading-order mistake.

### Page 66 · Finding an invariant

- **Add** — Derive the coefficient three by setting a + cn equal to (a + 3) + c(n − 1) for positive n. This explains how to discover the invariant.
- **Remove or move** — Replace the prose enumeration of the four states already present in Figure 5.5 with a question about the next transition.
- **Revise** — Mark the invariant and decreasing counter as separate columns with distinct roles. Point to the exact changed accumulator that defeats a fixed-parameter induction.

### Page 67 · Generalizing the accumulator

- **Add** — Write the induction hypothesis ∀ a, run n a = a + 3n and then instantiate it at a + 3. Show where the recursive equation is used.
- **Remove or move** — Move the second full trace into a brief self-check following Figure 5.5, keeping the expected value 19 concealed until the solution.
- **Revise** — Distinguish the termination guarantee supplied by structural recursion on n from the returned-value identity proved by runSpec.
- **Navigation** — Solution 5.5.2 belongs on p. 68. The link opens p. 67.

### Page 68 · Stack-machine conventions

- **Add** — Write the source expression 2 + (3 + 5) above Figure 5.R. Label the initial stack [9] and the empty continuation explicitly.
- **Remove or move** — Remove the repeated descriptions of push and addition in the second paragraph. Use the freed space for one short-stack example.
- **Revise** — Explain what survives after the compiled expression and before the continuation. A later instruction in the suffix may still consume the result or change the earlier stack.

### Page 69 · Compiler correctness

- **Add** — Define the two constructors of Option Nat before Code. Show the intermediate stack value y :: value x :: s after applying the second induction hypothesis.
- **Remove or move** — Remove “missing operand” from the explanation of none. It could be mistaken for a stack underflow.
- **Revise** — Use “some n encodes PUSH n and none encodes ADD.” Explain why b + a restores the order of the two source operands when the right value is on top.

### Page 70 · Swapping subexpressions

- **Add** — Show a nonempty continuation, such as a final addition with an existing stack entry. Compare both compiled orders on that same starting stack.
- **Remove or move** — Move Exercise 5.R.1 from the bottom of p. 69 so readers can see both challenges before either solution.
- **Revise** — Separate the two generalizations in the final note. The left subtree needs a changed continuation and the right subtree needs a changed stack. Identify where commutativity enters swap.
- **Navigation** — Question 5.R.2 belongs on p. 70. The link opens p. 69.

## Counting

### Page 71 · Counting by positions

- **Add** — Introduce List.map with one fabric and two cuts, then write the length equation for the newly added row before applying induction.
- **Remove or move** — Combine the repeated lists of questions about order, repetition and the empty choice into a single pre-count checklist.
- **Revise** — Explain why the code uses grid ys xs even though each output pair has fabric first. Give the argument names in the prose statement to prevent reversing their roles.

### Page 72 · Changing the order of choices

- **Add** — List the first two pairs after exchanging the two example inputs. Ask which coordinate now changes fastest and compare the two lists entry by entry.
- **Remove or move** — Replace the repeated description of the two original rows with a diagram or two aligned rows of pairs.
- **Revise** — Clarify the zero-factor hint. The empty cuts list is the first argument of grid but its length is the second factor in gridSize. Label both factors explicitly.

### Page 73 · Overflow and witnesses

- **Add** — Expand the induction step into an inequality. From (m + 1)k < a + s and a ≤ k infer mk < s, where m and s are tail length and sum.
- **Remove or move** — Move the twelve-object equality example to the solution of Exercise 6.2.1 to preserve the challenge.
- **Revise** — Clarify that the formal witness is an occupancy value with membership evidence. Identifying a particular server number would require an indexed statement.

### Page 74 · Capacity by contraposition

- **Add** — Spell out the contrapositive of overflow. A sum above the capacity would give an entry x with k < x, contradicting x ≤ k.
- **Remove or move** — Move the suggested list induction to an alternative proof after the solution.
- **Revise** — Make the main hint point to overflow, as the heading and Lean proof do. Restate the four-box question beside its answer.
- **Navigation** — Question 6.2.2 belongs on p. 74. The link opens p. 73.

### Page 75 · Committees and ordered teams

- **Add** — Use the table to derive C(3,2) = C(2,1) + C(2,2) by marking the two committees containing A.
- **Remove or move** — Shorten the sentence listing all six strings immediately before the table.
- **Revise** — Label the two recursive calls “includes A” and “excludes A” so the increase from k to k + 1 in the second call has a visible reason.

### Page 76 · Ordering factor

- **Add** — Show the induction step explicitly. Substitute P(n,k + 1) + kP(n,k) = nP(n,k) into (k + 1)P(n,k) + P(n,k + 1).
- **Remove or move** — Move the explanation of the auxiliary equality from p. 77 above the proof that uses it.
- **Revise** — Explain that the additive form applies even when k > n and prevents a case split over natural subtraction.

### Page 77 · Boundary cases for selections

- **Add** — Work P(2,3) = 2P(1,2) = 2P(0,1) = 0 beside P(2,2) = 2.
- **Remove or move** — Bring the first exercise over from p. 76 so both questions precede either solution.
- **Revise** — Show why the induction must vary k. After removing one role, the recursive call needs the result at k instead of k + 1.
- **Navigation** — Question 6.3.2 belongs on p. 77. The link opens p. 76.

### Page 78 · Pascal prefixes

- **Add** — Mark both parents of the entry 3 in row three, column two, and connect them to the two summands in shifted.
- **Remove or move** — Remove the repeated explanation of inclusive endpoints after the definition of rowPart.
- **Revise** — Change “A term x” to “A contribution to the coefficient of xᵏ” and distinguish choosing x from the distinguished factor from choosing 1. Reuse the preceding choose function or prove agreement.

### Page 79 · Completing a row

- **Add** — Add the intermediate line rowPart(n,n + 1) = rowPart(n,n) + 0 before doubling, with the indices used in outside.
- **Remove or move** — Move the polynomial observation alongside the expansion on p. 78.
- **Revise** — Close by counting the two choices for each of n elements independently. Explain that rowSum checks the recursive identity, while the subset interpretation uses the grouping by size.

### Page 80 · Separators and empty trays

- **Add** — Give the reverse reading of Figure 6.5. Gaps before, between and after positions 3 and 4 have lengths 2, 0 and 3.
- **Remove or move** — Replace the third copy of the Pascal recurrence in Chapter 6 with a reference to a common definition.
- **Revise** — Keep b for the number of bars throughout. For positive allocations, display the feasibility condition n ≥ b + 1 before subtracting.

### Page 81 · Stars and bars

- **Add** — Annotate the two branches with their first symbols. A leading star leaves (n,b + 1), a leading bar leaves (n + 1,b).
- **Remove or move** — After unifying the coefficient definitions, replace the local proof of beyond with outside from p. 79.
- **Revise** — Explain that the final commutativity rewrite puts these branches in Pascal’s order. Label which induction hypothesis handles each branch.

### Page 82 · Encoding tray counts

- **Add** — Show a decoding trace for the suffix bar, bar, tile. Starting with one empty tray gives counts (1), then (0,1), then (0,0,1).
- **Remove or move** — Move the general aside on separator counts to the first definition on p. 80.
- **Revise** — State that reduced checks the six residual allocations. The separate argument adding back a tile to each tray establishes the positive allocation count.

### Page 83 · Two inverse maps

- **Add** — After recoverTrays, infer injectivity by applying splitWord to an equality of encodings. After recoverWord, identify the preimage of any given word.
- **Remove or move** — Move the local step for a leading tile above the final theorem as a short auxiliary lemma.
- **Revise** — Explain why the induction on xs must allow the new first count b to replace a.

### Page 84 · From bar counts to masks

- **Add** — Apply inventory to splitWord w and rewrite by recoverWord to derive the decoder’s two count identities.
- **Remove or move** — Move the sentence about fixed-size combinations next to the first filtered example on p. 86.
- **Revise** — Mark the change in the meaning of true. In the first half it represents a bar. In the second it selects an item at that position.

### Page 85 · Generating every mask

- **Add** — Add a defective generator output [00,01,10,11,11] that passes the membership test. Ask which subsequent theorem rejects it.
- **Remove or move** — Shorten the verbal listing of length-two outputs since the Lean equality immediately displays the order.
- **Revise** — Label the two implications in generated and show why the empty proposed word is impossible in the successor case.
- **Navigation** — Solution 6.6.2 belongs on p. 86. The link opens p. 85.

### Page 86 · Distinct mask outputs

- **Add** — Identify the three goals produced by nodup_append as distinctness in each half and disjointness between halves.
- **Remove or move** — Move the general claim about comparing cardinalities after the direct proof, as an alternative argument.
- **Revise** — Make the alternative explicitly use coverage from p. 85. Matching list length with the number of possible words alone cannot exclude a repeated word replacing a missing one.

### Page 87 · Combining disjoint branches

- **Add** — Exhibit x = y and u = v = [[]] as a failure when distinct labels are dropped.
- **Remove or move** — Move distinctBlocks before uniqueMasks and derive the Boolean case by applying it to false, true and two copies of the shorter output.
- **Revise** — Start the jobs problem with labeled jobs and a sentence that each job is assigned to exactly one machine.

### Page 88 · Merging groups of jobs

- **Add** — Explain the closed form by splitting the n² ordered pairs into n diagonal choices and two orientations per unordered pair.
- **Remove or move** — Move the first worked solution to p. 89, leaving the two exercise prompts together.
- **Revise** — In the workload example, identify the 24 cross-machine pairs as pairs that would become conflicts if the machines merged. Tie this interpretation directly to merge.
- **Navigation** — Solution 6.R.2 belongs on p. 89. The link opens p. 88.

### Page 89 · Balancing the loads

- **Add** — Add a solved extension. Each improving move lowers a natural count, so it terminates. For a fixed total all terminal splits agree up to swapping machines, hence they minimize conflicts.
- **Remove or move** — Remove the repeated sentence about expanding the recursive equations.
- **Revise** — Show the gap a + 1 − b explicitly and compare (6,4) with (5,5), where 21 conflicts become 20.

## Discrete probability

### Page 90 · Uniform sample spaces

- **Add** — Add the six-by-six grid mentioned in the text, distinguishing the five-by-five corner, the two strips and their shared double six.
- **Remove or move** — Cut the repeated introduction of rational arithmetic after the prerequisites.
- **Revise** — Explain that weights are normalized by their positive total. Pair the complement equation with a = 2 and t = 1 to illustrate why an algebraically valid share can fail as a probability.

### Page 91 · Adding event weights

- **Add** — Show an overlapping pair of events on a die, such as {2,4} and {4,6}. Adding the two shares counts 4 twice.
- **Remove or move** — Move the observation about zero denominators into a margin note next to disjointSum.
- **Revise** — Label the code as distributivity over weights and identify disjointness as the separate step justifying the combined numerator.

### Page 92 · From counts to probabilities

- **Add** — Compose bounded and unitInterval in a corollary for a nonempty list, explicitly converting the event count and list length from Nat to Rat.
- **Remove or move** — Move the positive denominator requirement to the opening sampling instruction as well.
- **Revise** — Show [1,1,2] with the test “equals 1”. The probability is 2/3. Explain why splitCount still holds on [] although sampling cannot start there.

### Page 93 · Independence and conditioning

- **Add** — Use a = b = 1/2 and j = 1/4 to fill all four cells and check both directions of unchanged numerically.
- **Remove or move** — Cut the second listing of all four cell weights immediately above the table.
- **Revise** — Change “has no outcomes” to “has no positive probability mass”. A finite weighted space can contain outcomes with weight zero.

### Page 94 · Independence from a complement

- **Add** — Compute the fair-die comparison j = 1/3 versus ab = 1/4, relating the example to the product criterion.
- **Remove or move** — Move the isolated workshop heading at the bottom to p. 95 with its theorem.
- **Revise** — Rename Exercise 7.2.1 “Independence from the complement”. Conditioning on the complement requires b < 1, whereas the proved identity also covers b = 1.

### Page 95 · Feasible tables and base rates

- **Add** — Write max(0,a + b − 1) ≤ j ≤ min(a,b). For a = b = 3/4 the lower endpoint 1/2 is attainable.
- **Remove or move** — Trim the repeated formulation of the sorter question and reserve that space for a notation key.
- **Revise** — Replace “above” and “below” with inclusive bounds. Match p, hit and stray to 100/10000, 90/100 and 495/9900 in the table.

### Page 96 · Reversing conditioning

- **Add** — Derive b = p·hit + (1 − p)·stray by partitioning the flags, then put j = p·hit in bayes to obtain posterior.
- **Remove or move** — Remove the unexplained switch to a batch of 2,000 or label it as dividing every table count by five.
- **Revise** — Use 200 items in the first exercise hint to match the solution. Distinguish the assumed probability model from the rational equalities alone.
- **Navigation** — Solution 7.3.2 belongs on p. 97. The link opens p. 96.

### Page 97 · No evidence and zero probability

- **Add** — Add amongFlags 0 5 = some 0 alongside amongFlags 0 0 = none. This directly tests the distinction that motivates the optional type.
- **Remove or move** — Move the opening of §7.4 to p. 98 with the definition of Law.
- **Revise** — Rename the comparison “No flags, rare marks and frequent marks”. Zero flags alone says nothing about whether the marked population is empty.

### Page 98 · Linearity of weighted sums

- **Add** — Set f(x) = g(x) = x for a fair bit. Computing the mean of 2X shows that even identical measurements obey linearity.
- **Remove or move** — Cut the second statement of the distribution assumptions when joining the opening from p. 97.
- **Revise** — Explain that Law is a list abbreviation. State a separate validity predicate for nonnegative weights summing to one before interpreting variance as a spread.

### Page 99 · Bernoulli variance and pairs

- **Add** — Derive the mass at one from the two disjoint cells (a − j) and (b − j), with a link to Figure 7.2.
- **Remove or move** — Move the observation about an unweighted mean of four back to the two-point example.
- **Revise** — Add p = 2 as a domain check. The formula evaluates to −2, demonstrating why coinVar alone cannot establish that a given list represents a probability law.
- **Navigation** — Question 7.4.2 belongs on p. 99. The link opens p. 98.

### Page 100 · Mean of two indicators

- **Add** — Prove that moment is avg on the three pairs from p. 99 and that spread is variance on the same list.
- **Remove or move** — Replace the repeated fair-bit setup with a pointer to the corresponding row of Figure 7.R.
- **Revise** — Ask readers to complete the independent row using j = 1/4. The shared and opposite examples then bracket the third calculation.
- **Navigation** — Solution 7.R.2 belongs on p. 101. The link opens p. 100.

### Page 101 · The covariance term

- **Add** — Define covariance as E[XY] − E[X]E[Y]. Since XY indicates joint success, this equals j − ab. Derive the missing fair independent value 1/2.
- **Remove or move** — Move the repeated feasibility bounds into a reference to feasible on p. 95.
- **Revise** — Show the expansion E[(S − m)²] = E[S²] − 2mE[S] + m² and indicate where total mass one is used.

## Advanced counting techniques

### Page 102 · One tiling of width zero

- **Add** — Draw the two branches for width four with their remaining widths 3 and 2. Label the branch sizes 3 and 2 separately from those widths.
- **Remove or move** — Cut the duplicate explanation of the empty word beneath the generator description.
- **Revise** — Change the table caption to specify why the first two counts are one. Point to §8.R for the later coefficient interpretation.

### Page 103 · Counting generated entries

- **Add** — Add a reminder that list length counts repetitions and direct the reader to exactTiles and distinctTiles for the remaining obligations.
- **Remove or move** — Remove the digression about abolishing dominoes from the positivity proof.
- **Revise** — Explain why Lean only invokes positive n here. The other summand is a natural number, so one strictly positive summand already suffices.
- **Navigation** — Solution 8.1.2 belongs on p. 104. The link opens p. 103.

### Page 104 · Legality independent of generation

- **Add** — Compare [1,2], [3] and [1,1] at width three. They pass both tests, fail the piece restriction and fail the sum condition, respectively.
- **Remove or move** — Move the distinction between [] and [[]] next to the generator’s base case on p. 102.
- **Revise** — Print the two obligations for exact enumeration under Legal. Every legal word must occur and each must occur exactly once.

### Page 105 · Characterizing a legal strip

- **Add** — Display Legal(k + 2,x :: w) as the disjunction of x = 1 with Legal(k + 1,w) and x = 2 with Legal(k,w).
- **Remove or move** — Extract the embedded zero-width argument into a named preliminary lemma.
- **Revise** — Explain why strong induction supplies facts at both shorter widths and why generalizing the word lets each fact apply to the unprefixed tail.

### Page 106 · Distinct tilings and recurrence roots

- **Add** — Conclude the tiling proof by combining size, exactTiles and distinctTiles. State explicitly which result supplies each part of the count.
- **Remove or move** — Replace the repeated two-block distinctness argument with an application of distinctBlocks from p. 87.
- **Revise** — Combine the two discussions of roots into one derivation, displaying rⁿ(r² − 5r + 6) = 0 and checking n = 0 before selecting roots.

### Page 107 · Two initial values

- **Add** — Add the cancellation line a(n + 2) + 6b(n) = b(n + 2) + 6b(n), obtained after both substitutions.
- **Remove or move** — Remove the invitation to verify each power again in the first hint after candidate has already done the calculation.
- **Revise** — Ask the reader to identify the two missing inputs to unique and explain how checking indices 0 and 1 provides them.

### Page 108 · Existence and the merge model

- **Add** — Derive the coefficients of A·2ⁿ + B·3ⁿ from A + B = 2 and 2A + 3B = 5, obtaining A = B = 1.
- **Remove or move** — Trim one repetition of the eight-entry subtotals already in the table.
- **Revise** — Label “Cost per merge” as a comparison ceiling. Contrast two sorted halves with all left entries smaller against two interleaved halves.

### Page 109 · The exact merge budget

- **Add** — Draw the root of the recursion tree with two subtrees of height h. Mark their budgets and the cost 2N − 1 at the root.
- **Remove or move** — Move the four numeric contributions for sixteen entries into a fourth row or companion column in Figure 8.3.
- **Revise** — Write the substitution 2(B + N) + 2N − 1 = 2(hN + 1) + 2N − 1 explicitly.

### Page 110 · Bounds and formal series

- **Add** — Check h = 0 and h = 1 separately. The lower inequality holds there too, so it can be extended to every natural height.
- **Remove or move** — Remove the second explanation of inserting a zero from the generating-function introduction.
- **Revise** — Write the two budget bounds together in input-size notation, restricted to n = 2ʰ. Distinguish the budget’s growth from the cost of a particular execution.

### Page 111 · A formal geometric inverse

- **Add** — Show the first four coefficients for r = 2. Multiplying (1,2,4,8,…) by 1 − 2x gives (1,0,0,0,…), even though evaluating the original sum at x = 1 would fail.
- **Remove or move** — Move the note about signed coefficients next to the choice r = −2.
- **Revise** — Clarify that the inverse exercise concerns the operator factor r applied to an unknown input series.

### Page 112 · Recovering coefficients

- **Add** — Place congrFun and funext side by side. One extracts equality at a chosen index and the other assembles those equalities into equality of functions.
- **Remove or move** — Reuse the polymorphic counting function hits from p. 92 or supply a short equality lemma for its natural-number specialization.
- **Revise** — Turn the four Boolean inputs into a compact table showing union, intersection and both individual contributions.

### Page 113 · Correcting overlap

- **Add** — Show a tally at each position of [1,2,2,3,5], with separate columns for even, at most two, both and either.
- **Remove or move** — Move the description of the three-test arrangement out of the hint and into the exercise as an explicit target equation.
- **Revise** — Explain that the example’s two even entries coincide in value but occupy different positions, so both count toward the intersection.

### Page 114 · Three tests and periodic tasks

- **Add** — Derive the three-test list identity by induction, using triple on the head and the induction hypothesis on the tail.
- **Remove or move** — Replace the duplicated complement calculation with a reference to splitCount once the two hits definitions agree.
- **Revise** — Justify the overlap period using coprimality of 3 and 5. Show which direction of divisibility needs that fact.

### Page 115 · Increments in the sieve

- **Add** — Add a four-row table for the possible day types, listing the changes to the free, third-day, fifth-day and fifteenth-day counters.
- **Remove or move** — Cut the repeated fifteen-day arithmetic from the example because p. 114 already gives the calculation.
- **Revise** — Explain how simultaneous divisibility excludes inconsistent cases in the split proof, then work one quotient transition from day 14 to day 15.
- **Navigation** — Solution 8.6.2 belongs on p. 116. The link opens p. 115.

### Page 116 · A formula without simulation

- **Add** — Solve for freeDays n as (n + ⌊n/15⌋) − (⌊n/3⌋ + ⌊n/5⌋), and use the theorem to justify natural subtraction.
- **Remove or move** — Move the strip-cutting paragraph to Exercise 8.R.2 so the coefficient table follows its explanation directly.
- **Revise** — Clarify that the formula uses a fixed number of divisions. Larger inputs can still make each division more expensive.

### Page 117 · The tiling series product

- **Add** — Show the exceptions at degrees zero and one in a margin calculation, then mark the first degree at which both shifts contribute.
- **Remove or move** — Reuse the earlier Series and unitSeries definitions where possible, or explain why delta has a new name.
- **Revise** — Attach a forward reference from seven to coefficientCount on p. 119, which connects the integer calculation to the natural tiling count.

### Page 118 · Cutting a strip

- **Add** — Show the base case n = 1 of cut by deriving T(m + 3) = 2T(m + 1) + T(m) from two successive recurrence steps.
- **Remove or move** — Move the repeated description of the crossing and noncrossing cases beside the exercise statement.
- **Revise** — Explain how the induction hypotheses at n and n + 1 are added and regrouped, identifying the two products that result.

### Page 119 · From coefficients back to tilings

- **Add** — Combine coefficientCount with size to display t n = ((tiles n).length : Int). Cite exactTiles and distinctTiles to explain why this counts each legal word once.
- **Remove or move** — Replace the generic warning about merge budgets on this closing page with a local note on the Nat-to-Int conversion.
- **Revise** — Use the open space for a worked check at n = 4, pairing the five generated words with the coefficient 5.

## Relations

### Page 120 · Active points of a relation

- **Add** — Draw two mutually related points with loops and a third isolated point. Mark precisely where a witness for activity can be chosen.
- **Remove or move** — Remove the second definition of a binary relation and the duplicate chapter preview.
- **Revise** — Flag that sharing a project may fail transitivity. Construct three people with two overlapping projects before imposing the extra hypothesis in onSupport.

### Page 121 · What isolated points show

- **Add** — Add the relation containing only (0,1). It is transitive vacuously, yet its active point 0 has no loop.
- **Remove or move** — Cut the hint’s instruction to test zero, already specified in the exercise.
- **Revise** — Explain exactly what the examples establish. Nearby is reflexive despite failing transitivity. To show transitivity is essential, use the symmetric relation containing only (0,1) and (1,0).

### Page 122 · Projection and lossless joins

- **Add** — Print the two projected tables for Ada and Ben, then trace the two witnesses producing the extra Ada row.
- **Remove or move** — Shorten the narrative duplication of the final four-row table.
- **Revise** — Describe the stated dependency as sufficient for a lossless join. A table containing all four combinations also rejoins exactly even though Logic has two rooms.

### Page 123 · Witnesses for a spurious row

- **Add** — Write the complete supporting triples (false,true,false) and (true,true,true) and identify which coordinate disappears in each projection.
- **Remove or move** — Move the explanation that the course bit is ignored from the solution to the definition of Lab.
- **Revise** — Match each Boolean to a student or room in Figure 9.2. Mark the switch from the first supporting row to the second in otherKey.

### Page 124 · Boolean matrix composition

- **Add** — Give a two-state example with both intermediate states available. The arithmetic entry is 2 while the Boolean entry is true.
- **Remove or move** — Condense the repeated explanation of the intermediate witness into the example.
- **Revise** — Specify that the finite matrix motivates Then, whereas Tick is a relation on all natural numbers. The proof of transpose needs neither finiteness nor a matrix data structure.

### Page 125 · Regrouping and closure

- **Add** — Draw the chain x to u to v to z with both possible brackets and keep the labels u and v fixed across the drawings.
- **Remove or move** — Remove the repeated least-closure description following the station example.
- **Revise** — Split the closure checklist into four items tied to stay, direct, appendTrip and least. Explicitly identify extend as appending the final edge.

### Page 126 · Concatenating trips

- **Add** — Work through a second trip with exactly two edges, showing the shorter concatenation produced before the final edge is attached.
- **Remove or move** — Remove the instruction to decompose the trip whose first edge stays first. This directs the reader toward the first trip.
- **Revise** — Replace the hint with “Which trip supplies the final edge of the concatenation?” The proof inducts on q, the second trip.
- **Navigation** — Solution 9.4.2 belongs on p. 127. The link opens p. 126.

### Page 127 · Barriers and overlapping classes

- **Add** — Show that a strict step relation is unsuitable as the enclosing S in least because an empty trip must also be allowed.
- **Remove or move** — Move the clock illustration beside the concrete modulo calculation on p. 128.
- **Revise** — Generalize noDrop to an arbitrary relation R with R a b implying a < b, or narrow the exercise to the specific relation a < b used by the code.

### Page 128 · Coarsening a classification

- **Add** — Give 1 and 3 as distinct clock remainders that become equal after taking parity. Then show that injectivity of g on the image of f restores the converse.
- **Remove or move** — Remove the vague reference to a constant function once the clock supplies a concrete example.
- **Revise** — Pair the terms coverage and disjointness with their precise partition conditions, including nonempty blocks.

### Page 129 · Coordinatewise order

- **Add** — Name the failed coordinate in each direction for A and B in Figure 9.6. For example, 5 ≤ 3 fails when testing A against B.
- **Remove or move** — Trim the duplicated description of taking the larger entry in each column.
- **Revise** — Distinguish the join of requests from the database join on p. 122. Here the defining property is leastness among common upper bounds.

### Page 130 · Testing and proving leastness

- **Add** — Test the two requests against (6,8) and (7,9), then explain why the latter can still be larger than necessary.
- **Remove or move** — Move the simultaneous-use aside next to Figure 9.6 and use this closing space to prove uniqueness of the join.
- **Revise** — Show that two least upper bounds fit one another, then invoke antisymmetry from orderLaws.

### Page 131 · Changing representatives

- **Add** — Give a directed example with two mutually reachable pairs of vertices and a single one-way edge between the pairs. Trace the route after both endpoint changes.
- **Remove or move** — Remove the abrupt move from roads to floors in the introduction. Keep floors for the example.
- **Revise** — Identify that stable uses only transitivity. Its within-component journeys already come from the supplied hypotheses.

### Page 132 · From mutual trips to labels

- **Add** — Illustrate the two uses of extensionality. Evaluating a ticket at z produces a proposition, so pointwise equivalence first gives equality of propositions, then equality of functions.
- **Remove or move** — Move the full conclusion about antisymmetry to componentOrder on p. 133.
- **Revise** — Label equalTickets as the implication from mutual journeys to equality of labels. The converse needs reflexivity.

### Page 133 · The order on actual components

- **Add** — Try the constant-false predicate as a proposed label. Reflexivity guarantees that every genuine ticket contains its representative, ruling out this candidate.
- **Remove or move** — Shorten the repeated full phrase “component comparison” in the three theorem headings.
- **Revise** — Present the order on the collection of realized tickets explicitly and explain why the quantified representatives in componentOrder cover that collection.

## Graphs

### Page 134 · Simplifying reports

- **Add** — Add a miniature station table with a self-report, one one-way report and a reciprocal pair. Count the resulting undirected edges.
- **Remove or move** — Remove the chapter preview’s duplicate list of proof methods.
- **Revise** — Identify the three obligations for a smallest graph and point to simpleNear here and survives and minimal on p. 135. Explain how a predicate already forgets duplicate reports.

### Page 135 · Minimality and orientation

- **Add** — Compare the edge 7–8 under the current disjunction and under a rule requiring both reports. It disappears under the latter rule.
- **Remove or move** — Move the reversed report calculation directly under Hears so the orientation remains visible.
- **Revise** — Explain why minimal calls only the symmetry field of Simple. Loop exclusion is needed to classify the constructed graph, while containment here uses symmetry alone.

### Page 136 · Five-cycle diagram

- **Add** — Trace the forced colors in order A, B, C, D, E, using two distinct symbols so the reasoning survives a grayscale printout.
- **Remove or move** — Move the degree definition to its first quantitative use to free vertical space.
- **Revise** — Raise Figure 10.2’s height from 50 to 80 units in the SVG and print layout. Vertex E reaches 72 before stroke width. Both D and E overlap the PDF caption.

### Page 137 · Odd closed walks

- **Add** — Generalize twoMoves by induction on pairs of steps. Every even-length walk ends on its starting side, so one further edge cannot return to its start.
- **Remove or move** — Cut the five-cycle explanation in the takeaway immediately before the workshop proves that case.
- **Revise** — Distinguish a simple cycle from a closed walk with repeated vertices. Both triangle and fiveSteps use only the displayed edges.

### Page 138 · Relabeling a matrix

- **Add** — Show the two 2-by-2 matrices for Up and Down with columns and rows labeled false, true. Swapping only the rows of Up creates a loop.
- **Remove or move** — Replace the second verbal account of swapping rows and columns with these matrices.
- **Revise** — Label the two inverse equations separately and point out which one simplifies f(g u) in backward.

### Page 139 · Composing isomorphisms

- **Add** — Write out g(q(p(f x))) = g(f x) = x, showing why the inverse maps must be applied in reverse order.
- **Remove or move** — Move §10.4’s opening paragraph next to its first-exit explanation on p. 140.
- **Revise** — Make the consequence for missing loops explicit by contraposition. A missing loop at x rules out a loop at f x using the reverse adjacency implication.

### Page 140 · Walks and closed sets

- **Add** — Compare the recursive constructors with Trip on p. 125. Walk.step prepends an edge, whereas Trip.extend appends one.
- **Remove or move** — Move the reachable-from-x hint to an alternative proof requiring a lemma that appends a final edge.
- **Revise** — For the displayed solution, ask readers to consider vertices that cannot reach y. Prepending an edge proves closure directly.

### Page 141 · Two cut constructions

- **Add** — Explain why every vertex reachable from x must lie among those unable to reach y. Otherwise the two walks concatenate to contradict the hypothesis.
- **Remove or move** — Move the edge and vertex totals into the worked routes on p. 142 to preserve the discovery in the exercise.
- **Revise** — Clarify that Valid checks traversed edges only. Valid 9 [] holds vacuously even though 9 is absent from V.

### Page 142 · Euler and Hamilton witnesses

- **Add** — Show a second Euler trail, 0,2,0,1,0. Its arcs are a permutation of E in a different order, illustrating why list equality alone would be too strong.
- **Remove or move** — Move the Hamilton solution onto the facing page with the incompatibility proof.
- **Revise** — Explain why the vertex permutation requires a separate validity check. The sequence 1,2,0 uses every vertex but its first arrow is absent.
- **Navigation** — Solution 10.5.2 belongs on p. 143. The link opens p. 142.

### Page 143 · Route lengths and potentials

- **Add** — Derive the general necessary condition that the number of edges plus one equal the number of vertices for a single route passing both tests.
- **Remove or move** — Move the Hamilton cycle convention to the vertex-permutation example on p. 142.
- **Revise** — Draw the three Road edges with costs and potentials at vertices. Mark the direct edge’s slack of two and the two tight edges through vertex 1.

### Page 144 · A lower bound for every route

- **Add** — Show the telescoping calculation for the detour, with increments 3 and 4 and slack 2 on the direct edge.
- **Remove or move** — Move the unrelated planarity and Hamilton scope note to the corresponding graph sections.
- **Revise** — Use p for a generic potential and d for the chosen one. Define slack as p(u) + w − p(v) after feasibility, so natural subtraction cannot conceal a failed test.
- **Navigation** — Solution 10.6.2 belongs on p. 145. The link opens p. 144.

### Page 145 · Certificates and plane moves

- **Add** — Insert a transition explaining that both sections check a certificate by preserving a quantity at each step.
- **Remove or move** — Cut the second description of how a leaf and a face split change the counts.
- **Revise** — Annotate the triangle table with a column for v + f − e. Explain why the starting point already has one face and why the construction stays connected.

### Page 146 · Euler’s equation and face lengths

- **Add** — Give the single edge as a test case. Its two sides border the same face and violate the proposed lower bound of three.
- **Remove or move** — Move that exception from the following takeaway beside the first use of 3f ≤ 2e.
- **Revise** — Label the inequality an extra hypothesis and explain that boundary walks count an edge twice if both its sides face the same region.
- **Navigation** — Solution 10.7.2 belongs on p. 147. The link opens p. 146.

### Page 147 · Dense graphs and colorings

- **Add** — Show f = 7 and 3f = 21 > 20 for the first candidate. For the second, explain why a closed walk in a bipartite graph has even length and why a two-sided face still needs exclusion.
- **Remove or move** — Move the announced three-slot answer beneath the coloring exercises.
- **Revise** — Separate the arithmetic exclusions from the additional geometric facts needed to infer nonplanarity of the two named graphs.

### Page 148 · A periodic three-coloring

- **Add** — Work the missing congruence step. Write the larger job number as 3q + r and the smaller as 3p + r. Then q ≥ p + 1 gives distance at least three.
- **Remove or move** — Move the low-level projection instruction after this argument.
- **Revise** — Label the triangle as the lower bound and the periodic assignment as the upper bound. Mark the eight Boolean assignments as a finite check.
- **Navigation** — Solution 10.8.2 belongs on p. 149. The link opens p. 148.

### Page 149 · Relabeling and vertex rosters

- **Add** — Give a failed relabeling by merging the colors of adjacent jobs. Then test a roster with two copies of an isolated vertex.
- **Remove or move** — Condense the repeated explanation of loops and parallel edges into the definition of ends.
- **Revise** — Replace “every endpoint appears exactly once” with “each distinct incident vertex occurs once on the roster.” Endpoint occurrences may repeat arbitrarily in the flattened edge list.

### Page 150 · What one endpoint contributes

- **Add** — Use roster [0,0,1] and prepend endpoint 0. The total rises by two, illustrating the unrestricted lemma before imposing the roster condition.
- **Remove or move** — Move the sample’s total of six below the displayed degree computation so the reader can predict it.
- **Revise** — Identify the two count rewrites by what they count, once in the endpoint list and once in the roster. Explain why their equality tests have opposite orientations.

### Page 151 · The handshaking lemma

- **Add** — Spell out the empty-edge case. Every term in the roster sum counts occurrences in the empty list, hence vanishes even with duplicates.
- **Remove or move** — Move the isolated-vertex qualification up to the roster definition on p. 149.
- **Revise** — Extend the parity argument by grouping odd and even summands. Deduce that the number of odd-degree vertices is even, and distinguish this corollary from the single rejected degree list.

## Trees

### Page 152 · Rooted trees and constructors

- **Add** — Prove uniqueness of the simple path to the root by following two hypothetical paths from their first divergence to their next meeting, which would create a cycle.
- **Remove or move** — Drop the second general introduction to applications of trees.
- **Revise** — State that the constructors encode finite rooted ordered trees of outdegree at most two. A link has a child but records no left or right position.

### Page 153 · One more leaf than fork

- **Add** — Draw the four-vertex example with its three outgoing edges annotated by parent. Ask which counts change when the link is removed.
- **Remove or move** — Move the remote scope sentence on three-station optimization to §11.5.
- **Revise** — Show the fork step as (F₁ + 1) + (F₂ + 1) = (F₁ + F₂ + 1) + 1. This identifies the new root’s contribution before automation.

### Page 154 · Decision-tree capacity

- **Add** — Reserve enough vertical space for the complete tree, including all four leaf circles and a separate caption line.
- **Remove or move** — Move the existing depth-four, twenty-case caption to Exercise 11.2.1. The leaf labels currently overlap it.
- **Revise** — Caption Figure 11.2 with the illustrated depth-two, five-case obstruction. Label the outgoing branches 0 and 1 and explain why two candidates sharing a terminal answer cannot be distinguished.

### Page 155 · Induction with a varying budget

- **Add** — Print the induction hypothesis for the left subtree as a statement for every budget k. Derive depth l ≤ k from max(depth l, depth r) + 1 ≤ k + 1.
- **Remove or move** — Move complete to the sharpness exercise where it first matters.
- **Revise** — Rename answers in the explanation as a count of terminal leaves. Different leaves can carry the same verdict unless the interview design prevents this.

### Page 156 · Sharpness and admissible questions

- **Add** — Give a restricted interview in which each question can only guess one candidate. Five candidates can require four guesses although a depth-three tree has eight leaves.
- **Remove or move** — Move the opening of §11.3 next to its new tree type on p. 157.
- **Revise** — Explain why ruling out depth four suffices for the lower bound. The complete quiz establishes abstract capacity without supplying allowed tests for a particular search task.

### Page 157 · Reflection and traversal

- **Add** — Draw the two different two-node trees whose inorder outputs agree, marking the empty branches.
- **Remove or move** — Move the first reflection exercise beside the second on the next page.
- **Revise** — Identify the change from §11.1. Here nil is empty and a leaf is a labeled node with two empty children. Display how reversing a concatenation exchanges the two child lists in the postorder proof.

### Page 158 · Tree equality and list equality

- **Add** — Add the empty case to both written solutions. Then trace the two reflections of a tree whose left child is empty and whose right child repeats the root label.
- **Remove or move** — Move the opening spanning-tree paragraph below a clear section break.
- **Revise** — Contrast the induction conclusions explicitly. The first restores constructors and labels. The second determines an output list, which cannot by itself determine the tree.
- **Navigation** — Question 11.3.2 belongs on p. 158. The link opens p. 157.

### Page 159 · Decreasing ranks

- **Add** — Strengthen the written argument to bound the number of parent steps from x by d(x). Each strict natural decrease uses at least one unit.
- **Remove or move** — Move Link to the predecessor example so the general proof stays independent of that specific graph.
- **Revise** — Replace “any nonroot parent” with “the parent of any nonroot vertex.” The parent may itself be the root. Climbs stops there regardless of its stored pointer.

### Page 160 · Parent pointers and edges

- **Add** — Add a small counterexample in which all ranks decrease to the root but a selected parent edge is absent from the host graph.
- **Remove or move** — Replace the repeated generic adjacency warning in the footer with this concrete test.
- **Revise** — Explain why equal unordered edges from distinct children would force mutual selection. Also rule out a self-loop by d(x) < d(x) and state where finiteness enters the edge count.

### Page 161 · Three stations and three choices

- **Add** — Restore the missing lower-right station marker in Figure 11.5. The drawing routine marks the lower-left station twice. Label the three edges a, b and c.
- **Remove or move** — Move the numerical totals out of the introductory paragraph so the reader can calculate them before checking.
- **Revise** — Explain why the two edges of weight seven remain distinguishable. Make the correspondence between candidate trees and the three constructors of Omit explicit.

### Page 162 · Optimality under ties

- **Add** — Give a quick test with a = b = c. All three omissions satisfy the same cost comparisons, so the weak inequalities really permit ties.
- **Remove or move** — Move the worked tie solution below both attempts or place it on the next page alongside uniqueness.
- **Revise** — Mark the two directions of criterion separately and identify which comparison gives each inequality. Explain why checking the three constructors exhausts the competitors.
- **Navigation** — Solution 11.5.2 belongs on p. 163. The link opens p. 162.

### Page 163 · From exchanges to code trees

- **Add** — Show a nonfull prefix code, such as {0, 10}, that leaves 11 unused at depth two. Explain why the Code type excludes its unary branch.
- **Remove or move** — Cut the repeated explanation of the common extension budget.
- **Revise** — Typeset the contribution as 2^(n − k) for k ≤ n and zero otherwise. Explain that direct subtraction on natural numbers would incorrectly assign one slot to an overlong word.

### Page 164 · The integer Kraft equality

- **Add** — List the extensions of 0, 10 and 11 at length three as 000–011, 100–101 and 110–111, respectively.
- **Remove or move** — Move the short-budget solution to the next page so both questions can be attempted together.
- **Revise** — Identify the extra interpretation step from recursive slot counts to disjoint sets of bit strings. The displayed Lean theorem proves a recursive arithmetic equality. The prefix argument justifies its reading as a count.
- **Navigation** — Solution 11.R.2 belongs on p. 165. The link opens p. 164.

### Page 165 · Counting below the height

- **Add** — Add a proof by induction that slots counts the sum of 2^(n − k) over leaves with depth k ≤ n. This connects the recursive function to the fractional formula.
- **Remove or move** — Remove the unrelated station and parent footer from the code discussion.
- **Revise** — Write out 4/8 + 2/8 + 2/8 = 1 for the running example. Specify rational division and the height hypothesis before dividing both sides.

## Boolean algebra

### Page 166 · Truth rows and output words

- **Add** — Add two labeled columns distinguishing a two-bit input such as 01 from the output vector 01 of the unary identity function.
- **Remove or move** — Cut the second preview of the word adder and use that space for the notation key.
- **Revise** — Introduce the difference between Boolean comparison and propositional equality with one evaluated example. Explain why function extensionality turns the four cases into equality of functions.

### Page 167 · Classifying bit functions

- **Add** — Trace the branch f(false) = true and f(true) = false to the negation alternative. Show how each recorded equality discharges one input case.
- **Remove or move** — Move the full classification list from p. 166 to the solution so the exercise retains a discovery step.
- **Revise** — Separate row counts from function counts in a tiny table for one and two inputs. Derive sixteen by choosing each of four outputs independently.

### Page 168 · Selectors and minterms

- **Add** — Evaluate rows f at input 10 with symbolic coefficients. Cross out the three false minterms and leave f(true,false) visible.
- **Remove or move** — Move the preview of redundant selectors to the second exercise.
- **Revise** — State the low and high branches in the same order as mux’s arguments. Introduce the exclusive OR symbol in the example and show why the remaining parameter need not itself be a bit.

### Page 169 · Removing an irrelevant selector

- **Add** — Add a concrete pair of identical branches, for instance the function returning its second input, and show the two identical restrictions.
- **Remove or move** — Remove the blanket claim that every node below a duplicated branch is saved. Some descendants may already be shared elsewhere.
- **Revise** — Distinguish the proved equality of functions from the circuit rewrite. Deleting the selector is justified logically, while counting removed nodes requires the actual network.
- **Navigation** — Question 12.2.2 belongs on p. 169. The link opens p. 168.

### Page 170 · The scope of NAND universality

- **Add** — Supply the induction on arity. Realize unary constants from x and its negation, then combine the two smaller restrictions by a selector built from the basis.
- **Remove or move** — Move the half-adder example below the basis argument to avoid interrupting the universality proof.
- **Revise** — State exactly what basis checks. Its three gate identities require the separate finite-arity construction to establish functional completeness.

### Page 171 · Sharing a gate

- **Add** — Draw the four NAND gates and trace both outgoing wires from t. Add an inverter on t to recover the carry using a fifth NAND gate.
- **Remove or move** — Move the shared-wire warning beside the drawing so the closing paragraph can connect arithmetic to the full adder.
- **Revise** — Write the numerical check for input 11 as 1 + 1 = 0 + 2 × 1. Mark the low and high outputs consistently.

### Page 172 · Reading a Karnaugh map

- **Add** — Outline the two horizontal pairs covered by x ∧ y and ¬x ∧ z. Mark the vertical overlap candidate y ∧ z with a distinct line style.
- **Remove or move** — Move the early explanation that the third product is redundant into the proof.
- **Revise** — Explain the column order 00, 01, 11, 10, including adjacency across the outer edges. Connect the varying bit in a pair to the literal eliminated by merge.

### Page 173 · Essential inputs and essential terms

- **Add** — Give the symmetric witness (false,false,true) showing that deletion of the second term also changes the output.
- **Remove or move** — Move the remark about global cost minimization after the two deletion witnesses.
- **Revise** — Retitle Exercise 12.4.2 to identify dependence on x. Display the two evaluations at fixed y = true and z = false that force one proposed output to equal both false and true.

### Page 174 · Full-adder conservation

- **Add** — Add the final carry as a separate place-value annotation of weight eight under the trace of 7 + 1.
- **Remove or move** — Move the proof outline about weighting the tail to the all-length exercise on p. 175.
- **Revise** — Clarify that ripple evaluates directly to a natural number. Its value includes the final carry, while its result type does not expose a list of output bits and a separate carry wire.

### Page 175 · The carry as an induction parameter

- **Add** — After expanding the recursive call, display low + 2(A + B + high) = (low + 2 high) + 2A + 2B using A and B for the projected tail values.
- **Remove or move** — Move the second question to the top of p. 176 to make room for the intermediate equality.
- **Revise** — Label 100 as conventional high-first binary and contrast that reading direction with the low-first input pairs.
- **Navigation** — Solution 12.R.2 belongs on p. 176. The link opens p. 175.

### Page 176 · Overflow and full sums

- **Add** — Add the two-bit contrast 3 + 0 + 1 = 4. A device retaining only two low bits would return zero, so its analogue of oneMore would require modular arithmetic.
- **Remove or move** — Merge the two closing paragraphs that repeat why the carry must vary.
- **Revise** — End with a precise scope statement covering arbitrary finite aligned inputs, both carry values and exact natural output. Separate this arithmetic result from timing properties.

## Models of computation

### Page 177 · What a grammar guarantees

- **Add** — Prove that every derived word has equal totals and every prefix has at least as many opens as closes. In a join, a prefix entering the second word inherits zero balance from the first.
- **Remove or move** — Move the tape scope note to §13.5.
- **Revise** — Use this invariant to exclude )( by its first symbol. Mark it separately from evenSize, which checks length alone.

### Page 178 · Induction on derivations

- **Add** — Put a small derivation tree for (()) beside the two nested calls of wrap, recording witnesses 0, 1 and 2.
- **Remove or move** — Move the answer to the side-by-side exercise beside the odd-word solution on p. 179.
- **Revise** — Use “reuse the derivation of () twice” to match the Lean term. Explain that join can split at an empty word, so the resulting derivation need not be unique.
- **Navigation** — Solution 13.1.2 belongs on p. 179. The link opens p. 178.

### Page 179 · An edge detector

- **Add** — Label the figure’s input 110 and its output 101. Add the inverse trace starting from the same initial zero.
- **Remove or move** — Move the advance disclosure about ambiguity to the hint for Exercise 13.2.2.
- **Revise** — Identify the three rows as successive steps in one run. A complete transition table would also contain state zero with input zero. Define XOR as the bit indicating a change.

### Page 180 · Recovering a word

- **Add** — Show the first two decoding steps on 0101, then explain how a left inverse implies injectivity for a fixed starting bit.
- **Remove or move** — Move the empty-input proof before the induction step to follow the Lean cases.
- **Revise** — Underline the two uses of XOR cancellation. It recovers the first symbol and synchronizes the starting states used on the tail. State that the displayed equation proves the decoding direction.
- **Navigation** — Solution 13.2.2 belongs on p. 181. The link opens p. 180.

### Page 181 · Execution as a left fold

- **Add** — Display the recurrence run(s,q,a :: w) = run(s,s(q,a),w). Trace a two-letter word to make the update order explicit.
- **Remove or move** — Move the two-state toggle definition next to the worked run on the next page.
- **Revise** — Explain that the library result List.foldl_append packages the induction just described. The induction hypothesis must allow every initial state, including the updated state.

### Page 182 · What a shared state implies

- **Add** — Follow the 1011 trace with an induction that toggle from false returns true exactly for an odd number of ones.
- **Remove or move** — Move the pair-removal calculation under the trace as a reusable two-step identity.
- **Revise** — Make the acceptance argument explicit. Equal final states give the same truth value under any fixed accepting predicate. Thus finding a distinguishing suffix contradicts equality of the earlier states.

### Page 183 · Product machines

- **Add** — Show two identical parity machines started together. Only the two diagonal pairs are reachable among four possible pairs.
- **Remove or move** — Move the finite-state count to the end of the product proof, where its scope is clear.
- **Revise** — Provide the four intermediate pairs for 1101. Name the initial last-bit value on empty input so the reader knows what the second recognizer does when there is no final symbol.

### Page 184 · Union and intersection

- **Add** — Run 10 from the two false states used in the example. Odd parity passes and the last-bit test fails. The union accepts while the intersection rejects.
- **Remove or move** — Trim the repeated product-size paragraph already introduced on p. 183.
- **Revise** — Put the two final predicates side by side and identify the common simulation equality. Introduce the tape model after this comparison, keeping its configuration definition nearby.

### Page 185 · Tape writes and head motion

- **Add** — Show cells −1, 0 and 1 before and after the crossing-zero example. Mark the old write coordinate separately from the new scanning position.
- **Remove or move** — Move the repeated description of the tape and head into a caption for Config.
- **Revise** — Explain the two Boolean arguments of tick in words at the call site. Here true supplies the symbol and false selects the leftward direction.

### Page 186 · A shared suffix and a contradiction

- **Add** — Add the completed words 0011 and 00011 to Figure 13.R, with their opposite required verdicts.
- **Remove or move** — Move the first tape solution beside Exercise 13.5.1 if the pair of questions cannot fit together.
- **Revise** — Change “second head position” to “head immediately before the second write.” It is h + 1 at that moment and h again after the second move.
- **Navigation** — Question 13.5.2 belongs on p. 186. The link opens p. 185.

### Page 187 · Recognition versus generation

- **Add** — Contrast the word )( from §13.1 with the bit string 10. Its symbol counts agree even though it fails the grammar’s prefix test.
- **Remove or move** — Move the concrete four-versus-six example directly below Figure 13.R, keeping its schematic and numerical arguments together.
- **Revise** — Call it the repetition property and link directly to the Fin n proof on p. 204. This keeps the precise assumption visible without relying on an unstated equivalence of finiteness definitions.

### Page 188 · Separating prefixes

- **Add** — Include an arrow chain from equal prefix states through equal final states and acceptance to j = i. Mark the two directions of the recognition equivalence used in that chain.
- **Remove or move** — Replace the broad final warning about a universal suffix with a direct counterargument.
- **Revise** — For a fixed suffix the accepting test has only two possible verdicts, so it cannot separate all pairs among even three prefixes.

## Mathematical toolkit

### Page 189 · Assumptions for cancellation

- **Add** — Add a two-point example with the empty comparison relation. A constant map then preserves every strict comparison vacuously, yet fails to be injective.
- **Remove or move** — Remove the claim that these are “precisely” the required assumptions unless necessity is stated and justified.
- **Revise** — Describe them as sufficient conditions for this proof. Replace “totality” with comparability of distinct points and introduce irreflexivity explicitly before the theorem.

### Page 190 · Injectivity from strict comparison

- **Add** — Write the contrapositive directly. If x and y differ, either comparison yields unequal images by strict preservation and irreflexivity.
- **Remove or move** — Move the duplicate case calculations into a mirrored two-row display.
- **Revise** — Explain where classical contradiction turns the impossibility of x ≠ y into x = y. In the numerical example exhibit 3x + 2 + 3 ≤ 3y + 2 before concluding strict increase.

### Page 191 · Truncation and binary length

- **Add** — Show 0 − 2 and 1 − 2 in adjacent natural and integer columns. Identify the strict comparison between inputs that fails after natural subtraction.
- **Remove or move** — Move the numerical list of binary lengths into Figure B and keep the distinction between representing values and counting alternatives in the prose.
- **Revise** — State the library convention at zero explicitly and indicate why the interval theorem excludes it.

### Page 192 · The logarithm interval

- **Add** — Give an elementary existence argument by taking the largest k with 2^k ≤ n. The set contains zero and is bounded since 2^k ≥ k + 1 by induction.
- **Remove or move** — Move the doubling solution to follow both questions with the bit-budget solution.
- **Revise** — Use strict growth of powers of two to prove uniqueness and label the imported Lean bounds separately. This avoids treating the interval characterization itself as the reader’s only justification.
- **Navigation** — Solution B.2 belongs on p. 193. The link opens p. 192.

### Page 193 · Affine register updates

- **Add** — Include three lines of pseudocode for the loop, followed by a trace with register 1 and inputs 1, 0.
- **Remove or move** — Move the zero-bit budget discussion beside the boundary examples in Figure B.
- **Revise** — Replace the ambiguous “contribute two more” with the equality 6 = 4 × 1 + 2. Explain that processing two bits multiplies the initial register by four regardless of their values.

### Page 194 · Concatenating binary numerals

- **Add** — Use prefix 11 and suffix 01. The concatenation has value 4 × 3 + 1 = 13, so the leading zero of the suffix affects the shift.
- **Remove or move** — Move the comparison with the compiler into a short optional cross-reference.
- **Revise** — Show the intermediate equation run(v, run(u,0)) before applying the affine law and explicitly identify the suffix length, rather than its numerical value, as the exponent.

## Further proofs

### Page 195 · Which definition of prime?

- **Add** — Add the bridge PrimeN p ↔ S4_3.primeTest p. Apply PrimeN to the natural value of each bounded divisor. Conversely, for p ≥ 2 every divisor d satisfies d ≤ p and supplies a member of Fin (p + 1).
- **Remove or move** — Remove the repeated preview of the last recognizer problem.
- **Revise** — Separate the equivalence of prime predicates from the Euclidean construction and specify the common lower bound in both directions.

### Page 196 · Descending to a prime factor

- **Add** — Trace the strong induction with n = 84 and the proper divisor 21, followed by 3. Display the composed divisibility witnesses.
- **Remove or move** — Move the calculation of 6! + 1 beside the construction on p. 195 so it tests the reader’s first conjecture.
- **Revise** — Expand the negated universal into a divisor d satisfying d ∣ n, d ≠ 1 and d ≠ n. Explain why positivity of n rules out d = 0.

### Page 197 · A prime above every bound

- **Add** — Show explicitly how a finite list acquires an upper bound by starting at zero and taking the maximum with each successive entry.
- **Remove or move** — Combine the near-identical “Infinitude of primes” and “Takeaway” paragraphs, retaining the empty-list case.
- **Revise** — Annotate the difference (N! + 1) − N! = 1 to explain why natural subtraction is safe here and which two divisibility statements justify taking it.

### Page 198 · Weighted Pascal sums

- **Add** — Write out H(n,2) = y² + C(n,1)xy + C(n,2)x². Derive the finite-sum interpretation of poly by induction on its second index.
- **Remove or move** — Replace the second copy of the coefficient recurrence with a reference to S6_4.c or a proved identification.
- **Revise** — Distinguish the auxiliary exponent k − i from n − i. Make clear why the ordinary expansion is recovered exactly on the diagonal.

### Page 199 · Closing the binomial induction

- **Add** — Display the diagonal step H(n+1,n+1) = xH(n,n) + yH(n,n) before factoring. Include the small check at n = 0 and x = y = 0.
- **Remove or move** — Reuse §6.4’s outside lemma after unifying coefficient definitions. Remove the repeated row-sum takeaway.
- **Revise** — Label the result a theorem for natural inputs and identify which argument connects the recursively evaluated expression to the traditional finite sum.

### Page 200 · Two ways to split a strip

- **Add** — Draw a marked cut with and without a crossing domino. Annotate the remaining lengths n − 1 and m − 1 only when both sides are nonempty.
- **Remove or move** — Move the index-shift theorem from p. 202 before the first tiling interpretation, or point directly to it.
- **Revise** — Identify the combinatorial split as motivation and the displayed formal proof as two-step recurrence induction. Explain why the zero-length boundary contributes no crossing.

### Page 201 · A rectangle made of squares

- **Add** — Add the algebraic step F(n)F(n+1) + F(n+1)² = F(n+1)(F(n) + F(n+1)). This also covers a zero-width starting rectangle.
- **Remove or move** — Move the last takeaway after the index-shift theorem to keep the Fibonacci results together.
- **Revise** — Replace “the shorter side” with “the side of length F(n)” because F(1) and F(2) coincide. Show which side of the appended square is shared.

### Page 202 · Tiling counts and label compression

- **Add** — Give Figure E.4 at least 80 points of height in print and 80 viewBox units in SVG. Place the caption below all four surviving labels.
- **Remove or move** — Move the caption out of the “New label” row, where it currently obscures text and circles.
- **Revise** — Introduce the preliminary collision test before deleting a label. If a later index already carries the first label, the desired collision is immediate and compression is unnecessary.

### Page 203 · Injectivity away from one label

- **Add** — Show a failure if the deleted label is retained. For a = 2, both 1 and 2 map to 1. For a = 0, both 0 and 1 map to 0.
- **Remove or move** — Move the repeated five-label calculation beside its diagram on p. 202.
- **Revise** — Split the proof into a range bound and an injectivity claim. State which hypothesis excludes each of the two failed comparisons.

### Page 204 · Induction for the pigeonhole principle

- **Add** — Trace f on four positions with values [1,2,0,2]. Removing the first position and compressing gives [1,0,1]. Its collision at 0 and 2 lifts to 1 and 3.
- **Remove or move** — Move the empty-state caveat next to the zero case.
- **Revise** — Separate the shift of input indices from the compression of output labels and point out that Fin.ext converts equality of values to equality of states.

### Page 205 · Aligning binary conventions

- **Add** — Add a two-row weight diagram for 110, with weights 4, 2, 1 above and 1, 2, 4 below. Show the register result on the reversed list 011.
- **Remove or move** — Remove the numerical answers from the opening paragraph and keep them in the example.
- **Revise** — Label the direction of reverseValue carefully. The register reads the reversal of the list supplied to the low-first decoder.

### Page 206 · A verified exponent adapter

- **Add** — Work the example x = 2 and high-first word 110. Correct adaptation gives 2⁶ = 64, whereas omitting reversal gives 2³ = 8.
- **Remove or move** — Move the empty-exponent remark into a separate boundary check giving 0⁰ = 1 under natural exponentiation.
- **Revise** — Write a short equality chain with the four theorem names above the corresponding steps. Mark why reverseValue is used from right to left.

### Page 207 · A collision with bounded indices

- **Add** — Show why the strict inequality i < j is crucial. Since j ≤ n, one has i ≤ n − 1 and therefore j + i ≤ 2n − 1.
- **Remove or move** — Hold back the answer about the lengths until readers have filled in the Length column of Figure E.6.
- **Revise** — Distinguish repeatState from collision on p. 204. The former retains the bound on the indices needed for the word-length estimate.

### Page 208 · Testing the one-state boundary

- **Add** — Complete the singleton example with the empty word and 0. If the sole state accepts, 0 is misclassified. If it rejects, the empty word is misclassified.
- **Remove or move** — Move the general reminder about n = 0 into the statement of the state-space convention.
- **Revise** — Restate the two exercise goals with quantifiers. The second supplies a bounded witness for each choice of transition, start and acceptance test.
- **Navigation** — Solution E.6.2 belongs on p. 209. The link opens p. 208.

### Page 209 · How short is a witness?

- **Add** — Add a two-row decision table. Acceptance of the common final state selects the unequal-count word, whereas rejection selects the equal-count word.
- **Remove or move** — Merge the two closing paragraphs that repeat the dependence of the witness on the recognizer.
- **Revise** — Display 2i < i + j ≤ 2n − 1 and distinguish existence from executable search. The proof splits on an arbitrary proposition P, with no supplied decision procedure.

## Verification and index

### Page 210 · Reproducing the proof checks

- **Add** — Add a worked audit of one named theorem such as SE_6.shortError. Show where its type, assumptions and source line appear, and give the expected count of 395 named proofs for this edition.
- **Remove or move** — Remove the duplicate inline list of shell commands.
- **Revise** — Specify that the commands run inside the extracted Discrete directory. Distinguish project compilation, dependency inspection and kernel replay and state what each verifies.

### Page 211 · Index entries A through F

- **Add** — Add direct entries for adder, finite automaton, chromatic number, and Fibonacci index shift, with links to pp. 174, 181, 147 and 202.
- **Remove or move** — Move titles starting with “A” under their substantive terms and retain their lesson links.
- **Revise** — Split exclusive OR into the logical use on p. 20 and the circuit constructions on pp. 168 and 171. Give each destination its own link.

### Page 212 · Index entries F through S

- **Add** — Add minterm, multiplexer and parent rank, pointing to pp. 168, 168 and 159. Include a second reference for function extensionality at the Boolean table on p. 166.
- **Remove or move** — Consolidate the two adjacent pigeonhole entries that both lead to p. 202.
- **Revise** — Group the general principle, its finite proof and its recognizer application under one heading with separate page links to 73, 202 and 207.

### Page 213 · Index entries S through W

- **Add** — Use the open second column for entries on tape writes, transducers, traversal orders and zero-length words, including the examples on pp. 185, 179, 157 and 177.
- **Remove or move** — Move question-form lesson titles under search terms such as binary decisions and decreasing ranks.
- **Revise** — Link truncated subtraction directly to the worked counterexample on p. 191, retaining p. 189 for the assumptions. Cross-reference the logarithm’s zero-input convention separately.
