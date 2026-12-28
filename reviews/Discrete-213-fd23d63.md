# Discrete Mathematics with Lean 4 · Editorial audit

[Reviewed PDF](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf) · [Lean source](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/MathBooks/Discrete.lean) · 213 pages · revision `fd23d63`

The most important revision is to make the distance between a mathematical model and its formal statement visible. A student should be able to tell which assumptions came from the problem, which step turns them into equations, and exactly what Lean checks. Keep the worked examples and the two levels of practice.

## Correct the direction of proofs

On p. 24 use S as the test subset when deriving S ⊆ T from inclusion of the power sets. On p. 126 induct on the second trip to match appendTrip. On pp. 140–141 explain why the proof uses the set of vertices unable to reach the destination.

## Repair four clipped captions and one missing vertex

Figures on pp. 61, 136, 154 and 202 extend into their captions. Reserve the full drawing height plus a caption gap and check the exported result. On p. 161 restore the lower-right station. The depth-two tree on p. 154 needs a caption about four leaves.

## Put the scope beside the local result

Page 61 ends a proof about packs of three and five with a note about a compiler. Page 136 discusses a five-cycle while its footer describes planarity. Write each note from the claim on that page. Give the relevant domain, assumptions and one precise limitation.

## Close the model-to-proof gaps

On pp. 38–45 separate correctness under a round budget from a proof of running time. On p. 96 construct the joint table before cancellation. On pp. 177–178 distinguish even length from the stronger balanced-prefix invariant. On p. 198 identify the recursive polynomial with the displayed finite sum.

## Plan a second pass for transfer

Carry one binary word through decoding, induction and recognition. Use the same input conventions each time. At each return ask for one changed assumption, a counterexample and a corrected claim. Put hints after both questions, then show the mathematical solution before the Lean term.

## Worked replacement for p. 24

Suppose every subset of S is a subset of T. Since S is a subset of itself, the assumption applies to S and gives S ⊆ T. Conversely, suppose S ⊆ T. Take any subset U of S. Every element of U belongs to S and hence to T. Thus U is a subset of T. The forward proof uses a particular subset. The reverse proof starts with an arbitrary one.

## Worked replacement for p. 96

Keep the numerical example and add its missing bridge. Write a for the marked proportion, b for the flagged proportion and j for the joint proportion. The four cell masses are j, a − j, b − j and 1 − a − b + j. Require each to be nonnegative and their sum to be one. When a and b are positive, the hit rate is j/a and the posterior is j/b. The declaration bayes checks the cancellation step. A separate result should derive the cell masses from the two rates and the prior.

## A path beyond the current course

After relations, prove that equivalence classes partition a set and construct the inverse correspondence. Follow the three-station example with a general exchange proof for spanning trees, then a matching problem with a certificate of impossibility. For probability, define events as finite sets and derive conditional probability from masses. Give each extension a worked example, an exercise that changes one hypothesis, and a Lean theorem covering the general statement.

## Release checks

Freeze the book and its source together. Check the mathematical statement against the elaborated type, inspect axioms, and test the chapter download in a clean directory. Render every diagram at print size. Follow each index link by subject, including the definition of bijection on p. 27. Test the reading routes with someone who has never used Lean.

## Page register

The numbers below refer to physical pages of this PDF. These are editorial recommendations. The source edition is unchanged.

PDF SHA-256 `8706c3a27fa40698078ed16b88c02941e0e7da72391edd7e1d6df4ade5026ea1`

### Page 1 · Pascal’s triangle on the cover

- **Add** — Place 1, 2, 4 and 8 beside the first four rows so a newcomer can discover the pattern before naming it.
- **Remove or move** — Move the software version to the verification page if the totals need room.
- **Revise** — Explain that the highlighted entries count single selections and add page 78 to the printed invitation.

### Page 2 · Course map and appendices

- **Add** — Include the start pages for the computing and proof routes, with a direct pointer to page 4.
- **Remove or move** — Drop the Contents link from the contents page itself and use the space for a route selector.
- **Revise** — List A–C beside Mathematical toolkit and E.1–E.6 beside Further proofs so a reader can decode the references in the guide.

### Page 3 · Reading a Lean proof

- **Add** — Give an example translating a mathematical assertion into a proposition and a Boolean check, with the type of each expression.
- **Remove or move** — Move list operations to a compact lookup box beside the first list example.
- **Revise** — Typeset the case-sensitive commands decide and omega in lowercase. Introduce ↔ here by naming its two directions.

### Page 4 · First build and study routes

- **Add** — Show the expected successful build message, the required Lean version and a route for readers working entirely on paper.
- **Remove or move** — Cut the second instruction to open the project and find pack.
- **Revise** — Break the computing route into milestones and attach a page number to each. Explain what E.6 establishes before sending readers there.

### Page 5 · Truth table for implication

- **Add** — Mark the unique failing row and connect it to one concrete promise about a ticket and an ID card.
- **Remove or move** — Trim the two overlapping invitations to identify a broken promise at the chapter opening.
- **Revise** — Use P → Q as the table heading and distinguish truth values in the table from Lean’s terms of type Bool.

### Page 6 · Packing assumptions

- **Add** — Show how P → Q → R groups to the right, and label the types of h.1 and h.2 in the return direction.
- **Remove or move** — Move the repeated full listing of pack to the worked introduction on page 4, leaving a short cross-reference here.
- **Revise** — Use the space to keep both exercise solutions together and explain why an impossible premise closes the example.

### Page 7 · Necessary and sufficient conditions

- **Add** — Display E → S ∧ T and S ∧ T → E alongside the two sentences that produce them.
- **Remove or move** — Move the preceding converse solution back beside Exercise 1.1.2 and start the telescope policy on a clean page.
- **Revise** — Change the scope note to identify the first clause as the only assumption about exposure used in interlock.

### Page 8 · Satisfiability of the telescope policy

- **Add** — Compare the idle assignment with the all-true assignment, checking the two clauses in separate columns.
- **Remove or move** — Remove the answer-bearing sentence about keeping both checks true from the initial hint for 1.2.2.
- **Revise** — In diagnose, connect h.2 to the sufficient condition and show what the open-shutter evidence contributes to the contradiction.

### Page 9 · Distributivity and absorption

- **Add** — Decode the first rintro pattern by showing the two resulting contexts and the shared evidence p.
- **Remove or move** — Cut the paragraph that rehearses both directions immediately before the proof of distribute.
- **Revise** — Explain the tags Or.inl and Or.inr in the worked example before using their shorter forms in the solutions.

### Page 10 · Excluded middle and predicates

- **Add** — Label the direction of clause that uses Classical.em and trace the result obtained in each branch.
- **Remove or move** — Remove the second assertion that the domain belongs to the claim.
- **Revise** — Write the two versions of x < 3 with explicit binders over Nat and Fin 3, using x.val for the latter and 3 as the natural counterexample.

### Page 11 · Existential evidence

- **Add** — Expand the witness package for inBand into the three numerical checks 10 < 13, 13 < 15 and 39 + 1 = 40.
- **Remove or move** — Move the hint defining the empty type into a short definition before Exercise 1.4.1.
- **Revise** — Explain how obtain unpacks the same two pieces that the forward proof constructed with angle brackets.

### Page 12 · A witness that varies by row

- **Add** — Use a two-element domain with P true only at 0 and Q only at 1 to illustrate why two independent witnesses would not suffice.
- **Remove or move** — Shorten the repetition of the diagonal description above Figure 1.5.
- **Revise** — Label the rows and columns false and true to align the picture with the next page’s Bool example.

### Page 13 · One column for all rows

- **Add** — Display the equality chain false = y = true and underline the equality reversed by symm.
- **Remove or move** — Cut the final clause about a row chosen after the argument is written. The order of the binders already makes this precise.
- **Revise** — Show the quantifiers for Exercise 1.5.1 with the two choices of response highlighted separately.

### Page 14 · Order of choices and resolution

- **Add** — Write the premises P ∨ Q and ¬P ∨ R before discussing what the second premise can produce.
- **Remove or move** — Move the last paragraph into the lemma on page 15 so both branches appear beside the conclusion.
- **Revise** — Give modus ponens and modus tollens as two short symbolic rules, then identify which one reappears in Exercise 1.6.1.

### Page 15 · Two resolutions for a log

- **Add** — Draw the derivation through R ∨ G to G ∨ G, identifying the proposition removed at each step.
- **Remove or move** — Remove the assertion that all premise pairs are covered after the case split has already shown this.
- **Revise** — Explain how id handles either copy of G and why the first split can terminate without inspecting the second premise.

### Page 16 · Reusing one witness

- **Add** — Expand rule x px into a disjunction, then cross out Q x using nq and circle the surviving R x.
- **Remove or move** — Move the formula a + b + 1 into the proof on the next page so readers can try to derive it.
- **Revise** — Give the new section its own scope note explaining what omega verifies once a parity witness is supplied.

### Page 17 · An explicit parity certificate

- **Add** — Show the equality 17 + 25 = 2 × 21 independently of the proposition EvenN 42 and point to each conjunct of pairExample.
- **Remove or move** — Move Solution 1.7.1 beside the other solution to protect the practice space.
- **Revise** — Explain that the second conjunct checks the arithmetic directly. It does not retrieve a computed multiplier from the proof of oddPair.

### Page 18 · Truncated subtraction and intervals

- **Add** — Use 6 = 2 × 3 and 6 + 4 = 2 × 5 to illustrate why the order of subtraction matters.
- **Remove or move** — Trim the generic advice on comparing candidates and use the space for a filled-dot and open-dot key.
- **Revise** — Extend Figure 1.8 by a short segment at 6 or state explicitly that its next interval lies outside the drawing.

### Page 19 · Existence and uniqueness of a half

- **Add** — Prove the needed division fact by induction, alternating remainders 0 and 1, or give a precise pointer to that proof.
- **Remove or move** — Remove the duplicate arithmetic argument for 37 once the general uniqueness result is available.
- **Revise** — Apply splitUnique to 37 and compare its witness with the independently checked 18. Align the Lean example with that reuse.

### Page 20 · A boundary counterexample

- **Add** — Put the two modified closed intervals on the same axis and mark their common point 2 with two witness labels.
- **Remove or move** — Move the detector story below a clear chapter-review divider.
- **Revise** — Rename the review to signal two adjacent reports. Label the two components of One as presence and exclusion before the next proof uses their projections.

### Page 21 · The three-detector contradiction

- **Add** — Add a diagram of the two edges AB and BC, with the closing edge CA drawn separately for Exercise 1.R.1.
- **Remove or move** — Move the triangle solution to the generous space on page 22 so the exercise can be attempted unaided.
- **Revise** — Distinguish the roles of eqv.mp and eqv.mpr by labeling their source and target endpoints.

### Page 22 · Reconstruction and elimination

- **Add** — State the combined equivalence between A ↔ C and the existence of B with both reports, and give the short Lean proof joining endpoints and reconstruct.
- **Remove or move** — Replace the repeated chapter-wide scope line with the exact use of excluded middle here.
- **Revise** — Lay out the two cases for B = ¬A in a table showing which signal satisfies each report.

### Page 23 · Sets as predicates

- **Add** — Insert a three-line dictionary for x ∈ S, S ⊆ T and S ∈ power T, including the type of each argument.
- **Remove or move** — Remove the opening suggestion that changing a predicate’s codomain still produces a predicate. Introduce sequences as general functions instead.
- **Revise** — Display the passage from pointwise equivalence to equality of propositions to equality of functions as two labeled steps.

### Page 24 · Power-set inclusion

- **Add** — Show the two boundary checks at 5 and 6 beside the threshold example and explain what change exposes to omega.
- **Remove or move** — Move the hint about choosing S to the forward implication of Exercise 2.1.2.
- **Revise** — Fix the direction label. Starting from inclusion of power sets, use S ⊆ S to derive S ⊆ T. The reverse implication composes inclusions.

### Page 25 · Choosing the set S

- **Add** — Label the first proof branch as the forward direction and unpack h S into its input S ⊆ S and output S ⊆ T.
- **Remove or move** — Defer union and difference to a lesson using them. Only intersection is needed for preMeet.
- **Revise** — Write U (f x) ∧ V (f x) as the common expansion explaining why rfl suffices.

### Page 26 · Images of disjoint singletons

- **Add** — Sketch true and false as separate inputs with arrows to the same output 0. Use the picture to identify the two witnesses.
- **Remove or move** — Move the solution to 2.2.1 beside the converse proof so the sources can be compared.
- **Revise** — Define injectivity in the second hint where the word first appears, referencing the formal condition on page 27.

### Page 27 · Left and right inverses

- **Add** — Include a second table column for subtracting one first and then adding one, with 0 mapping to 1.
- **Remove or move** — Trim the rehearsal of preimages in the preceding takeaway and retain the sentence about merging witnesses.
- **Revise** — Clarify that the reverse composite fails to fix 0. Label the domains on which each composite must be the identity.

### Page 28 · Recovering a shifted input

- **Add** — Give a short key to calc explaining how each underscore repeats the previous right side and why symm starts the chain.
- **Remove or move** — Cut the tautology about a preimage belonging to the domain from Solution 2.3.1.
- **Revise** — Explain how shifting by three generalizes the previous page’s shift by one. Identify all three missing outputs.

### Page 29 · A first induction on length

- **Add** — Write out total a 5 as two grouped blocks with indices 0, 1 and 2, 3, 4. Name the shifted sequence explicitly.
- **Remove or move** — Combine the two overlapping introductions to induction.
- **Revise** — Define the index range by 0 ≤ i < n. This avoids treating n − 1 as a valid last index when natural subtraction truncates at zero.

### Page 30 · Splitting a finite sum

- **Add** — Recompute 50 as 8 + 42 by splitting after two entries, with the suffix indexed locally from zero.
- **Remove or move** — Move the constant-sequence solution beside the odd-square proof so readers can compare their induction steps.
- **Revise** — Mark m as fixed and n as the induction variable. Label the precise addition rearrangement performed by Nat.add_assoc.

### Page 31 · Cantor’s diagonal predicate

- **Add** — Show an example row and its corresponding diagonal entry in a small membership table, then specialize the row equality at d.
- **Remove or move** — Move the odd-square argument to the preceding exercise spread, pairing it with a sketch of the extra border.
- **Revise** — Replace the language of choosing a membership decision by taking the negation of F x x. The Lean proof requires no decision procedure.

### Page 32 · A subset missed by every row here

- **Add** — List the first four initial segments, highlighting why the entry n is absent in row n even when n is zero.
- **Remove or move** — Move the note on embedding into the power set immediately below the singleton theorem for easier comparison with Cantor’s result.
- **Revise** — Explain how congrFun h a turns predicate equality into a transport from a = a to a = b.

### Page 33 · Even numbers and matrix entries

- **Add** — Give entries e, f, g and h a labeled two-by-two display for N alongside a, b, c and d for M.
- **Remove or move** — Move the general diagonalization takeaway before the exercise on even numbers, which uses a different construction.
- **Revise** — Name the three conjuncts in evens as landing in the target, covering the target and preventing repeated outputs.

### Page 34 · Matrix composition on columns

- **Add** — Illustrate the two paths contributing to the upper-left coefficient ae + bg, identifying the intermediate coordinate in each product.
- **Remove or move** — Move the solution to the swap-and-projection question beside the column tests on page 35.
- **Revise** — Show the four entries of the squared update matrix and connect the pair (8, 5) to the Fibonacci recurrence.

### Page 35 · Weaving two streams

- **Add** — Add a readings row to Figure 2.R using the next example’s first six outputs 0, 7, 10, 17, 20 and 27.
- **Remove or move** — Remove the prose listing of even and odd positions already visible in the table.
- **Revise** — Use instrument labels I and II to avoid confusing source A with the shared reading type A. Define % as remainder.

### Page 36 · Recovering both streams

- **Add** — Explain that Prod.ext creates two function equalities and funext then reduces each to a pointwise calculation.
- **Remove or move** — Trim the hint for 2.R.1 to a pointer to the left-inverse theorem so students still choose the recovering function.
- **Revise** — Print the namespace S2_R beside recover to distinguish this result from S2_3.recover on page 28.

### Page 37 · Replay and bijectivity

- **Add** — Finish the promised bijection explicitly. Combine injective with the preimage separate s and its certificate replay s in a single declaration.
- **Remove or move** — Move the engineering takeaway below this combined result.
- **Revise** — Use the spare space for a two-way diagram labeling which composite acts on pairs of streams and which acts on single recordings.

### Page 38 · Contract of linear search

- **Add** — Include the membership rule for a list with head x and tail xs. A key k occurs iff k = x or k ∈ xs. Explain how simp uses it in each branch.
- **Remove or move** — Cut the repeated termination argument about deleting the first element.
- **Revise** — Revise the preview of binary search. The proof on page 45 establishes correctness for a round budget. A separate count would certify the actual cost.

### Page 39 · Success, failure and short-circuiting

- **Add** — Tabulate each inspected head for keys 3 and 4, leaving later entries visibly uninspected after the first hit.
- **Remove or move** — Move the answer to 3.1.1 beside the concatenation solution on page 40.
- **Revise** — Replace the reference to evaluating both definitions with two calls to scan. The displayed equality checks Boolean results, while page 42 defines comparison counts.

### Page 40 · Quantifiers in a growth bound

- **Add** — Display ∃ c ∃ N ∀ n ≥ N beside the incorrect order ∀ n ∃ c, linking the difference to the witness game on page 13.
- **Remove or move** — Cut the second reminder that the order of choices matters.
- **Revise** — Show a specific pair of unequal thresholds and identify the first input where both bounds apply before generalizing to max M N.

### Page 41 · Choosing a growth constant

- **Add** — Contrast c = 8, N = 24 with c = 9, N = 12 and verify both on the same pair of axes.
- **Remove or move** — Shorten the first hint to ask which quantities are added and which must hold simultaneously.
- **Revise** — Explain that startup checks the precise cutoff in its second conjunct. The first conjunct alone would merely assert the existence of some bound.

### Page 42 · A separate comparison counter

- **Add** — Place the two branches of scan next to those of cost and show how an instrumented search could return both values.
- **Remove or move** — Delete the second statement that key comparisons are the cost unit.
- **Revise** — Identify the extra proof needed to connect the two recursive functions. Prove that the two projections of the instrumented search agree with scan and cost respectively.

### Page 43 · A sharp worst-case bound

- **Add** — Combine upper and tight into a single worst-case statement with an arbitrary length-n input and an attaining example. Include n = 0.
- **Remove or move** — Shorten the repeated prose about the late hit by pointing back to the second list in earlyLate.
- **Revise** — Differentiate the assumption of fullMiss from its conclusion. A last-position hit disproves the converse.

### Page 44 · Candidates in binary search

- **Add** — Add a column to the trace counting the remaining candidates as 4, 2 and 1, plus a five-candidate example showing rounding.
- **Remove or move** — Remove the ambiguous phrase about two to the power k minus one.
- **Revise** — Write the bound as 2^(k − 1) and state that the test is nonincreasing under false < true. Explain why seek still probes a singleton if rounds remain.

### Page 45 · Why the endpoints must vary

- **Add** — For width w = r − l, derive the two possible new widths by subtracting the relevant endpoints. Show where integer rounding enters.
- **Remove or move** — Replace the repeated three-probe narrative with a reference to Figure 3.R and one worked inequality.
- **Revise** — Explain generalizing l r by spelling out the induction hypothesis for an arbitrary smaller interval containing the same cut.

### Page 46 · A budget that is too small

- **Add** — Draw the two-probe decision tree on [0, 4] and mark the leaf shared by cuts 0 and 1.
- **Remove or move** — Cut the duplicated reminder about a fixed probe budget in the scope line.
- **Revise** — Distinguish the counterexample for seek from a universal lower bound. If claiming the latter, prove that a depth-k binary decision tree has at most 2^k leaves.

### Page 47 · Multiples and division with remainder

- **Add** — State the quotient–remainder theorem with 0 ≤ r < d and supply a proof or a specific prerequisite for uniqueness.
- **Remove or move** — Remove the repeated observation that the multiplication-witness definition accepts zero.
- **Revise** — Specify that a tray count fills all slots exactly. Explain that ac_rfl regroups products and sums after distribution. The numerical count 67 is the witness used by combine.

### Page 48 · Whole turns and positive moduli

- **Add** — Show a numerical decomposition such as 17 = 5 × 3 + 2 before and after two full turns.
- **Remove or move** — Cut the sentence about prohibiting division by zero. The witness equation already settles zeroDivides.
- **Revise** — Explain why _hm is unused in revolutions. The physical clock has positive size, while Lean defines a remainder even for modulus zero.

### Page 49 · Little-endian word values

- **Add** — Place the weights 1, 2, 4 and 8 over the four Booleans and display the reversed reading beside them.
- **Remove or move** — Move Solution 4.2.1 to face the padding proof so the practice prompts stay together.
- **Revise** — Replace the unsupported maximum claim in fits by the implication from v < 2ᵏ to v ≤ 2ᵏ − 1. Attainment would need an example.

### Page 50 · Universal property of the gcd

- **Add** — Justify the bounded divisor test. For p > 0 and p = dk, both factors are positive, so d ≤ p. Explain why testing zero is harmless.
- **Remove or move** — Move the Euclidean reduction paragraph next to its application in the proof of common.
- **Revise** — Label Nat.dvd_gcd as the imported reverse implication. Explain the decreasing remainder argument independently of this library call.

### Page 51 · Tracing Euclid’s algorithm

- **Add** — Arrange 84, 30, 24, 6 and 0 as successive input pairs, showing which quantity decreases and which common divisors persist.
- **Remove or move** — Remove the duplicated reminder about bounding divisors from the hint for 4.3.1.
- **Revise** — Explain why mutual divisibility gives equality even at zero. Separate the finite verification for 13 from the general characterization of a prime.

### Page 52 · Arrival times on the wheel

- **Add** — Justify the modulus change by factoring three from both sides of 6x = 15q + 9. Divide the entire equation, including the term with q.
- **Remove or move** — Remove the repeat of the position list below Figure 4.4.
- **Revise** — Use “step” for one six-stop advance and “revolution” for fifteen stops. The five-step period then has a single clear meaning.

### Page 53 · From a dial to memory banks

- **Add** — Identify one pair of repeated labels in Figure 4.5, marking lanes 0 and 4 with a shared outline readable in grayscale.
- **Remove or move** — Remove the prose recitation of both complete rows of bank numbers.
- **Revise** — Specify word addresses and give the unreduced address formula before taking its remainder. Keep the scope note distinguishing equal bank labels from a timing prediction.

### Page 54 · Collision criteria for strides 2 and 3

- **Add** — Explain cancellation of a shared base by adding its complementary residue. Show 3 × 3 = 8 + 1 in the next step.
- **Remove or move** — Move the stride-two solution beside the stride-three group proof.
- **Revise** — State the argument about differences over integers or order the indices first. Truncated subtraction on Nat can erase a negative difference.

### Page 55 · What a decoder proves

- **Add** — Map enc, dec and RoundTrip to the hypotheses of S2_3.recover and demonstrate that unique follows by specializing that earlier theorem.
- **Remove or move** — Remove the repeated calculation after giving the earlier proof a precise cross-reference.
- **Revise** — Replace “odd-stride result” with “stride-three result” in Solution 4.5.2. The theorem spread fixes the stride at three.

### Page 56 · Unused pairs and one-sided inverses

- **Add** — List all four Boolean pairs and mark which two are reachable under the example encoder. Trace the decoder on an unused pair.
- **Remove or move** — Remove the suggestion that a right inverse could handle these unreachable outputs for this encoder.
- **Revise** — Conclude explicitly that a right inverse here would supply a preimage of (true, true), contradicting spare.

### Page 57 · Two simultaneous clock readings

- **Add** — Expand 5q ≡ 1 modulo 7 into 15q ≡ 3 and then q ≡ 3, explaining the reduction by 14q.
- **Remove or move** — Move Exercise 4.R.1 to the next page beside the second question.
- **Revise** — Either justify why simultaneous divisibility by five and seven gives divisibility by 35 or let the explicit substitution establish the period.

### Page 58 · The next simultaneous event

- **Add** — Mark 17, 52 and 87 on a time axis and use the same parameterization to exclude intermediate events.
- **Remove or move** — Replace the bank and encoding footer here with a scope note identifying the fixed periods five and seven.
- **Revise** — Show that two successful times have forms 35a + 17 and 35b + 17. If a < b, the gap is at least 35.

### Page 59 · Odd sums in two formulations

- **Add** — Draw the 3-by-3 square, the two new strips and the final corner. Prove odds n equals the sum defined by total in Section 2.4.
- **Remove or move** — Trim the second rehearsal of the induction principle already used on page 30.
- **Revise** — Explain what the new recurrence makes explicit compared with oddSquares and label the two algebraic expansions in the Lean step.

### Page 60 · Concentric squares and border counts

- **Add** — Show the actual concentric rings of sizes 10² − 8² = 36 and 12² − 10² = 44, totaling 80.
- **Remove or move** — Remove the suggestion that four one-unit L-shaped expansions are themselves concentric rings.
- **Revise** — Present 17 + 19 + 21 + 23 as a second method that computes the same area difference. Mark border as an arithmetic check.

### Page 61 · Three residue classes of orders

- **Add** — Give Figure 5.2 enough vertical space for the bottom circles 10, 13 and 16, which currently overlap the caption.
- **Remove or move** — Move the caption fully below the last row and remove the reference to columns.
- **Revise** — Write “Adding three extends each row.” Label the two premises supplied to ih separately, namely n − 3 < n and 8 ≤ n − 3.

### Page 62 · Why eight is the sharp threshold

- **Add** — Conclude explicitly from gap and allLarge that 8 is the least starting point of an uninterrupted run of attainable totals.
- **Remove or move** — Remove the phrase about ordering both counts from order47. Its formal witness stores only the small-pack count.
- **Revise** — Connect the least-witness hint to the strong-induction solution by explaining how the latter excludes a witness at each successive size.

### Page 63 · Counting tips in full binary trees

- **Add** — Draw the uneven example and its mirror side by side, marking three tips and two forks on each.
- **Remove or move** — Cut the paragraph that gives the surplus argument immediately before repeating it in the proof.
- **Revise** — Label the two induction hypotheses with their child trees. Explain why a tip is a whole tree and no empty constructor occurs.

### Page 64 · Two mirror operations

- **Add** — Display the intermediate fork after one swap and the restored fork after two, with ha and hb attached to the appropriate subtrees.
- **Remove or move** — Move the warning about unary nodes back beside balance. A unary node affects the tip count relation, while mirroring twice concerns shape.
- **Revise** — Define “leading” as the head of the stored list when introducing low-first exponents.

### Page 65 · Repeated squaring by bit list

- **Add** — Add a nonpalindromic trace such as [false, true], whose exponent is two. Reversing the bits changes it to one.
- **Remove or move** — Trim the first trace of exponent five because the worked example repeats it.
- **Revise** — Write x^(n + n) explicitly and identify let y as the shared recursive result. The theorem powerSpec verifies values without counting multiplications.

### Page 66 · Padding and changing the accumulator

- **Add** — Point from decode to value in Section 4.2 and to the equality of decoders in E.5. Explain how that equality transfers the padding result.
- **Remove or move** — Remove the prose list of intermediate states already printed in Figure 5.5.
- **Revise** — Label n as the decreasing quantity and a + 3n as the preserved quantity in the table headings.

### Page 67 · Generalizing the accumulator

- **Add** — Write the induction hypothesis with its explicit universal quantifier over the accumulator, then instantiate it at a + 3.
- **Remove or move** — Shorten the new trace by omitting the intermediate states already illustrated with different values on page 66.
- **Revise** — Explain that structural decrease of the first argument ensures termination and runSpec establishes the returned value. Both support the heading about total correctness.

### Page 68 · Stack conventions and suffixes

- **Add** — Label Figure 5.R with the expression 2 + (3 + 5), initial stack [9] and empty continuation. Identify the point where the second subtree starts.
- **Remove or move** — Merge the repeated descriptions of pushing a literal and adding operands.
- **Revise** — State precisely when the original stack is preserved. The compiled expression leaves its result above it before the suffix runs, and the suffix can consume entries.

### Page 69 · The compiler simulation

- **Add** — Expand the plus case into three intermediate execution equations, showing the suffix passed to hx and the stack passed to hy.
- **Remove or move** — Move the closed-program exercise to page 70 so the full pair of prompts appears together.
- **Revise** — Define none as the addition instruction before exec. A short stack is handled by addTop and is separate from the instruction encoding.

### Page 70 · Swapping subexpressions safely

- **Add** — Use a nonempty example with stack [9] and suffix [none]. Both expression orders produce 10 above 9 before the suffix leaves [19].
- **Remove or move** — Cut the repeated description of the empty stack from Solution 5.R.1.
- **Revise** — Identify the exact equality requiring commutativity in swap and explain that compileOK itself preserves operand order without that assumption.

### Page 71 · 6.1 · Counting list positions

- **Add** — Show how fabrics [4,4] and cuts [1,2] yield four positions but only two distinct pairs.
- **Remove or move** — Condense the three consecutive warnings about repeated labels into that example.
- **Revise** — Label the arguments of grid explicitly. The cut list comes first in the function call, while fabric appears first in each output pair.

### Page 72 · 6.1 · Exchanging the lists

- **Add** — Print the first two outputs after exchanging the lists, (1,4) and (1,7), beside the original pair of entries.
- **Remove or move** — Move the observation about unequal row lengths next to a sketch of rows of lengths two and one.
- **Revise** — Ask readers to distinguish swapping coordinates within each pair from reordering the sequence of pairs.

### Page 73 · 6.2 · Strict surplus

- **Add** — Trace the induction on [4,3,7,5,4] with capacity four. After two removals the surplus grows from three to four.
- **Remove or move** — Move Exercise 6.2.1 to face its companion on page 74.
- **Revise** — Explain that the existential witness x is a load. An implementation returning a server number needs an index as well.

### Page 74 · 6.2 · Capacity by contraposition

- **Add** — Add [4,3,3,2] beside the exact fit to show that equal totals can also hide an overload.
- **Remove or move** — Move the suggested induction to an optional second proof after the solution.
- **Revise** — Align the first hint with the printed argument by asking which witness overflow supplies if the sum exceeds capacity.

### Page 75 · 6.3 · Roles and committees

- **Add** — Annotate the two summands in choose with “includes the distinguished candidate” and “excludes the distinguished candidate.”
- **Remove or move** — Drop the six-item enumeration in the paragraph because the table already gives every ordering.
- **Revise** — Explain why the empty committee counts once and how fact counts arrangements of its own fixed membership.

### Page 76 · 6.3 · Ordering factor

- **Add** — Derive the shift identity by partitioning all next labels into j repeats and the legal extensions of each ordered list.
- **Remove or move** — Move that interpretation from the end of page 77 to just before the local lemma.
- **Revise** — Use the additive equation throughout so the proof also covers k greater than n without reasoning about truncated subtraction.

### Page 77 · 6.3 · Boundary selections

- **Add** — Place P(0,0), P(0,1) and P(1,1) side by side to illustrate the split into empty, impossible and complete orders.
- **Remove or move** — Bring Exercise 6.3.1 here from the previous page so both questions precede their answers.
- **Revise** — End by deriving C(n,n) = 1 from fullOrder, orders and the positivity of n factorial.

### Page 78 · 6.4 · Prefixes of Pascal rows

- **Add** — Explain why c has the same initial conditions and recurrence as choose in §6.3, or reuse that definition.
- **Remove or move** — Cut the second explanation of the inclusive endpoint after retaining the numerical prefix through two.
- **Revise** — Correct “a term x” to “a term of degree k” and label the two contributions by degrees k−1 and k for k positive.

### Page 79 · 6.4 · The complete row

- **Add** — Show rowPart(3,4) = 1 + 3 + 3 + 1 + 0 beside rowPart(3,3) to make the extra index visible.
- **Remove or move** — Move the polynomial interpretation into a link to the two-variable expansion on page 198.
- **Revise** — In the final induction step display both equal old prefixes before turning their sum into a power of two.

### Page 80 · 6.5 · Tiles and separators

- **Add** — Write (2,0,3) below Figure 6.5 and tag slots three and four as the chosen subset of positions.
- **Remove or move** — Move the paragraph on compulsory tiles to Exercise 6.5.1 so the first counting problem allows empty trays throughout.
- **Revise** — Label the two recursive calls by the removed first symbol and explain why the bar count is one less than the tray count.

### Page 81 · 6.5 · Counting separator words

- **Add** — Work the split ways(2,1) = ways(1,1) + ways(2,0) = 3 before introducing nested induction.
- **Remove or move** — Replace the repeated out-of-range induction with the page 79 result after unifying the coefficient definitions.
- **Revise** — Distinguish the positional bijection in the prose from the equality of recurrences proved by starsBars. Point to the inverse maps on page 83.

### Page 82 · 6.5 · Decoding tray counts

- **Add** — Trace the word bar, tile, bar from right to left, starting at (0,[]) and ending at (0,[1,0]).
- **Remove or move** — Remove the temporary use of b for the number of trays. Keep b as the separator count throughout.
- **Revise** — Specify that reduced checks the count after reserving tiles. Give the forward and inverse maps on triples with positive entries.

### Page 83 · 6.5 · Two inverse maps

- **Add** — Show a diagram from allocations to words and back, marking each round trip with its theorem name.
- **Remove or move** — Move the single-tile identity called step outside the long final proof and explain it before case analysis.
- **Revise** — Identify which round trip rules out collisions of allocations and which guarantees that every Boolean word has a preimage.

### Page 84 · 6.5–6.6 · Restricting the bijection

- **Add** — Apply inventory to the decoded word and substitute recoverWord to derive the reverse count implications explicitly.
- **Remove or move** — Move the repeated explanation of the two mask branches into the definition caption.
- **Revise** — Bridge the two lessons by reading the same bit string first as tile separators and then as selected positions. Explain the changed meaning of true.

### Page 85 · 6.6 · Membership versus length

- **Add** — Give a duplicate-filled length-one output [false], [true], [true] that has exactly the right members but the wrong length.
- **Remove or move** — Move Solution 6.6.1 to page 86 alongside the filter calculation.
- **Revise** — Label the two directions of generated as soundness and coverage. State why varying the proposed word in the induction hypothesis permits testing its tail.

### Page 86 · 6.6 · Absence of repetitions

- **Add** — List the four accepted words in bit notation and underline their different missing positions.
- **Remove or move** — Remove the suggestion that a length comparison alone settles distinctness unless coverage and finite cardinality are invoked explicitly.
- **Revise** — Label the three proof obligations in uniqueMasks as distinct left block, distinct right block and disjoint blocks.

### Page 87 · 6.6–6.R · Two disjoint blocks

- **Add** — Demonstrate failure with equal prefixes and the same singleton family on both sides, then specialize distinctBlocks to false and true.
- **Remove or move** — Move the general lemma before uniqueMasks to avoid proving the same block argument twice.
- **Revise** — Introduce the pair recurrence with a drawing of the three internal, one internal and six crossing pairs in the example.

### Page 88 · 6.R · Counting conflicts

- **Add** — Draw a ten-by-ten ordered-pair array and identify its diagonal and the two copies of every unordered pair.
- **Remove or move** — Move the example of the balancing move to page 89 beside its general proof.
- **Revise** — Distinguish the assumption that the job groups are disjoint from the arithmetic identity merge, whose inputs are just two natural numbers.

### Page 89 · 6.R · Balancing two loads

- **Add** — Use the open space for a worked move from (6,4) to (5,5), reducing conflicts from 21 to 20.
- **Remove or move** — Move the general chapter warning about repeated representations out of the scope line here.
- **Revise** — Extend the argument to repeated moves. The natural conflict count strictly falls until the loads differ by at most one. Prove this termination claim separately in Lean.

### Page 90 · 7.1 · Normalizing a finite experiment

- **Add** — Supply the six-by-six grid mentioned in the prose. Shade the final row and column, identifying their shared cell.
- **Remove or move** — Remove the repeated introduction of exact rational arithmetic after the prerequisite paragraph.
- **Revise** — Distinguish the condition t positive used by complement from the bounds on a needed for probabilities. Show a = 3, t = 2 as a diagnostic case.

### Page 91 · 7.1 · Counting before dividing

- **Add** — Count one way to roll two and six ways to roll seven, making the final warning measurable.
- **Remove or move** — Move the convention for division at zero from the middle of the solution to a margin note.
- **Revise** — Say that six verifies the resulting fraction. Explain how to derive the 36 ordered outcomes and 25 avoiding pairs from gridSize.

### Page 92 · 7.1 · An event on a finite list

- **Add** — Conclude with a Lean theorem applying unitInterval to the rational casts of hits and length for a nonempty list.
- **Remove or move** — Move the nonempty sampling requirement into the workshop opening, leaving splitCount valid on any list.
- **Revise** — Clarify that the predicate sees a value. Equal values occupy distinct positions but this predicate must classify them identically.

### Page 93 · 7.2 · Independence and conditioning

- **Add** — Fill the cells with the even and high events of the next page, showing each count before dividing by six.
- **Remove or move** — Delete the second recitation of all four cell weights immediately above the table.
- **Revise** — Label the conditioning column and mark which factor cancels in each direction of unchanged. Cross-reference the feasible bounds on page 95.

### Page 94 · 7.2 · A complement of mass zero

- **Add** — Test b = 1 to show that the complementary event satisfies the product equation even when its conditional probability is undefined.
- **Remove or move** — Move the orphaned workshop heading to the top of page 95.
- **Revise** — Rename Exercise 7.2.1 “Independence of the complement” so its title matches complementEvent and avoids suggesting division by zero.

### Page 95 · 7.2–7.3 · Feasible tables and flags

- **Add** — Give an impossible example with a = b = 3/4 and j = 1/4. The neither cell would have weight −1/4.
- **Remove or move** — Remove the repeated opening question about the direction of conditioning in favor of one comparison of 90/100 and 90/585.
- **Revise** — Use “at least” and “at most” in feasible. Translate p, hit and stray from the table before defining posterior.

### Page 96 · 7.3 · Bayes’ rule in two directions

- **Add** — Derive the overall flag mass by adding p times hit and (1−p) times stray, then connect posterior to bayes in Lean.
- **Remove or move** — Eliminate the unexplained sample-size changes. Use 10,000 objects for both priors or explicitly scale the counts.
- **Revise** — Separate the cancellation identity for positive marginals from the probability interpretation requiring a feasible joint table.

### Page 97 · 7.3 · Undefined versus zero

- **Add** — Evaluate amongFlags 0 5 as some 0 alongside amongFlags 0 0 as none, and include both in the checked example.
- **Remove or move** — Move §7.4 to the next page, combining its introductory paragraphs.
- **Revise** — Replace “empty population” with “batch with no flags.” A nonempty batch may have an empty conditioning group even if some items are marked.

### Page 98 · 7.4 · Weighted sums

- **Add** — Show how the list [(2,3/4),(6,1/4)] expands under avg before the numerical variance computation.
- **Remove or move** — Cut the repeated normalization sentence once the introduction on page 97 is combined with this one.
- **Revise** — Describe Law as a list of weighted values and add a separate validity predicate. Explain that linear holds even for lists violating that predicate.

### Page 99 · 7.4–7.R · Indicators in pairs

- **Add** — Map the four cells of Figure 7.2 onto sums zero, one and two, showing which two cells merge.
- **Remove or move** — Move the numerical predictions for fair bits into the table so the prose can ask readers to predict the ordering first.
- **Revise** — Specify 0 ≤ p ≤ 1 for the coin model and distinguish that interval from the unrestricted identity in coinVar.

### Page 100 · 7.R · The sum of two indicators

- **Add** — Express moment as avg on an explicit three-entry law and prove that equivalence. Use the same law to identify spread with variance.
- **Remove or move** — Move the solution for opposite bits beside the correction calculation on page 101.
- **Revise** — Include a numerical calculation for independent fair bits to complete the three rows promised in Figure 7.R.

### Page 101 · 7.R · The covariance term

- **Add** — Show the expansion E[(S−m)²] = E[S²] − 2mE[S] + m² and indicate where total mass one is used.
- **Remove or move** — Replace the repeated list of feasible bounds with a direct link to feasible on page 95.
- **Revise** — Define covariance via the expected product and explain why XY is the indicator of joint success. The contribution to variance is twice that covariance.

### Page 102 · 8.1 · Tiles and the empty word

- **Add** — Put the five width-four words into two groups under Figure 8.1 and label each group by its suffix length.
- **Remove or move** — Remove the second statement that the empty strip has one tiling.
- **Revise** — Point directly to pages 191–193 for binary intervals. Replace the generic scope line with the three tasks of counting, recognizing and proving uniqueness for tile lists.

### Page 103 · 8.1 · Size of the generator

- **Add** — Use a deliberately repeated length-two tiling to show how a list can have the correct size yet miss a legal word.
- **Remove or move** — Move the informal all-squares argument out of the inductive proof and into the hint.
- **Revise** — Explain that positive uses just one positive summand and nonnegativity of the other, matching its single recursive call.

### Page 104 · 8.1 · An independent legality test

- **Add** — Test [2,1], [3] and [1,1] at width three. One passes, one violates the allowed widths and one misses the total.
- **Remove or move** — Bring the statement of exactTiles onto this page beside Legal, leaving space for the proof to follow.
- **Revise** — Write [] and [[]] next to their interpretations to expose the extra list layer in the generator.

### Page 105 · 8.1 · Strong induction on width

- **Add** — State the induction hypothesis for every shorter width and every candidate suffix before decomposing the word.
- **Remove or move** — Extract the width-zero characterization as a named lemma on page 104 to shorten the nested cases.
- **Revise** — Separate the forward and reverse steps for a square and a domino. In the converse, name the exact generator block accepting each prefix.

### Page 106 · 8.1–8.2 · From enumeration to recurrence

- **Add** — Close §8.1 by combining size, exactTiles and distinctTiles explicitly, then link count to the Fibonacci indexing on page 202.
- **Remove or move** — Reuse distinctBlocks from page 87 with prefixes 1 and 2 in place of the repeated concatenation proof.
- **Revise** — Give the characteristic polynomial once, identifying integer factorization as the discovery step and natural arithmetic as the verification domain.

### Page 107 · 8.2 · Uniqueness by cancellation

- **Add** — Write both recurrence equations at n and underline the shared term 6a(n) after substituting the two induction equalities.
- **Remove or move** — Remove the suggestion in Exercise 8.2.1 to repeat the power substitution already checked by candidate.
- **Revise** — Point to the two smaller recursive calls by name and explain why they justify the cancellation for every n.

### Page 108 · 8.2–8.3 · Existence and merge cost

- **Add** — Formalize the impossible initial pair (1,0) alongside ambiguity. It distinguishes lack of a solution from failure of uniqueness.
- **Remove or move** — Move the spoken list of level costs into Figure 8.3 to make room for a merge trace.
- **Revise** — Show why merging [1,3] with [2,4] uses three comparisons while [1,2] and [3,4] use two.

### Page 109 · 8.3 · Exact comparison budget

- **Add** — Display the substitution 2 budget(h) + 4N − 1 = 2hN + 2N + 1 and identify N = 2^h.
- **Remove or move** — Move the definition of budget below the merge diagram on page 108 so each summand has a visual referent.
- **Revise** — Write the identity symbolically before the prose, explaining how the additive form avoids truncation on naturals.

### Page 110 · 8.3–8.4 · Bounds and coefficient shifts

- **Add** — For N = 2^h and h ≥ 2, put the two bounds in one line, hN/2 ≤ budget(h) ≤ hN, interpreted over the rationals.
- **Remove or move** — Remove the second description of inserting a leading zero.
- **Revise** — Draw aligned rows for A and rxA, then subtract by columns to motivate factor. Explain the change from natural counts to signed coefficients.

### Page 111 · 8.4 · A geometric series

- **Add** — List the first four coefficients for r = −2 and the corresponding product coefficients 1, 0, 0, 0.
- **Remove or move** — Move the explanation of function extensionality to the first line of the proof, where it motivates choosing an arbitrary index.
- **Revise** — Call the result the series for the constant polynomial 1 to distinguish it from the sequence of all ones.

### Page 112 · 8.4–8.5 · Running sums and tests

- **Add** — Work through the running sums of 3, −2, 4 and recover the original coefficients by first differences.
- **Remove or move** — Replace the two verbal lists of indicator totals with a four-row table for the two inputs, union, intersection and sum.
- **Revise** — Relate the new hits definition to the generic function on page 92, either by reuse or an explicit equality.

### Page 113 · 8.5 · Counting repeated observations

- **Add** — Assign position numbers to both occurrences of 2 and list the positions passing each test and their intersection.
- **Remove or move** — Move the all-three-positive prompt behind a first hint about grouping cases by their number of successes.
- **Revise** — State the target additive equation for Exercise 8.5.2 explicitly so readers can check which side contains the triple intersection before the solution.

### Page 114 · 8.5–8.6 · A third test and a schedule

- **Add** — Derive a list-level three-test identity by induction using triple at the head and the shorter-list result at the tail.
- **Remove or move** — Replace the repeated proof of partition with a reference to splitCount after reconciling the two hits definitions.
- **Revise** — Explain why common multiples here occur every fifteen days. Demonstrate why multiplying periods fails for periods four and six.

### Page 115 · 8.6 · One day at a time

- **Add** — Tabulate the increments of the five counters on days 1, 3, 5 and 15 to account for every case in sieve.
- **Remove or move** — Move the quotient proof beside the other two divisors on page 116.
- **Revise** — Replace the repeated fifteen-day tally with a check at day fourteen followed by the simultaneous update. Explain why the number of free days stays at eight.

### Page 116 · 8.6–8.R · Counters and shifts

- **Add** — Test the floor formula at n = 16, where sixteenth-day availability raises the count to nine. Explain why a fixed division count still leaves operand sizes to consider.
- **Remove or move** — Move the paragraph about cutting a strip to Exercise 8.R.2.
- **Revise** — Replace the three divisor proofs with a lemma for any positive divisor and instantiate it at 3, 5 and 15.

### Page 117 · 8.R · Reading a coefficient

- **Add** — Mark the degree-zero and degree-one branches of op directly in Figure 8.R so the exceptional cases are visible.
- **Remove or move** — Reuse Series and unitSeries from §8.4 in place of defining the same coefficient objects again.
- **Revise** — Name the multiplier in Exercise 8.R.1. Specify that op a = delta is the hypothesis needed to recover T.

### Page 118 · 8.R · Two ways to cut a strip

- **Add** — Work m = 1 and n = 2 as a five-cell strip with six uncrossed tilings and two crossing tilings.
- **Remove or move** — Move the display for recover beside its question to leave space for the cut diagram.
- **Revise** — Spell out the n = 0 and n = 1 base calculations for the recurrence proof. Label the physical cut as its combinatorial motivation.

### Page 119 · 8.R · From words to integer coefficients

- **Add** — Use the open lower half for a chain from t(n) to the integer cast of count(n), then to the cast of the generator length using size.
- **Remove or move** — Remove the unrelated merge-budget warning from this closing page.
- **Revise** — Cite exactTiles and distinctTiles at the last step. Explain why length now counts each legal word once.

### Page 120 · 9.1 · Active vertices

- **Add** — Draw a two-vertex component with all four ordered pairs beside an isolated vertex. Mark exactly where an outgoing witness exists.
- **Remove or move** — Delete the second definition of a binary relation and reserve its space for the diagram.
- **Revise** — State that sharing a project may fail transitivity. Show three people connected through two different projects before imposing the theorem’s additional hypothesis.

### Page 121 · 9.1 · Independent relation laws

- **Add** — Compare Nearby and the singleton relation in a table recording symmetry, transitivity, reflexivity and the active set.
- **Remove or move** — Remove the final sentence of the second hint, which repeats the instruction to test zero.
- **Revise** — Ask readers to apply onSupport to the singleton relation and locate the precise hypothesis that fails when attempting the same argument for Nearby.

### Page 122 · 9.2 · Projection and reconstruction

- **Add** — Print the two projected tables beside the original rows. Highlight the shared course used to manufacture the extra pairings.
- **Remove or move** — Replace the second narration of Ada’s mistaken room with a question identifying the failed dependency.
- **Revise** — Explain the direction of each implication in lossless. Any original row survives projection and rejoining, while the dependency excludes spurious rows.

### Page 123 · 9.2 · A fabricated Boolean row

- **Add** — Write both supporting triples in full, (false,true,false) and (true,true,true), and identify their common coordinate.
- **Remove or move** — Move the explanation that Lab ignores the course bit into the example before the projections are evaluated.
- **Revise** — Rename Exercise 9.2.2 “Changing the determined column.” The middle column remains the determinant while its dependent column changes from room to student.

### Page 124 · 9.3 · Composing relations

- **Add** — Give a row and column with two matching intermediate positions. Their arithmetic product is two while their Boolean product is true.
- **Remove or move** — Merge the repeated descriptions of the existential test into the worked matrix entry.
- **Revise** — Separate the finite matrix calculation from Then on arbitrary types. The natural-number Tick example uses a witness without enumerating all states.

### Page 125 · 9.3–9.4 · Grouping witnesses

- **Add** — Draw the three arrows from x through u and v to z. Bracket the first two edges and then the last two without moving the witnesses.
- **Remove or move** — Remove the second statement of the least-closure criterion after the station example.
- **Revise** — Show how Trip.stay and two successive calls to Trip.extend build the new journey from A to C.

### Page 126 · 9.4 · Concatenating trips

- **Add** — Trace a fixed trip followed by a two-edge trip, removing the last edge of the second trip before restoring it.
- **Remove or move** — Remove the misleading instruction to decompose the trip whose first edge remains first.
- **Revise** — Replace it with a hint asking which trip exposes the final edge of the combined route. Point to induction on q in appendTrip.

### Page 127 · 9.4–9.5 · Travel and equivalence

- **Add** — Generalize noDrop to any relation R with R a b implying a < b, as suggested by the exercise, or explicitly restrict its statement to all increasing pairs.
- **Remove or move** — Move the clock example to the next page beside clock.
- **Revise** — Distinguish the role of reflexivity in finding a common witness from symmetry and transitivity in transporting memberships.

### Page 128 · 9.5 · Forgetting part of a label

- **Add** — Take hours 1 and 3. Their clock labels differ but their parity labels coincide. Use this pair to refute the converse of coarsen.
- **Remove or move** — Replace the abstract constant-function aside with this continuation of the clock example.
- **Revise** — Give a sufficient condition for the converse and prove it by applying injectivity of g to the composed labels.

### Page 129 · 9.6 · A partial order of machines

- **Add** — Draw a small coordinate plot for the two requests and mark their common feasible region above and to the right of (4,5).
- **Remove or move** — Move the simultaneous-use warning to the worked comparison on page 130.
- **Revise** — Explain why two opposing Fits proofs give equality via Prod.ext, then contrast antisymmetry with the symmetry condition from §9.1.

### Page 130 · 9.6 · The least sufficient machine

- **Add** — Test capacities (6,8), (6,9) and (7,9) against both jobs to separate failure, the least upper bound and a larger bound.
- **Remove or move** — Replace the repeated scheduling caveat with the simultaneous demand (8,13).
- **Revise** — Label the two uses of test as forward and reverse implication. Derive uniqueness of the least bound by applying antisymmetry to two proposed joins.

### Page 131 · 9.R · Changing representatives

- **Add** — Trace the trip from room 19 through rooms 16 and 20 to room 24, identifying both within-floor legs in stable.
- **Remove or move** — Remove the shift from road maps to rooms by introducing the building model at the outset.
- **Revise** — Define Ticket as a predicate taking a second room as input. Specify that stability uses transitivity and both mutual trips alone.

### Page 132 · 9.R · Predicates as component labels

- **Add** — Add the intermediate equivalence between membership of z in each of two tickets. Then show how propext and funext convert those equivalences into equality.
- **Remove or move** — Move the claim of antisymmetry to the workshop after before is defined.
- **Revise** — Retitle Exercise 9.R.2 “Mutual reachability gives equal tickets” to match the exact theorem proved at this stage.

### Page 133 · 9.R · An order on actual labels

- **Add** — Show that the constantly false predicate cannot be a ticket under reflexive reachability. Therefore before cannot compare it even with itself.
- **Remove or move** — Replace one repetition of “component labels” with an explicit description of the image of Ticket.
- **Revise** — Draw the dependency from fromTicket through stable and onLabels to componentOrder. Pair equalTickets with fromTicket to state both directions together.

### Page 134 · 10.1 · Reports become edges

- **Add** — Draw reports 7 to 7, 7 to 8 and 8 to 7, then show the single undirected edge surviving the transformation.
- **Remove or move** — Remove the duplicate chapter preview about routes and cost bounds.
- **Revise** — Explain that a predicate already ignores duplicate reports. The unequal-endpoint test removes loops, and the disjunction permits either direction as evidence.

### Page 135 · 10.1 · Minimality by inclusion

- **Add** — Use the same stations to test a rule requiring both reports. The edge between 7 and 8 then disappears under Hears.
- **Remove or move** — Move the reminder about unequal endpoints next to the backward branch of minimal.
- **Revise** — Clarify that minimal uses symmetry of E alone. Combine it with simpleNear and survives to state the complete least-graph result.

### Page 136 · 10.2 · The five-cycle diagram

- **Add** — Give Figure 10.2 a taller frame and a clear caption gutter. In this PDF vertices D and E and their connecting edge cover caption text.
- **Remove or move** — Move the degree definition to the first degree-counting argument.
- **Revise** — Qualify the shortest odd obstruction as a claim about simple graphs and explain that twoMoves itself does not need simplicity.

### Page 137 · 10.2 · A closed odd walk

- **Add** — Show a five-step walk with repetitions by traversing a triangle and then one edge out and back. Verify which hypotheses of fiveSteps it meets.
- **Remove or move** — Cut the premature summary of the four-step argument before the workshop.
- **Revise** — Distinguish proving that a five-edge closed walk forbids a split from verifying that the illustrated five-cycle is itself triangle-free.

### Page 138 · 10.3 · Relabeling both axes

- **Add** — Print the two-by-two adjacency matrices of Up and Down in the order false, true. Show the intermediate matrix obtained by swapping only rows.
- **Remove or move** — Remove the repeated verbal account of simultaneous row and column permutations.
- **Revise** — Mark the two inverse laws and the adjacency equivalence as separate obligations, then explain which law simplifies each preimage in backward.

### Page 139 · 10.3–10.4 · Inverse composition

- **Add** — Draw forward maps U to V to W and reverse maps W to V to U. Trace one vertex through the composition and back.
- **Remove or move** — Move the opening of §10.4 to the page defining Walk and Closed.
- **Revise** — Introduce the names g and q in the exercise itself. Explain how each simplification in compose cancels one adjacent inverse pair.

### Page 140 · 10.4 · A closed set as a barrier

- **Add** — Compare Walk.step, which prepends an edge, with Trip.extend, which appends one. Construct the route 1 to 3 to 5 in both representations.
- **Remove or move** — Move the alternative hint using destinations reachable from x to a second proof requiring an append lemma.
- **Revise** — Align the main hint with page 141 by asking which vertices cannot reach y and why prepending an edge preserves the barrier.

### Page 141 · A closed cut and a directed star

- **Add** — Show why a stationary walk gives the contradiction at y in the cut proof, then sketch the two pairs of opposing arrows.
- **Remove or move** — Move the comparison of five and three vertices into the hint for 10.5.2.
- **Revise** — Explain that Valid checks edge membership alone. Even an empty route starting outside V passes that test.

### Page 142 · Checking two route certificates

- **Add** — Tabulate each route with separate columns for its vertex list and emitted pairs. Point out the repeated center in the first row.
- **Remove or move** — Move the Hamilton solution onto the facing page with 10.5.2.
- **Revise** — Explain why the inductive step in arcCount must apply the hypothesis at y rather than at x.

### Page 143 · Edge counts and road costs

- **Add** — Draw the three weighted roads and mark each vertex with its proposed potential, using different styles for weights and potentials.
- **Remove or move** — Move the note about Hamilton cycles up beside the failed permutation test.
- **Revise** — Explicitly retire the earlier edge list E before giving the weighted relation the same name. Explain which argument now stores cost.

### Page 144 · A lower bound that telescopes

- **Add** — Display p(y) ≤ p(u) + c ≤ (p(x) + w) + c and identify c as the cost of the tail.
- **Remove or move** — Move the substitution instructions into a margin note next to the Lean case split.
- **Revise** — Rewrite the hint using d(u) + w − d(v) over integers so a negative slack cannot disappear through truncated natural subtraction.

### Page 145 · From a shortest route to plane counts

- **Add** — Draw the four construction stages above the table and shade the unbounded face of the triangle.
- **Remove or move** — Remove the second explanation of the two move increments. Preserve the caution about general embeddings.
- **Revise** — Name the two halves of optimum as an attained cost and a universal bound, then start the geometric argument under a distinct heading.

### Page 146 · Face lengths as an extra hypothesis

- **Add** — Trace the single face around a lone edge in both directions. Its two sides show why the extra inequality needs justification.
- **Remove or move** — Move the explanation of boundary contributions before Exercise 10.7.1.
- **Revise** — Replace the compressed elimination instruction with the intermediate equality 3v + 3f = 3e + 6, leaving the final substitution for the reader.

### Page 147 · Two obstructions and a coloring model

- **Add** — Compute f = 7 for the first candidate and compare its required 21 sides with 20 available. Relate the second bound to the absence of odd cycles in bipartite graphs.
- **Remove or move** — Move the lone-edge exception to the preceding problem.
- **Revise** — Introduce the job labels as all natural numbers, starting at zero, before presenting Conflict.

### Page 148 · A triangle forces three slots

- **Add** — Show a strip of jobs 0 through 5 with slots 0,1,2,0,1,2. Mark the triangle and the first repeated slot.
- **Remove or move** — Move the remark about checking eight triples next to the local Lean assertion.
- **Revise** — Distinguish the three directed premises of needThree from the symmetric relation in the example. The proof uses only the displayed edges.

### Page 149 · What the roster counts

- **Add** — Write out the endpoint stream for one loop and two parallel edges beside ends. Contrast this with a roster listing each incident label once.
- **Remove or move** — Cut the duplicated explanation of loop multiplicity in the second paragraph.
- **Revise** — State immediately that repeated isolated vertices are allowed, matching the quantifier over edges in Roster.

### Page 150 · The degree increment

- **Add** — Demonstrate bump with roster [0,0,1]. Prepending 0 increases the total by two even though only one endpoint was added.
- **Remove or move** — Move the worked graph’s total of six into a separate line below the degree vector.
- **Revise** — Distinguish the unrestricted increment lemma from the handshaking theorem, which will need exactly one roster copy per incident vertex.

### Page 151 · Handshaking and parity

- **Add** — Derive the even number of odd-degree vertices by reducing the degree sum modulo two. Check that the impossible list has three odd entries.
- **Remove or move** — Move the comment about repeated isolates next to the roster definition.
- **Revise** — Write the induction step explicitly as the tail sum plus one for each endpoint, keeping the loop case visible.

### Page 152 · Trees with unary nodes

- **Add** — Draw a rooted tree with one node of each nonleaf kind. Name the parent and children at each step from root to leaf.
- **Remove or move** — Move the prediction about inserting a link below a question inviting the reader to predict its effect.
- **Revise** — Clarify that the constructors represent finite rooted shapes with ordered children and that arbitrary graph trees may require more branches.

### Page 153 · The surplus leaf

- **Add** — Annotate an uneven split with the two leaf contributions and the single new fork. Include the small example’s edge count for comparison.
- **Remove or move** — Move the three constructor counts into a compact row aligned with the displayed tree.
- **Revise** — Rewrite the fork step as tips(l) + tips(r) = forks(l) + forks(r) + 2, then identify the new root.

### Page 154 · The decision tree and its caption

- **Add** — Reserve enough vertical space for the entire depth-two diagram. Its four dark leaf markers currently cover parts of the caption.
- **Remove or move** — Move the depth-four comparison with twenty outcomes to Exercise 11.2.1.
- **Revise** — Recaption Figure 11.2 to say that two questions distinguish at most four outcomes. Match the four labels to the five candidate cuts in the paragraph.

### Page 155 · Depth as a question budget

- **Add** — Show the three terminal answer strings for the uneven quiz using Y, NY and NN. Compare their lengths with the maximum.
- **Remove or move** — Move complete next to the sharpness exercise so the first proof can focus on arbitrary quizzes.
- **Revise** — Explain why max(a,b) + 1 ≤ k + 1 supplies both child budgets in the induction.

### Page 156 · Capacity and realizability

- **Add** — Construct a depth-five tree with exactly twenty leaves by splitting four of the sixteen leaves at depth four.
- **Remove or move** — Move the opening of the traversal lesson beside its new tree type on the next page.
- **Revise** — Distinguish a tree with twenty available outcomes from an interview whose permitted questions can actually separate those cases.

### Page 157 · Traversal order loses information

- **Add** — Draw the two trees with inorder list [1,2] and compare their preorders. This gives a visible witness to the loss of shape.
- **Remove or move** — Move Exercise 11.3.1 to join the second reflection question on page 158.
- **Revise** — Flag that nil is an empty subtree, unlike the vertex counted as leaf in 11.1. Mark the change of Tree namespace.

### Page 158 · Double reflection and parent pointers

- **Add** — Trace double reflection on a one-sided tree with repeated labels. Explain why matching output lists would leave its shape undetermined.
- **Remove or move** — Move the definition of a spanning tree immediately before the parent certificate conditions.
- **Revise** — Specify that the first formal conclusion is a finite chain of parent selections. A graph walk additionally requires every selected edge to exist.

### Page 159 · A decreasing rank

- **Add** — Give a failed certificate on the line 0,1,2 with parent choice 2 → 0. Rank drops but Link fails on this step.
- **Remove or move** — Move the definition of Link up beside that example.
- **Revise** — In the successor case say that the parent of any nonroot vertex has rank at most n, including when that parent is the root.

### Page 160 · From chains to actual walks

- **Add** — Add a lemma converting Climbs into a walk by induction, assuming an edge from each nonroot to its parent. Apply both parts of line.
- **Remove or move** — Move the finite count of selected edges to a separate corollary with an explicit finite vertex set.
- **Revise** — Explain why a self-selection contradicts strict descent and how noPair prevents duplicate undirected selections.

### Page 161 · The three-station triangle

- **Add** — Restore the missing lower-right station marker in Figure 11.5. Add station names and label edges a, b and c beside their costs.
- **Remove or move** — Remove the repeated explanation that deleting one edge leaves a tree.
- **Revise** — Map each Omit constructor to a specific edge and display its retained edges and total cost, distinguishing the two equal-cost choices.

### Page 162 · Maximum cost versus strict maximum

- **Add** — Mark which comparison cancels a and which cancels b, then relate each surviving inequality to an omitted edge in the figure.
- **Remove or move** — Move the tie solution onto the facing page beside uniqueness.
- **Revise** — Separate existence of an optimal omission, certified here by weak inequalities, from the strict assumptions needed to force every optimizer to agree.

### Page 163 · What a binary code occupies

- **Add** — Draw the code with leaves 0, 10 and 11. Shade the four depth-three extensions of the first leaf.
- **Remove or move** — Delete the second verbal account of the same extension count and use a single depth variable k.
- **Revise** — Explain that Code permits only full branching. A general prefix-free family may leave unused slots even at its maximum depth.

### Page 164 · The capacity equality

- **Add** — List the eight length-three strings in groups beginning with 0, 10 and 11, linking the partition to the sample calculation.
- **Remove or move** — Move the insufficient-budget solution next to the general bound on page 165.
- **Revise** — Distinguish the recursive count proved by kraft from the correspondence between these counts and sets of extensions. Supply that correspondence by induction.

### Page 165 · From integer slots to shares

- **Add** — Use the open lower half for the worked division 4/8 + 2/8 + 2/8 = 1. Compare a partial family such as 0 and 10.
- **Remove or move** — Move the budget-one example here to introduce the inequality.
- **Revise** — State which hypothesis returns when recovering equality. A short budget omits leaves whose paths have not yet ended.

### Page 166 · Rows, functions and propositions

- **Add** — Give a notation key linking Bool operations to their logical readings, and contrast a Boolean comparison with a proposition asserting equality.
- **Remove or move** — Move the complete classification of unary functions to the solution on page 167.
- **Revise** — Label 00 through 11 as input pairs here. In the unary exercise those strings record two outputs in a fixed order.

### Page 167 · Unary tables and equality detection

- **Add** — Set out columns for x, y, agree and Boolean equality. Mark the two rows exchanged when the inputs swap.
- **Remove or move** — Remove the repeated verbal list of output values once the four-row comparison is visible.
- **Revise** — Explain why the unary proof must use function extensionality after splitting the two results. Recorded outputs determine a function by exhausting its domain.

### Page 168 · Minterms and selectors

- **Add** — Expand the 01 row into its indicator and coefficient. Evaluate it at 01 and 11 so the role of the negated literal is visible.
- **Remove or move** — Move the redundancy observation beside Exercise 12.2.2.
- **Revise** — Change the description of rows to explain that each of four indicators is gated by its stored output bit, whereas mux selects between two branches.

### Page 169 · Two meanings of redundancy

- **Add** — Work through rows at the input 10, showing that the sole surviving term evaluates to f true false even when that value is false.
- **Remove or move** — Remove the unconditional claim that every node below a duplicated branch is saved.
- **Revise** — Qualify the hardware conclusion. The equality permits reuse, while the actual savings depend on which signals were shared already.

### Page 170 · What three NAND identities establish

- **Add** — Supply the induction from a positive finite number of input bits to a Boolean formula, including a way to generate constants from an available bit.
- **Remove or move** — Move the shared-wire example beside the low circuit.
- **Revise** — Limit the description of basis to the three gate identities it proves. Identify the additional construction needed for arbitrary arity.

### Page 171 · Shared gates in the half adder

- **Add** — Draw four NAND gates and both wires leaving t. Then mark the additional inversion that would supply the carry from t.
- **Remove or move** — Move the cost discussion directly below this diagram.
- **Revise** — Extend the trace table to include both middle outputs. Separate the four gates computing low from the total for a complete two-output NAND circuit.

### Page 172 · Reading the Karnaugh map

- **Add** — Outline the two horizontal pairs of ones and mark the vertical pair under 11 with a different line style. Show the wraparound adjacency of columns 10 and 00.
- **Remove or move** — Remove the early paragraph that gives the consensus proof twice.
- **Revise** — Refer to the precise cells in the merge example and name the bit eliminated by their adjacency.

### Page 173 · Witnesses for essential inputs

- **Add** — Put the two rows with y = 1 and z = 0 side by side. Record both slim and the expression after deleting its first term.
- **Remove or move** — Move the general minimality warning below this comparison.
- **Revise** — Explain why a single row defeats one proposed deletion, whereas a pair agreeing on y and z defeats every function of those inputs.

### Page 174 · Value of the final carry

- **Add** — Append a line to the three-stage trace showing the final carry’s weight of eight. Display the input list in least-significant-first order.
- **Remove or move** — Remove the duplicate verbal account of the local identity above the table.
- **Revise** — Describe ripple as returning a natural-number value including overflow. It does not expose a separate carry field or a list of output bits.

### Page 175 · The variable carry in induction

- **Add** — Write the induction step with tail values X and Y as low + 2(X + Y + high), then regroup using stage.
- **Remove or move** — Move the output 100 beside its place values so readers can compare it with the low-first input.
- **Revise** — Identify which carry the induction hypothesis receives and why fixing false at the outset prevents its application.

### Page 176 · Overflow and a stronger hypothesis

- **Add** — Use the available space for a two-bit example with operands 3 and 0. Toggling the carry changes the full sum from 3 to 4, while truncation gives 0.
- **Remove or move** — Merge the repeated ripple summary and takeaway.
- **Revise** — Point out that oneMore depends on complete output and would fail as an equality of truncated natural values.

### Page 177 · Balanced words and stronger tests

- **Add** — Show running balances for () and )(, both of even length. Prove nonnegative prefix balance by induction on wrap and join, tracking final balance zero.
- **Remove or move** — Move the transducer comparison to the chapter review.
- **Revise** — Distinguish the parity invariant verified on page 178 from the stronger prefix claim introduced here.

### Page 178 · Induction over grammar evidence

- **Add** — Draw the derivation trees of (()) and ()() side by side. Annotate both with witness two but mark their different final production rules.
- **Remove or move** — Move the odd-word question beside its short solution on page 179.
- **Revise** — Clarify that the formal proof for adjacent builds one derivation p and reuses it for each operand of join.

### Page 179 · A run of the change detector

- **Add** — Add the missing initial 0 to 0 transition if this table is intended to prepare the next example. Show the resulting four output bits.
- **Remove or move** — Move the discussion of ambiguous starting states into the prompt for 13.2.2.
- **Revise** — Label Figure 13.2 as a trace of a particular word and distinguish it from a complete transition table.

### Page 180 · Recovering a word from changes

- **Add** — Trace undo on 0101 with initial state zero and align each recovered bit with the state for the next step.
- **Remove or move** — Move the empty-input case to the beginning of the proof to match the Lean induction.
- **Revise** — Explain how a left inverse implies injectivity for a fixed starting state, leaving the unknown-state counterexample as a separate exercise.

### Page 181 · Pausing a recognizer

- **Add** — Give a short run split at a visible boundary, for example 10 followed by 11, and record the saved state between blocks.
- **Remove or move** — Move the definition of toggle immediately before that trace.
- **Revise** — Spell out the two equations for run on empty and nonempty lists, then identify the library identity that compresses the displayed mathematical induction.

### Page 182 · Separating prefixes by a suffix

- **Add** — Try prefixes 1 and 11 followed by the same symbol 1. Starting from false, compare their final states and acceptance decisions.
- **Remove or move** — Move the note about lower bounds beside the forward reference to 13.R.
- **Revise** — Make the final logical step explicit. Equal states yield equal decisions because both are evaluated by one fixed acceptance predicate.

### Page 183 · Tracking a pair of machines

- **Add** — Trace the four pairs for input 1101 from the all-false start. Include the empty input to explain the default value of lastBit.
- **Remove or move** — Remove the second explanation of switching between union and intersection.
- **Revise** — Relate w.foldl to run from the preceding lesson and explain why induction needs arbitrary starting states in both coordinates.

### Page 184 · Changing only the acceptance test

- **Add** — Give one word accepted by exactly one component, such as 10 with both machines starting false. Compare the union and intersection verdicts.
- **Remove or move** — Move the opening tape paragraph next to its configuration definition.
- **Revise** — Replace the repeated state-count observation with an example of unreachable pairs obtained by running identical machines from equal starts.

### Page 185 · Tape coordinates before and after a tick

- **Add** — Draw three cells at −1, 0 and 1 before and after the move, marking the head with an arrow distinct from the stored symbol.
- **Remove or move** — Move the claim about a return trip to the two-step exercises.
- **Revise** — Explain why the write uses c.head even though the second component of the result already names a different position.

### Page 186 · A surviving write and a state collision

- **Add** — Label the paths in Figure 13.R with the completed words 0011 and 00011 and their opposite required decisions.
- **Remove or move** — Move the prompt for 13.5.2 beside its partner so the two writes are visible together.
- **Revise** — Replace “second head position” with “head immediately before the second write.” After the second move the head has returned to the origin.

### Page 187 · Block words that separate states

- **Add** — Check the zero-length cases explicitly. When i = 0 the distinguishing suffix is empty, so the two answers can already differ before another symbol arrives.
- **Remove or move** — Move the finiteness hypothesis into a displayed formula.
- **Revise** — Describe it as the collision property required here and direct readers to E.4 for its proof on Fin n.

### Page 188 · The quantifiers in a separating suffix

- **Add** — Display the state function g(i) after i zeros. Show how correctness forces g to be injective while the finiteness hypothesis forces a collision.
- **Remove or move** — Move the pointer to the bounded version in E.6 below noMachine.
- **Revise** — Demonstrate why one fixed suffix cannot distinguish three prefixes simultaneously when each completed word receives only a binary decision.

### Page 189 · Order laws behind cancellation

- **Add** — Give an example on two elements where the comparison relation is empty. Every map preserves it, yet a constant map fails injectivity.
- **Remove or move** — Remove the second general introduction to the three appendices.
- **Revise** — Use “comparability of distinct elements” in the setup and state irreflexivity explicitly. StrictMap encodes preservation alone, with the other laws supplied later.

### Page 190 · An injectivity proof from comparisons

- **Add** — Follow the scaling calculation with the consequence that 3x + 2 = 3y + 2 forces x = y, identifying the three premises used.
- **Remove or move** — Move the generic observation about other strictly increasing maps to the example.
- **Revise** — Explain the role of classical contradiction in moving from the impossibility of x ≠ y to equality on an arbitrary type.

### Page 191 · Truncation and the binary boundary

- **Add** — Add the corresponding integer values −2 and −1 beside the natural subtractions. Name the lost premise of cancel as strict order preservation.
- **Remove or move** — Move the first explanation of digit counts into Figure B’s caption.
- **Revise** — Label its logarithm column with base two and distinguish eight possible codes from encoding the number eight itself.

### Page 192 · Locating a number between powers

- **Add** — State the precise comparison rule n.log2 < k iff n < 2ᵏ for n positive. Explain why consecutive power intervals never overlap.
- **Remove or move** — Move the doubling solution to join the bit-budget solution on page 193.
- **Revise** — Identify the forward bounds as imported facts and show how applying the comparison rule in each direction leaves a single possible integer.

### Page 193 · The register as an affine function

- **Add** — Put a two-line loop beside run, then display both tail evaluations with initial registers 2r + d and d.
- **Remove or move** — Move the example starting at one directly below the loop so the updates can be traced as they are read.
- **Revise** — Explain how the common suffix contribution cancels from the comparison, leaving the seed multiplied by a power of two.

### Page 194 · A prefix stored in the register

- **Add** — Split 101 after the first bit and run the suffix 01 from seven. Recover 29 from 4·7 + 1 and compare with the original trace.
- **Remove or move** — Move the hint about generalizing the register alongside the corresponding induction step.
- **Revise** — Explain why a leading zero in the suffix still counts toward the shift even though its numerical contribution vanishes.

### Page 195 · Translating the prime test

- **Add** — Prove the equivalence between primeTest and PrimeN. A divisor of a positive p has value at most p and therefore gives an element of Fin (p + 1).
- **Remove or move** — Cut the duplicate announcement of the short-input result.
- **Revise** — Give E.1 a scope line about natural divisors and the empty factorial, reserving the state-count warning for E.6.

### Page 196 · Descending to a prime factor

- **Add** — Work through a short descent such as 12 to 6 to 3, identifying the strictly decreasing argument and the composed divisibility witnesses.
- **Remove or move** — Move the two classical negation steps into a brief explanation beside the code.
- **Revise** — State exactly what exampleSix checks. Its equality and inequalities suffice to demonstrate compositeness without testing both factors for primality.

### Page 197 · A prime beyond a chosen bound

- **Add** — Show N = 0 and N = 1 explicitly. Both yield the factor 2 and illustrate why the positivity part of covers matters.
- **Remove or move** — Merge the repeated infinitude paragraph and takeaway into one corollary.
- **Revise** — Define a bound for a finite list by folding maximum from zero, then use beyond to exhibit a prime outside the list.

### Page 198 · From a recurrence to the binomial sum

- **Add** — Prove that poly x y n k equals the indicated finite sum by induction on k. Multiplying earlier terms by y increases their y exponents by one.
- **Remove or move** — Remove the repeated explanation of the first two partial polynomials.
- **Revise** — Display the weighted Pascal step with like coefficients aligned and state the natural-number domain before the motivating expansion.

### Page 199 · The out-of-range coefficient

- **Add** — Connect the local outside lemma to the identical recurrence in 6.4. If that section becomes a formal dependency, include it in the standalone chapter download.
- **Remove or move** — Remove the duplicate row-sum specialization from the closing paragraphs.
- **Revise** — Show explicitly where k = n enters shift and how the remaining off-diagonal term vanishes before factoring.

### Page 200 · A strip split and a recurrence

- **Add** — Draw the two possibilities at a marked cut. Show why a crossing domino is impossible if either side is empty.
- **Remove or move** — Move the repeated list of starting values into a small table matching strip lengths with Fibonacci indices.
- **Revise** — Describe the tiling interpretation as motivation here and link directly to the formal index-shift theorem on page 202.

### Page 201 · A seven-cell strip and a rectangle

- **Add** — Illustrate the square-sum induction with a rectangle and an outlined square attached along the side of length F(n+1).
- **Remove or move** — Move the numerical products 3·5 and 2·3 into a diagram of the two cases for the seven-cell strip.
- **Revise** — State that splitSeven computes a Fibonacci value. Combine it with fibonacciCount to certify the strip count explicitly.

### Page 202 · A shifted sequence and a deleted label

- **Add** — Increase the reserved height for Figure E.4. Its caption currently runs through “New label” and the lower row of numbered circles.
- **Remove or move** — Move the caption fully below both rows and keep the deleted 2 visually separate.
- **Revise** — Explain that closeGap accepts any natural input but its injectivity claim excludes the deleted label.

### Page 203 · Injectivity away from the deleted label

- **Add** — Show the failure if label 2 is retained. Both 1 and 2 compress to 1, demonstrating the need for the exclusion hypotheses.
- **Remove or move** — Move the repeated five-label calculation into a worked annotation of Figure E.4.
- **Revise** — Divide the proof into the two same-side and two mixed-side cases, marking which cases use disjoint output ranges.

### Page 204 · Undoing two different shifts

- **Add** — Trace the induction on labels [2,0,1,1]. After deleting 2, the repeated tail indices 1 and 2 lift to original indices 2 and 3.
- **Remove or move** — Move the empty-state case beside the initial contradiction at n = 0.
- **Revise** — Explain separately how compression changes label values and how discarding the first input changes positions.

### Page 205 · Reversing the orientation of a word

- **Add** — Show a pair of rows with weights 4,2,1 and 1,2,4. Follow 110 with the reversed input 011 to verify the register gives three.
- **Remove or move** — Remove the numerical answer from the introduction so the example remains a genuine test.
- **Revise** — Point out why a palindrome such as 101 would fail to expose an orientation error.

### Page 206 · An adapter for repeated squaring

- **Add** — Test the adapter with base two and high-first word 110. Compare the correct value 64 with the unadapted result 8.
- **Remove or move** — Move the zero-base boundary case into a worked line explaining the empty exponent and the convention 0⁰ = 1.
- **Revise** — Annotate the four rewrites with the interface each supplies and indicate why reverseValue is used backwards.

### Page 207 · Two short words with a common state

- **Add** — Display i ≤ n − 1 and j ≤ n, then derive 2i ≤ 2n − 2 and j + i ≤ 2n − 1 for positive n.
- **Remove or move** — Move the final decision argument to the exercise solution.
- **Revise** — Identify the empty prefix as one of the n + 1 inputs. Explain how Fin.ext converts a repeated index into state equality.

### Page 208 · The one-state boundary

- **Add** — Complete the one-state example with ε and 0. An accepting state misclassifies 0 and a rejecting state misclassifies ε. Both words have length below two.
- **Remove or move** — Move the n = 0 observation next to the initial-state assumption.
- **Revise** — Distinguish the unbounded collision theorem used by impossible from the bounded prefix lemma needed for the next exercise.

### Page 209 · Choosing the erroneous word

- **Add** — Add a two-row decision table. If the common state accepts, the word with j zeros is wrong. If it rejects, the word with i zeros is wrong.
- **Remove or move** — Merge the two closing explanations of quantifier order.
- **Revise** — State that the proof splits on an arbitrary predicate P. An executable procedure selecting a witness would need a way to decide acceptance.

### Page 210 · Reproducing the verification

- **Add** — Show one declaration with its printed page, source line and sample dependency report. Explain what kernel replay checks and what requires comparing the English and formal statements.
- **Remove or move** — Delete the inline copy of the three commands already in the code block.
- **Revise** — Specify the extracted Discrete directory and distinguish the standalone module name from the repository’s MathBooks.Discrete target.

### Page 211 · Subject index from A to F

- **Add** — Give Bijection two destinations, the definition on page 27 and the separator application on page 80. Add the binomial theorem under B.
- **Remove or move** — Move entries beginning with an indefinite article under their mathematical nouns.
- **Revise** — Keep direct links to lessons while adding a second destination for decision-tree capacity on page 155.

### Page 212 · Subject index from F to S

- **Add** — Add entries for injectivity of compression on page 203 and the state collision on page 204. Include the logarithm under L.
- **Remove or move** — Consolidate the neighboring memory-bank entries pointing to page 53 and the duplicate finite pigeonhole labels pointing to page 202.
- **Revise** — Give shortest paths distinct links for the model on 143 and optimality proof on 145.

### Page 213 · Subject index from S to W

- **Add** — Use the spare column for theorem lookups including tree edge count on page 154, truncated subtraction on 191 and the short-error proof on 209.
- **Remove or move** — Move the binomial theorem to B and the merging cost to M, retaining useful cross-references.
- **Revise** — Give truth tables separate destinations for propositional logic on page 5 and Boolean functions on 166.
