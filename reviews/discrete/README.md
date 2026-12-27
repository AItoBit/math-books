# Discrete Mathematics with Lean 4

## Editorial assessment of the 212-page edition

The best reason to keep the book’s two-page lesson format is that a student can read an idea, inspect a proof and try a related problem in a single sitting. The main weakness appears where the reader must infer how an application becomes a mathematical model. In probability, graphs and computation, a proof of an equation can leave the most instructive part of the argument unwritten. Give that transition a name, a picture and a proof whenever the next result needs it.

The page numbers in this review refer to the first-semester PDF at [commit 3423ef3](https://github.com/AItoBit/math-books/blob/3423ef3c82db3797e6fd0526381cb4e44d1a6f6c/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf). The archived project PDF has identical extracted page text throughout. The files differ at the byte level. The recommendations describe that original edition, including the short Verso companion at that commit.

## Five priorities for revision

1. **Make every proof findable.** The printed project organizes 94 lessons into 69 theorems, 25 lemmas, 94 worked examples and 188 solved exercises. All 376 archived declaration names appear on their assigned PDF pages. At the reviewed commit, the repository’s Discrete module contains 13 theorems. A student following page 3 cannot find the first proof in that companion. Connect every lesson to a working declaration and make the introductory build commands match the linked source.
2. **Connect models to their hypotheses.** On pages 94–103, separate sample spaces, event weights and rational identities. On pages 147–148, explain the geometric work needed to pass from a drawing to the count rules. On pages 160–161, distinguish parent chains from edges belonging to a spanning tree. The page register gives individual repairs.
3. **Give the student room to work.** Keep both questions visible before any answer. Offer a short hint first, followed by the mathematical solution, then the Lean proof. In print, move a long proof to a clearly labeled continuation whenever the code would otherwise become too small. Include the statement, essential calculation and conceptual conclusion together.
4. **Turn recurring objects into cumulative examples.** The bit order on pages 53, 72 and 195 matters on pages 206–207. The quantifiers on page 16 control the conclusion on page 209. Bring these later results forward as motivating questions and refer back to the original definitions when closing the argument.
5. **Raise the ceiling with transfer problems.** After a successful computation, ask which assumptions the proof actually used. For example, vary the stride on page 59, replace uniform outcomes by weighted ones on page 94, or ask which extra hypotheses let a decreasing-rank certificate produce a spanning tree on page 160. Introduce harder variants only with a complete solution and an explicit formal target.

## A model revision for the probability lesson

Start with the 2,000 objects in Figure 7. Of the 20 marked objects, 18 are flagged. Of the 1,980 unmarked objects, 99 are flagged. A randomly selected flagged object therefore comes from a group of 117 objects, and 18 of them are marked. The requested probability is 18/117 = 2/13. The detection rate 18/20 has a different denominator because its starting group is the marked objects.

To obtain the general formula, partition the flagged objects by their mark status. If the marked proportion is p, the detection rate is h and the false-positive rate is s, then ph is the marked-and-flagged proportion and (1−p)s is the unmarked-and-flagged proportion. The groups are disjoint. Their sum must be positive to condition on a flag. Dividing the first contribution by that sum gives ph/(ph+(1−p)s).

The printed result called sorter checks the numerical answer. The separate result called bayes proves a rational identity for positive marginals. A complete formal treatment of the application would also justify the partition and the induced probability calculation. The short companion used 95 marked flags and 99 unmarked flags in another population. Keep that experiment as a comparison only if the change of assumptions is explicit.

## Reproducibility and page design

- The archived project records Lean 4.28.0 and Std. Its own verification report records successful compilation and replay. The reviewed repository pins Lean 4.36.0. A release must identify which source and toolchain its checks cover. Historical evidence cannot certify edited declarations.
- In the archived declarations table, 14 type previews end inside a local binding, including collision on page 29 and both acceptance formulas on page 185. Six further previews include recursive proof equations on pages 105, 106, 107, 118 and 202. Use elaborated theorem types for the verification index. The corresponding source declarations contain the missing material.
- All 869 internal link destinations in the reviewed PDF have page numbers in range. A numerical destination check does not establish that the label names the intended page. Four further links are external resources on page 212.
- Monospaced text falls below 10 points on 24 pages. The smallest measured spans occur on pages 83 (8.0 pt), 87 (8.6), 118 (8.8), 154 (8.5), 156 (8.8) and 160 (8.6). Give these pages additional space first. The ordinary worked example on page 98 shows how a short listing can coexist with a readable explanation.
- Replace chapter-title indexing with concept entries and subentries. Readers looking up a left inverse, a proof by cases or a finite-state lower bound should land at the definition, at least one worked example and a related exercise.

## Release criterion

For each lesson, a reader should be able to identify the assumptions, reproduce the argument without opening code, attempt both exercises before seeing the solutions, and locate the precise formal claims. Report the proportion of named results passing Lean separately from the remaining modeling obligations and any proposed extensions. A numerical proof count alone cannot describe all three.

## Page register

The page numbers below refer to the [original PDF](https://github.com/AItoBit/math-books/blob/3423ef3c82db3797e6fd0526381cb4e44d1a6f6c/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf). These are recommendations for the reviewed edition. A separate [verification index](https://aitobit.github.io/math-books/verification/Discrete/) covers the replacement.

### Page 1 · Cover and scope

- **Add.** Caption the seven rows of Pascal’s triangle with a question about the sum of row six. Point to §6.4 for its proof.
- **Remove or move.** Move the compiler badge to a dated verification panel.
- **Revise.** Distinguish the printed project’s Lean 4.28.0 from the repository’s 4.36.0 companion.

### Page 2 · Contents

- **Add.** Give separate page numbers for the notation, proof guide, routes and verification. Include the titles of the supplementary proofs.
- **Remove or move.** Remove the unexplained jump from C to E, preserving legacy links as aliases.
- **Revise.** Make chapter headings link to their section menus and mark R as a cumulative problem.

### Page 3 · First Lean proof

- **Add.** Show the active goal after each introduction and the type of the pair fed to f.
- **Remove or move.** Move the installation exercise below a working project link.
- **Revise.** Link the archived path to a downloadable file defining pack. Explain that MathBooks/Discrete.lean begins with a different example.

### Page 4 · Reading notation

- **Add.** Work out 2 − 5 on Nat and Int and contrast 7 / 2 on Nat and Rat. Include the type annotations.
- **Remove or move.** Move the list notation into a second group for data structures.
- **Revise.** Qualify Boolean equality by its comparison instance. Matching mathematical equality requires a correctness law.

### Page 5 · Proof methods

- **Add.** Show a goal changing from P ∧ Q into two subgoals. Explain the dots used to focus each one.
- **Remove or move.** Move grind and omega below the basic proof patterns and add prerequisites for arithmetic.
- **Revise.** Distinguish ordinary simp from simp only with an explicit list. Show one reversed rewrite.

### Page 6 · Study routes and reproducibility

- **Add.** Give two independent build recipes, each pinned to its own source tree. List prerequisites for the route from recursion to machines.
- **Remove or move.** Move bibliographic information to the references. Remove unlinked references to copying a lesson.
- **Revise.** Label proof coverage per edition. Running a companion build cannot certify every printed declaration.

### Page 7 · Logic chapter opening

- **Add.** Attach an everyday conditional to the truth table. Ask which observation breaks the promise before showing the answer.
- **Remove or move.** Reveal the shaded row after the reader’s prediction in the digital version.
- **Revise.** Name the classical two-valued interpretation and mark the offending row with a symbol as well as color.

### Page 8 · Conditionals and currying

- **Add.** Bridge the table and proof by explaining how a false premise eliminates any need for an output on actual inputs.
- **Remove or move.** Replace the repeated full walkthrough from page 3 with a two-line recall task.
- **Revise.** Identify explicitly how False.elim converts the contradiction 8 < 3 into the target.

### Page 9 · Converse exercises

- **Add.** Offer a hint to find the row where Q is true and P is false. Show how that row becomes False and True in Lean.
- **Remove or move.** Move both answers behind a visual break for self-testing.
- **Revise.** Label the two uses of p in the first answer and contrast the converse with contraposition.

### Page 10 · Telescope interlock

- **Add.** List the four permissible triples determined by the two checks and circle the idle example.
- **Remove or move.** Move the satisfiability definition beside the idle example so the theorem’s derivation remains continuous.
- **Revise.** Map the two projections of Policy to the companion’s policy.mp and policy.mpr through the corresponding equivalence.

### Page 11 · Weaker contracts

- **Add.** Ask why the idle sensor with an open shutter singles out the motor. Show which direction of Policy is needed.
- **Remove or move.** Remove the final return to the previous idle example unless both idle states are compared.
- **Revise.** Spell out that the countermodel E false, S and T true satisfies necessity by vacuity and violates sufficiency.

### Page 12 · Equivalence and distribution

- **Add.** Expand rintro once into an introduction followed by a case split. Mark the retained proof of P on both branches.
- **Remove or move.** Move the aside about excluded middle to the next exercise.
- **Revise.** Connect the equivalence to an actual rewrite by simplifying a nested formula with absorption.

### Page 13 · De Morgan and clauses

- **Add.** Demonstrate the strength of the classical direction by taking Q = P. The identity implication then yields ¬P ∨ P.
- **Remove or move.** Cut the vague comparison of truth tables and constructions in the takeaway.
- **Revise.** Highlight precisely where deciding P supplies a side and why the reverse direction needs no such decision.

### Page 14 · Predicates and witnesses

- **Add.** Compare the least-element statement over Nat and Int. For any proposed least integer k, its predecessor is smaller.
- **Remove or move.** Move the separate reminder about Nat beside the numeric example.
- **Revise.** Display all three checks for witness 13, including 3 × 13 + 1 = 40, before the compressed decide proof.

### Page 15 · Empty types and shared witnesses

- **Add.** Add the failed variant with separate existence hypotheses. On Bool, equality to false and equality to true have incompatible witnesses.
- **Remove or move.** Move the general witness checklist to the margin.
- **Revise.** Explain how cases on an element of Empty closes a goal with zero branches and why this cannot supply a witness.

### Page 16 · Order of quantifiers

- **Add.** Draw the promised two-by-two table for Boolean equality. Mark each row’s witness and the missing all-marked column.
- **Remove or move.** Move the reference to growth constants to the end as a forward link to page 44.
- **Revise.** Show the two equations yielding false = true, reversing the second before composing them.

### Page 17 · Dependent responses

- **Add.** Include a move-by-move trace for a proposed fixed bound of 12 and a request of 12.
- **Remove or move.** Cut the final generic dependency advice once the moves are annotated.
- **Revise.** Contrast a particular empty row with the absence of a full column using the preceding diagonal table as a counterexample.

### Page 18 · Resolution

- **Add.** Write the derivation as L ∨ R, then R ∨ G, then G ∨ G, then G. Mark which premise each step consumes.
- **Remove or move.** Move the definitions of modus ponens and modus tollens into the margin as reference rules.
- **Revise.** Explain how False.elim discharges the branch with contradictory evidence for P.

### Page 19 · Upstream reasoning

- **Add.** Add a diagram following one witness x through P x, Q x ∨ R x and ¬Q x to R x.
- **Remove or move.** Move the takeaway about opposite signs back to the resolution lemma.
- **Revise.** Name the inner application f p before g and identify the final contradiction with ¬R as modus tollens.

### Page 20 · Odd plus odd

- **Add.** Show the algebraic line (2a + 1) + (2b + 1) = 2(a + b + 1) before running omega.
- **Remove or move.** Cut the second general description of the arithmetic tactic.
- **Revise.** Separate the existence proof from the numerical check. The second conjunct checks 42 = 2 × 21 independently.

### Page 21 · Parity cancellation

- **Add.** Show 2a ≤ 2b explicitly and deduce a ≤ b before forming b − a. Include the case n = 0.
- **Remove or move.** Move the warning about truncated subtraction to the first hint.
- **Revise.** Replace the final slogan with the equality 2(b − a) = 2b − 2a = n and identify where the order proof matters.

### Page 22 · Unique lower half

- **Add.** Draw adjacent half-open intervals [36,38) and [38,40). Mark both 37 and the transition at 38.
- **Remove or move.** Move general advice on existence and uniqueness alongside the corresponding two proof obligations.
- **Revise.** Connect division with remainder to the two inequalities via n = 2k + r, where r is 0 or 1.

### Page 23 · Boundary and order

- **Add.** Include an open-endpoint variant. If both endpoints are excluded, 2 belongs to neither adjacent interval.
- **Remove or move.** Move the takeaway above the first solution as a prompt to experiment.
- **Revise.** Align the monotonicity chain and annotate each bound with its source, especially the strict upper bound for m.

### Page 24 · Exactly one signal

- **Add.** Enumerate the two consistent Boolean patterns 010 and 101 to motivate equivalence of the endpoints.
- **Remove or move.** Remove the repeated explanation of the detector model after the definition of One.
- **Revise.** Distinguish the exploratory enumeration from the proof for arbitrary propositions. Mark the exclusion used in each direction.

### Page 25 · Closing the signal chain

- **Add.** Connect the impossible triangle to two-coloring on page 137. Show how reconstruct chooses the middle signal in both endpoint cases.
- **Remove or move.** Move the final summary after a displayed equivalence quantifying B.
- **Revise.** Replace the nested proof terms in the explanation with a table showing the source of each presence and exclusion proof.

### Page 26 · Sets and functions

- **Add.** Ask why the highlighted entry (1,3) lies at the intersection of its two shaded strips. Label the types Fin 3 and Fin 5.
- **Remove or move.** Keep full labels in the highlighted strips and simplify the other cells.
- **Revise.** Explain how changing the codomain from Prop to Nat turns a membership predicate into a numerical table.

### Page 27 · Mutual inclusion

- **Add.** Write x ∈ S, S ⊆ T and S ∈ power T next to their predicate translations. Include the empty set.
- **Remove or move.** Move the power-set definition after extensionality, immediately before its exercise.
- **Revise.** Separate the two equalities produced by propext and funext, first at a point and then for whole predicates.

### Page 28 · Ordering power sets

- **Add.** Work out the power sets of {0} and {0,1} as a model for the second question.
- **Remove or move.** Move the observation about type levels before the exercise to prevent confusing inclusion and membership.
- **Revise.** Display S ⊆ S as the input used to deduce S ⊆ T.

### Page 29 · Preimages and collisions

- **Add.** Draw two arrows from true and false to 0 and show explicitly that the singletons have empty intersection.
- **Remove or move.** Defer difference and union until an identity involving them is discussed.
- **Revise.** Expand both sides of preMeet at x. Contrast the shared argument f x with the two potentially different sources of 0.

### Page 30 · Image of an intersection

- **Add.** Give a prompt asking which variable may differ between the two witnesses. Identify the output y as fixed.
- **Remove or move.** Move the conclusion about merging witnesses below both proofs.
- **Revise.** Insert f x = y = f z before invoking injectivity and conclude equality of the sets by mutual inclusion on page 27.

### Page 31 · Left inverses

- **Add.** Draw the shift and its recovery map on the first few naturals. Mark the unreachable values 0, 1 and 2.
- **Remove or move.** Move the discussion of right inverses to the exercise that uses them.
- **Revise.** Clarify that the decoder is defined everywhere. Only the identity g(f(x)) = x evaluates it exclusively on the image.

### Page 32 · Two inverse laws

- **Add.** Display g(y) = g(f(r(y))) = r(y) with the right law above the first equality and the left law above the second.
- **Remove or move.** Move the observation about unused outputs to the shift diagram.
- **Revise.** Show two decoders that differ at zero and explain why neither can be a right inverse of the shift.

### Page 33 · Splitting finite sums

- **Add.** Write the sum using 0 ≤ i < n to avoid a misleading final index when n = 0. Split the five terms into 8 + 42.
- **Remove or move.** Move the induction reminder ahead of the recursive definition.
- **Revise.** Mark m as fixed and n as the length that changes, aligning the two occurrences of a(m+n).

### Page 34 · Building odd squares

- **Add.** Show the first four partial sums 0, 1, 4 and 9 and draw the five-cell border added to the four-cell square.
- **Remove or move.** Move the full geometric argument to page 66 if it is repeated there.
- **Revise.** Display (n+1)² = n² + 2n + 1 and connect each term to the recursive sum.

### Page 35 · Cantor’s diagonal

- **Add.** Draw a finite example with rows indexed by three elements. Mark the diagonal before complementing it to obtain the missing subset.
- **Remove or move.** Move the definition of countably infinite beside the next exercise.
- **Revise.** Expand the contradiction into two steps. The forward implication gives ¬P by self-application, then the reverse gives P.

### Page 36 · Singletons and evens

- **Add.** Introduce the even numbers as a subtype or as an explicit range predicate. Show where a proposed inverse m / 2 is valid.
- **Remove or move.** Move the diagonalization reminder to the previous theorem.
- **Revise.** Separate the three requirements for a bijection onto the evens, namely membership, injectivity and coverage of every even value.

### Page 37 · Matrix composition

- **Add.** Write an actual two-by-two product beside the structure fields, with the coefficient of x in the first component highlighted.
- **Remove or move.** Move the counting interpretation to a diagram of two-step moves.
- **Revise.** State whether a column indexes a source or a target when counting transitions. Preserve this convention in the graph chapter.

### Page 38 · Order and column tests

- **Add.** Put S, P, SP and PS beside their actions on the first basis column. Ask whether one test ever suffices in general.
- **Remove or move.** Remove the repeated reminder about order after both computations are visible.
- **Revise.** Explain why one column can detect a difference while equality requires recovering all four entries.

### Page 39 · Interleaved streams

- **Add.** Show positions 0 through 5 in a table with source, quotient and remainder. Extend one row to positions 18 and 19.
- **Remove or move.** Move the bijection claim into a two-part goal spanning this lesson and its exercises.
- **Revise.** Label the two extensionality steps as equality of pairs and equality of functions.

### Page 40 · Replaying a stream

- **Add.** Write n = 2(n / 2) + n % 2, then explicitly match the two remainder values to the two projections.
- **Remove or move.** Move the general engineering analogy into the opening question on page 39.
- **Revise.** Conclude with both inverse equations together and name separate as the actual inverse of weave.

### Page 41 · Algorithms overview

- **Add.** Label the initial candidate set [8,15], each probe and the survivors. Explain what true means before the first probe.
- **Remove or move.** Move the assertion that one induction settles both questions beside the capstone theorem.
- **Revise.** Distinguish the eight possible cut values from the width seven in Figure 3.

### Page 42 · Linear search

- **Add.** Add a trace column for the uninspected suffix in the successful search and show the final empty suffix on failure.
- **Remove or move.** Shorten the repeated list-notation glossary and link to page 4.
- **Revise.** Separate termination from correctness. Match scanSpec to searchSpec in the repository and explain the equivalent Boolean tests.

### Page 43 · Search in chunks

- **Add.** Check an empty first chunk and a key duplicated across chunks. In the latter case the disjunction remains true.
- **Remove or move.** Move the discussion of parallel execution to the cost model on page 46.
- **Revise.** State and briefly prove the concatenation membership lemma by induction before rewriting all three search results.

### Page 44 · Growth witnesses

- **Add.** Show the quantifier order with c and N chosen before n. Add a second valid pair, c = 9 and N = 12.
- **Remove or move.** Move the definition of Θ beside an example that proves both bounds.
- **Revise.** Emphasize that 24 is the earliest threshold for c = 8 specifically, and verify failure at 23.

### Page 45 · Adding costs

- **Add.** Compare the witness for a sum, a+b, with the product ab from composition. Use the same thresholds in both formulas.
- **Remove or move.** Move the warning about the conventional equals sign to the definition of O.
- **Revise.** Write the negated bound explicitly and mark where n = c+N+1 simultaneously defeats both proposed witnesses.

### Page 46 · Comparison counts

- **Add.** Pair each branch of cost with the same branch of scan. Include a row for the empty list and a row for immediate success.
- **Remove or move.** Move the definition of worst case ahead of the upper-bound lemma.
- **Revise.** Explain that each equality test costs one unit regardless of integer length. Avoid interpreting this as measured running time.

### Page 47 · Sharp worst case

- **Add.** Demonstrate the two extremal lists [k+1,k+1] and [k+1,k]. Both cost two despite different answers.
- **Remove or move.** Move the second example directly beside the false converse.
- **Revise.** Combine upper and tight into one maximum statement, with the empty list identified as the witness for n = 0.

### Page 48 · Binary-search budget

- **Add.** Prove each width estimate by writing d = r − l. The left width is floor(d/2) and the nonempty right branch has width d − floor(d/2) − 1.
- **Remove or move.** Move the example trace beside Figure 3.
- **Revise.** Show why both endpoints must remain general in the induction hypothesis.

### Page 49 · Too few probes

- **Add.** Draw a binary decision tree with four leaves and label five possible cuts. Explain why some cuts must share a leaf.
- **Remove or move.** Move the caveat on probe cost to the first definition of a round.
- **Revise.** Distinguish the exhibited failure of seek from the separate lower bound for any two-probe binary algorithm.

### Page 50 · Divisibility and clocks

- **Add.** Mark the starting time zero and the omitted interval between the last two ticks. Ask when the next coincidence occurs.
- **Remove or move.** Move the answer 17 from the opening question to the figure caption.
- **Revise.** Describe the chapter’s actual scope, including arithmetic schedules and a correctness example for reversible encodings.

### Page 51 · Divisibility witnesses

- **Add.** Display 14 × 18 + 5 × 30 = 402 = 6 × 67 and point to the multiplier as a certificate.
- **Remove or move.** Move the clock terminology into the second exercise where remainders enter.
- **Revise.** Label the repository’s combineOrders as the unit-coefficient case of the more general printed lemma combine.

### Page 52 · Zero divisor and turns

- **Add.** Distinguish the existence of a factorization 0 = 0k from calculating a quotient. Give two different witnesses for zero.
- **Remove or move.** Move the aside about library generality into a Lean note.
- **Revise.** Explain why the code ignores _hm even though a physical clock and the bound r < m require m positive.

### Page 53 · Little-endian words

- **Add.** Label the four bit positions with weights 1, 2, 4 and 8. Contrast the conventional numeral 1101 with the stored list.
- **Remove or move.** Move the decoder’s empty case into the recursive display.
- **Revise.** Derive the upper bound without subtraction by using v + 1 ≤ 2ᵏ, then show how the next bit changes it.

### Page 54 · Padding and low bits

- **Add.** Compare [true,false] with [false,true] to show that prepending and appending a zero have different effects.
- **Remove or move.** Move the observation about fixed-width uniqueness into a separate extension problem.
- **Revise.** Give the induction hint that the head bit is unchanged and only the doubled tail needs rewriting.

### Page 55 · GCD and Euclid’s step

- **Add.** Prove both directions of the common-divisor invariant for a = qb + r. Show why the smaller positive argument strictly decreases.
- **Remove or move.** Move primeTest to the start of page 56 to keep the gcd proof continuous.
- **Revise.** Distinguish the handwritten Euclidean argument from the imported divisibility theorem used in Lean.

### Page 56 · Primality and uniqueness

- **Add.** Show the test range as a divisor-remainder table, explicitly separating divisor zero from the positive candidates.
- **Remove or move.** Move the special case gcd(0,0) next to the hypotheses of uniqueness.
- **Revise.** Justify divisibility antisymmetry by mutual inequalities for positive values, with zero handled separately.

### Page 57 · Arrival times

- **Add.** Draw the repeating five-entry residue cycle 0, 6, 12, 3, 9. Mark the fourth step and its return at step nine.
- **Remove or move.** Move the distant-time example after the table so the reduction is visible.
- **Revise.** Explain why reducing 6x ≡ 9 modulo 15 by three changes the modulus to five.

### Page 58 · Impossible stops

- **Add.** Ask the reader to classify the five reachable stops before testing stop eight. Show 4, 9 and 14 as the first successful times for stop nine.
- **Remove or move.** Move the discussion of completeness into the second solution.
- **Revise.** Label extraction of q and substitution of 5q+4 as separate directions of the equivalence.

### Page 59 · Memory banks

- **Add.** Tabulate lanes zero through seven at stride three with base zero, then rotate the row for base 17.
- **Remove or move.** Move the hardware caveat to the figure caption beside the conflicting addresses.
- **Revise.** Retitle the theorem “Stride three” because its formal statement fixes three. Leave arbitrary odd strides as an extension.

### Page 60 · Collision periods

- **Add.** Draw the four pairs of lanes differing by four within the first eight at stride two.
- **Remove or move.** Cut the repeated explanation of base rotation once its diagram is available.
- **Revise.** Use integer differences or explicitly order the lane indices before subtracting. Natural subtraction can hide a nonzero negative difference.

### Page 61 · Round-trip correctness

- **Add.** Draw the domain, image and target, and check both possible inputs of the Boolean toggle in a tiny table.
- **Remove or move.** Replace the second full proof of left-inverse injectivity with a reference to page 31 and a direct specialization.
- **Revise.** State precisely that the theorem concerns recovery of inputs. Keep the scope note beside the definition.

### Page 62 · Layered conversions

- **Add.** Write the forward chain A → B → C and the corresponding reverse chain. Label each cancellation at the type where it applies.
- **Remove or move.** Move the unused-output exercise beside the image diagram.
- **Revise.** Clarify that the example cannot have any right inverse because no input reaches the specified pair (true,true).

### Page 63 · Clock synchronization

- **Add.** List the first clock’s times through 17 and their remainders modulo seven. Connect the observed hit to the algebraic proof.
- **Remove or move.** Move the reference to the general Chinese remainder theorem to a closing note.
- **Revise.** Verify explicitly that 5 × 3 = 15 = 2 × 7 + 1 before multiplying the congruence by three.

### Page 64 · Successive coincidences

- **Add.** Mark 17, 52 and 87 on a timeline with a bracket spanning each interval of length 35.
- **Remove or move.** Move the incompatible-clock example to an optional follow-up question with two fully stated congruences.
- **Revise.** Write t = 35a + 17 and u = 35b + 17. From t < u derive b ≥ a + 1.

### Page 65 · Induction overview

- **Add.** Number the two strips of four cells and the single corner. Ask how these nine cells relate to the fifth odd number.
- **Remove or move.** Move the numerical identity below the figure to give readers time to predict it.
- **Revise.** Connect earlier uses of induction on pages 33 and 42 to the coming comparison of recursion on numbers and trees.

### Page 66 · Growing squares

- **Add.** Show how odds n agrees with the previous total of odd terms by identifying its base value and recurrence.
- **Remove or move.** Separate the concentric example from the four successive L-shaped strips used to compute its area.
- **Revise.** Distinguish the verified area difference from the geometric assumption that the smaller square lies inside the larger one.

### Page 67 · Two borders

- **Add.** Draw the two successive increments 2n+1 and 2n+3 in different shades. Test the formula at n = 0.
- **Remove or move.** Move the generalization about arbitrary positive increments into a challenge with starting value specified.
- **Revise.** Explain that lower only proves a bound for odds. Give the inductive inequality odds(n+1) ≥ odds(n)+1.

### Page 68 · Strong induction

- **Add.** List witnesses (1,1), (3,0) and (0,2) for 8, 9 and 10. Identify the three residue classes they cover.
- **Remove or move.** Move the least-counterexample discussion alongside the descent exercise.
- **Revise.** Display 8 ≤ n−3 < n for n ≥ 11 so both requirements for applying the stronger hypothesis are visible.

### Page 69 · The first gap

- **Add.** Represent the possibilities for seven tokens by the cases of zero or one five-pack and rule each out by the remainder modulo three.
- **Remove or move.** Move the comment on three starting values beside page 68’s induction.
- **Revise.** Connect failure at seven to coverage from eight onward. State the minimum threshold as a corollary of both results.

### Page 70 · Structural induction

- **Add.** Draw the unequal fork and its reflection. Label the two smaller trees to indicate which induction hypothesis controls each one.
- **Remove or move.** Move the constructor explanation beside the formal type.
- **Revise.** Write tips(l)+tips(r) = forks(l)+forks(r)+2, then identify the one additional fork created by joining the children.

### Page 71 · Reflection twice

- **Add.** Provide two ordered trees with three tips each, one leaning left and the other right. Show that tip counts alone cannot recover the tree.
- **Remove or move.** Move the unary-node warning to the balance theorem.
- **Revise.** Track the two child positions across both reflections and show why the second proof uses both induction hypotheses without commutativity.

### Page 72 · Repeated squaring

- **Add.** Draw the return path from the empty list through the exponents 1, 2 and 5, with the corresponding values 3, 9 and 243.
- **Remove or move.** Move the binary decoding recap to a short cross-reference to page 53.
- **Revise.** Clarify that powerSpec proves numerical correctness. A claim about speed needs a multiplication count and a cost model.

### Page 73 · Products of powers

- **Add.** Show the bridge between decode here and value on page 53. Prove agreement by induction or reuse the earlier definition.
- **Remove or move.** Replace the nearly identical padding exercise with a request to derive it from that bridge.
- **Revise.** In the second answer display (xy)ⁿ = xⁿyⁿ and identify n as the common decoded exponent.

### Page 74 · A loop invariant

- **Add.** Add a column a+3n to the trace from (4,7) through (0,19) and compare it with the decreasing counter.
- **Remove or move.** Move the variant definition next to the termination check.
- **Revise.** Display the stronger induction hypothesis for every accumulator and mark a+3 as its argument at the recursive call.

### Page 75 · Restart and recovery

- **Add.** Illustrate restarting after two of four steps with the earlier accumulator seven. Recover the intermediate value 13.
- **Remove or move.** Move the advice on generalizing the accumulator beside the original induction proof.
- **Revise.** Explain why equal run lengths are essential by comparing run 1 0 and run 0 3, which both return three.

### Page 76 · A simple compiler

- **Add.** Trace the stack after each instruction for 2+(3+5), ending at [10]. Define the top of the stack as its list head.
- **Remove or move.** Move the explanation of none beside the code type. It denotes addition even with two operands available.
- **Revise.** Show the actual stack and continuation passed to each child’s induction hypothesis.

### Page 77 · Reordering operands

- **Add.** Exhibit two distinct streams of instructions that yield the same final stack. Keep a pre-existing value under the operands.
- **Remove or move.** Move the observation about an empty stack to the first solution as motivation for strengthening the theorem.
- **Revise.** Emphasize that the second result proves equality of executions in all suffix contexts, with commutativity supplying the key step.

### Page 78 · Counting overview

- **Add.** Label rows and columns starting at zero. Connect row five to the missing sixth row on the cover.
- **Remove or move.** Remove repeated triangular artwork unless one entry is interpreted in two distinct ways.
- **Revise.** Highlight C(5,2) = 10 and trace the split into six subsets excluding a fixed element and four including it.

### Page 79 · Product rule

- **Add.** Pair repeated fabric labels with distinct position numbers to show how duplicate-looking outputs can count separately.
- **Remove or move.** Move the sum rule to the discussion of unequal rows on the following page.
- **Revise.** Explain that grid takes cuts first but writes fabric first in each output pair. Show both rows before flattening them.

### Page 80 · Missing choices

- **Add.** Show a table with three rows of lengths two, one and zero. The total is three even though a single uniform row size is unavailable.
- **Remove or move.** Move the broader discussion of variable choices below this table.
- **Revise.** Use a one-pair example to demonstrate why exchanging inputs preserves length while changing the ordered pairs.

### Page 81 · An overloaded box

- **Add.** Work the induction through a concrete list such as [4,4,5,5,5]. The surplus stays positive when either initial four is removed.
- **Remove or move.** Move the jobs question ahead of the abstract inequality as motivation.
- **Revise.** Show the remaining sum exceeds (length−1)k explicitly and identify which witness the algorithm can return.

### Page 82 · The strict boundary

- **Add.** Place [3,3,3,3] beside [3,3,3,4]. One additional object forces an overload.
- **Remove or move.** Move the instruction to retain empty boxes beside the original model.
- **Revise.** Derive the capacity inequality by negating strict overflow and using total order on natural numbers. Specify why k = 0 also works.

### Page 83 · Ordered selections

- **Add.** State the auxiliary identity P(m,j+1)+jP(m,j) = mP(m,j) before using it. Explain how forbidden repeats supply the second term.
- **Remove or move.** Remove the unexplained reference to a second invariant introduced only on the next page.
- **Revise.** Separate the combinatorial bijection from Lean’s equality of recursively defined counts and include k > n.

### Page 84 · Ordering all candidates

- **Add.** Add a two-row boundary check for P(0,0)=1 and P(0,1)=0. Explain why the two base cases differ.
- **Remove or move.** Move the auxiliary identity from the takeaway to the proof on page 83.
- **Revise.** Show the reduction k+1 > n+1 implies k > n, keeping k general in the induction on n.

### Page 85 · Pascal prefixes

- **Add.** Shade entries zero through k+1 and both parent prefixes. Work the case rowPart(4,2) = 4+7 = 11.
- **Remove or move.** Move the polynomial motivation to a cross-reference to the binomial theorem on page 200.
- **Revise.** Explain how c relates to the earlier choose definition. Distinguish an inclusive last index from a length.

### Page 86 · Summing a row

- **Add.** Write rowPart(n+1,n+1) = rowPart(n,n)+rowPart(n,n+1) and underline the extra zero term.
- **Remove or move.** Move evaluation of a polynomial at one after the discrete proof and identify the additional expansion it assumes.
- **Revise.** Verify the cover’s row sum 64, then explain the independent binary-choice count.

### Page 87 · Stars and bars

- **Add.** Draw a distribution with an empty middle tray, for instance two stars followed by two bars and then three stars.
- **Remove or move.** Move repeated definitions of Pascal coefficients into a shared counting toolkit.
- **Revise.** Spell out that b counts separators and b+1 counts trays. Mark where each of the two smaller cases decreases.

### Page 88 · Positive allocations

- **Add.** List the six positive triples summing to five as permutations of (3,1,1) and (2,2,1).
- **Remove or move.** Move the notation warning about separators above the first question.
- **Revise.** Label reduced as checking ways 2 2 = 6. The bijection subtracting one from each occupancy is a separate argument requiring its own formal proof.

### Page 89 · Generating masks

- **Add.** Write the two prefix blocks at length two and mark which block contains any proposed mask.
- **Remove or move.** Move the remark about selecting a fixed size to the filtering exercise.
- **Revise.** Clarify that generated proves both membership directions. A proof that each word occurs exactly once also requires control of duplicates.

### Page 90 · Counting generated masks

- **Add.** Prove duplicate freedom by induction. Prefixing preserves distinctness and the two blocks have incompatible head bits.
- **Remove or move.** Move the general warning about duplicate counts before the filter calculation.
- **Revise.** Distinguish the length theorem and the four-bit computation from a general result on masks with k selected positions.

### Page 91 · Counting conflicts

- **Add.** Draw disjoint groups of six and four with three labels for the two internal counts and the 24 cross pairs.
- **Remove or move.** Move the optimization question to the next page once the pair identity is established.
- **Revise.** State the modeling assumption that every job belongs to just one machine and every within-machine pair contributes one conflict.

### Page 92 · Balancing loads

- **Add.** Compute the move (6,4) → (5,5), reducing conflicts from 21 to 20. Compare the neutral move (5,4) → (4,5).
- **Remove or move.** Move the second numerical example beside the strict hypothesis.
- **Revise.** State the exact reduction a−b and distinguish the single improving move proved here from a full optimality theorem.

### Page 93 · Finite probability

- **Add.** Ask students to find both 18/20 and 18/117 in the same table. Highlight the different denominators.
- **Remove or move.** Move the numerical posterior from the caption to page 98 to preserve the question.
- **Revise.** Use consistent population counts across the figure, lesson and companion, or clearly label a second experiment.

### Page 94 · Uniform sampling

- **Add.** Show the 36 ordered outcomes on a grid and shade the row and column containing six. Count the intersection once.
- **Remove or move.** Move the arithmetic identity about shares after the finite experiment is defined.
- **Revise.** Require 0 ≤ a ≤ t for the probability interpretation. The rational identity holds more generally than an event model.

### Page 95 · Disjoint events

- **Add.** Show that two disjoint event sets of sizes a and b have union size a+b before dividing by t.
- **Remove or move.** Remove any suggestion that disjointSum establishes disjointness. It adds rational fractions for arbitrary weights.
- **Revise.** Explain the positive denominator needed for probability and compare the one way to roll two with the six ways to roll seven.

### Page 96 · Conditioning

- **Add.** List the three faces surviving B and circle four and six. Compare two successes in three with three in six.
- **Remove or move.** Move the shorthand a, b and j next to the named events.
- **Revise.** Specify a fair six-sided die in the example itself. Explain why the formula for cond is interpreted only when b is positive.

### Page 97 · Complementary conditioning

- **Add.** Draw a two-by-two table with cells j, a−j, b−j and 1−a−b+j. Identify the cell needed for the first proof.
- **Remove or move.** Move the warning about conditioning on zero to the definition of cond.
- **Revise.** Show why positive a and b imply ab > 0, ruling out independence when the joint weight is zero.

### Page 98 · The optical sorter

- **Add.** Derive the denominator by adding the two disjoint groups of flagged objects. Show 18/2000 + 99/2000 = 117/2000.
- **Remove or move.** Remove an unexplained switch to a different operating rate in the short companion.
- **Revise.** Keep the exact answer 18/117 = 2/13. Separate bayes, an identity about rational marginals, from the specific calculation sorter.

### Page 99 · Changing the prior

- **Add.** Use a second table of 2,000 objects. With 200 marked, 180 true flags and 90 false flags give 180/270.
- **Remove or move.** Move the denominator reminder above the first solution as a hint.
- **Revise.** For equal rates simplify pr+(1−p)r to r. State p ∈ [0,1] for the probability model even though noNews is algebraic.

### Page 100 · Weighted expectations

- **Add.** List nonnegative weights summing to one as requirements for a probability law. Check them for the two-point example.
- **Remove or move.** Move the explanation of weighting ahead of the first formula for avg.
- **Revise.** State the stronger scope of linear on arbitrary weighted lists. Derive 3/4 × 1 + 1/4 × 9 = 3 separately for variance.

### Page 101 · Bernoulli variance

- **Add.** Write the expected squared deviation as (1−p)p²+p(1−p)² and factor it step by step.
- **Remove or move.** Move the earlier two-point example out of the takeaway in favor of a boundary check.
- **Revise.** Evaluate at p = 0, 1/2 and 1. Emphasize that the formal polynomial identity alone permits rational inputs outside the probability range.

### Page 102 · Two trials

- **Add.** Construct the four joint cells before collecting outcomes into S = 0, 1, 2. Require max(0,a+b−1) ≤ j ≤ min(a,b).
- **Remove or move.** Move these feasibility constraints from page 103 to the model definition.
- **Revise.** Distinguish the universal rational identity meanSum from the expectation of a pair of trials for feasible parameters.

### Page 103 · Covariance correction

- **Add.** Compare opposite, independent and identical fair bits. Their sums have mean one but variances zero, one half and one.
- **Remove or move.** Move the marginal feasibility reminder to the preceding page, retaining a backward link.
- **Revise.** Explain why XY is the indicator of joint success. This gives covariance j−ab and accounts for both cross terms.

### Page 104 · Advanced counting overview

- **Add.** Mark the first tile of each row and bracket the resulting groups of three and two. Ask for the count at length five.
- **Remove or move.** Move the answer to the length-four counting problem below the drawing.
- **Revise.** Connect deletion of the marked tile to the recurrence and the later generating-function equation on page 117.

### Page 105 · Tiling generator

- **Add.** Give an inverse to prefixing by removing the first tile. Show why the two prefix blocks are disjoint and cover all valid tilings.
- **Remove or move.** Move the length-four list beside Figure 8.
- **Revise.** Label size as an equality between list length and recurrence count. Completeness and duplicate freedom require additional arguments.

### Page 106 · Positive tiling counts

- **Add.** Display the counts 1, 1, 2, 3, 5. Highlight the initial tie that prevents strict growth from the very first term.
- **Remove or move.** Move the empty tiling explanation into the generator definition.
- **Revise.** Show that the positive difference between count(n+2) and count(n+1) is count(n), citing the first solution.

### Page 107 · Recurrence uniqueness

- **Add.** Derive r²−5r+6 = (r−2)(r−3) over integers as a way to guess the two geometric sequences.
- **Remove or move.** Move the guess outside the natural-number proof to avoid truncated subtraction.
- **Revise.** Explain why agreement at n and n+1 permits cancellation of the same term 6a(n) at the next step.

### Page 108 · Initial data

- **Add.** Compare the pairs (2,5), (1,2), (1,3) and (1,0) in a table of existence and uniqueness examples.
- **Remove or move.** Move the impossible initial pair into an explicit third check.
- **Revise.** Verify the model’s first two values before invoking uniqueness, and identify 2ⁿ and 3ⁿ as the two witnesses of ambiguity.

### Page 109 · Merging equal halves

- **Add.** Explain why merging two lists totaling n elements costs at most n−1 comparisons. At least one element remains when one list empties.
- **Remove or move.** Move the height-four totals into a level diagram with group counts.
- **Revise.** State that exactBudget solves the budget recurrence. No implementation or simultaneous worst-case attainment is certified by that equality.

### Page 110 · Two-sided growth

- **Add.** Set n = 2ʰ and rewrite the inequalities as n log₂(n)/2 ≤ budget(h) ≤ n log₂(n) for h ≥ 2.
- **Remove or move.** Move the base-two logarithm explanation before translating the bounds.
- **Revise.** Keep the power-of-two domain visible and test h = 2. Arbitrary lengths need a recurrence for unequal halves.

### Page 111 · Geometric series

- **Add.** Print the first coefficients 1, −2, 4, −8 and their shifted multiples so the cancellation can be read vertically.
- **Remove or move.** Move any analytic convergence discussion to a separate note.
- **Revise.** Identify factor as multiplication by a fixed linear polynomial through its coefficient rule. Treat index zero separately before using a predecessor.

### Page 112 · Recovering coefficients

- **Add.** Write s₀ = a₀ and sₙ₊₁ − sₙ = aₙ₊₁. Show the analogous recurrence for the unknown inverse coefficients.
- **Remove or move.** Move the observation about the constant coefficient beside the base case.
- **Revise.** Spell out how equality of functions gives an equality at each index, from which induction proves uniqueness.

### Page 113 · Counting overlaps

- **Add.** Tag both occurrences of 2 by position and tabulate the two tests and their intersection for all five entries.
- **Remove or move.** Move the duplicate warning before applying set terminology.
- **Revise.** Display the subtraction-free equality 3 + 2 = 2 + 3 and connect each number to one side of unionCount.

### Page 114 · Three tests

- **Add.** Compute both sides in the all-true row as four, with three pair contributions. Show why the triple term is needed.
- **Remove or move.** Move the summation claim into a distinct extension with an induction on the list.
- **Revise.** Label triple as a pointwise identity for three Booleans. State the list-level conclusion separately.

### Page 115 · Maintenance days

- **Add.** Draw days 1 to 15 and mark the first collision. The free dates are 1, 2, 4, 7, 8, 11, 13 and 14.
- **Remove or move.** Move the example ahead of the recursive definitions to motivate the correction.
- **Revise.** Explain why simultaneous divisibility by three and five means divisibility by fifteen for these particular periods.

### Page 116 · Floor counts

- **Add.** Show that the floor quotient increases by one exactly when the new day is a multiple of the divisor. Include day zero.
- **Remove or move.** Move the periods four and six into a short check of the least-common-multiple rule.
- **Revise.** State both the additive identity from formula and the isolated expression for freeDays with parentheses protecting natural subtraction.

### Page 117 · Tiling series

- **Add.** Connect t n over the integers to count n over the naturals by induction on the identical initial values and recurrence.
- **Remove or move.** Move the coefficient list beside the recurrence for quick comparison.
- **Revise.** Show the three cases for the product coefficients at degrees zero, one and n+2. Explain how op implements that special product.

### Page 118 · A cut through the strip

- **Add.** Draw a cut after m+1 cells. Either the cut lies between tiles or one domino straddles it, leaving m and n cells.
- **Remove or move.** Move the alternative recurrence proof after the diagram.
- **Revise.** Explain which argument Lean checks and mark the two base cases n = 0 and n = 1 for the recurrence proof.

### Page 119 · Relations overview

- **Add.** Distinguish the original arrows a → b and b → c from the inferred pair (a,c) using a dashed line.
- **Remove or move.** Remove reliance on orange alone to identify an inferred relation.
- **Revise.** Explain that composition adds the displayed reachable pair, while reflexive closure also adds a loop at every vertex.

### Page 120 · Activity and symmetry

- **Add.** Draw one connected pair and an isolated point. Add the loops forced on the connected pair by symmetry and transitivity.
- **Remove or move.** Move the Nearby example below a reminder that it tests only symmetry.
- **Revise.** Define activity with its witness before proving the implication. Explain how x itself witnesses activity in the converse.

### Page 121 · Broken transitivity

- **Add.** Plot 0, 1 and 2 at unit intervals. Show that each neighboring pair qualifies although the endpoints do not.
- **Remove or move.** Move the global-reflexivity warning beside the isolated example.
- **Revise.** Evaluate the support of the relation consisting solely of (1,1). Its lack of a loop at zero leaves the support theorem intact.

### Page 122 · Joining tables

- **Add.** Show two rows (false,true,false) and (true,true,true), their two projections and the extra combinations produced by joining.
- **Remove or move.** Move the general n-column terminology after this three-column example.
- **Revise.** Name the functional dependency course → room and indicate exactly which two witnesses it forces to agree.

### Page 123 · A fabricated row

- **Add.** Mark the two false combinations in the reconstructed Boolean table. Test each against equality of student and room.
- **Remove or move.** Move the duplicate-row caveat beside the set-of-rows model.
- **Revise.** In the second proof point out why equality of the first coordinates permits substitution into the row supplying the correct room.

### Page 124 · Composition and transpose

- **Add.** Draw 6 → 7 → 8 and then reverse both arrows. The same midpoint certifies the transposed relation.
- **Remove or move.** Move the finite matrix analogy into a note before the infinite natural-number example.
- **Revise.** Explain that Then uses an existential over any type. A finite Boolean matrix product additionally requires a finite index set and tests.

### Page 125 · Associativity of composition

- **Add.** Write a chain x R u, u S v, v T z. Reuse u and v under the two different nestings of existential witnesses.
- **Remove or move.** Move the row convention to page 124 before multiplication is introduced.
- **Revise.** Contrast this convention with page 37’s column action and display the witness x+1 for the square of Tick.

### Page 126 · Reachability closure

- **Add.** Draw the zero-step constructor and a trip extended at its final vertex. Annotate the induction step with inclusion and transitivity.
- **Remove or move.** Move the single-edge embedding before the minimality theorem.
- **Revise.** Reserve the name “least reflexive transitive relation” until the construction’s own transitivity has been proved on the following page.

### Page 127 · Concatenating trips

- **Add.** Explain why induction follows the second trip when the constructor appends an edge. Show the zero-length case returning the first trip.
- **Remove or move.** Move the preserved-condition advice before the impossibility exercise as a hint.
- **Revise.** Identify ≤ as the containing relation. State that noDrop uses the full strict-order edge relation, then derive the subset case.

### Page 128 · Overlapping classes

- **Add.** Draw two candidate classes with common witness w. Trace x R w, w R y and the resulting bridge x R y.
- **Remove or move.** Move the clock calculation beside a short list of equivalent hours.
- **Revise.** In the converse identify x as a shared witness by reflexivity and equality of membership predicates.

### Page 129 · Coarser labels

- **Add.** Give a strict example. Labels modulo four distinguish 1 and 3, but reducing both labels modulo two identifies them.
- **Remove or move.** Move the note about unused labels to the definition of a class.
- **Revise.** Connect the three laws to equality’s reflexivity, symmetry and transitivity. Explain why coarsen gives only the forward implication.

### Page 130 · Ordering requests

- **Add.** Plot (6,4), (2,9) and (6,9) in a labeled processor-memory plane. Shade each request’s feasible region.
- **Remove or move.** Move the interpretation of a machine running either job to the example itself.
- **Revise.** Define an upper bound and a least upper bound before naming the coordinatewise maximum a join.

### Page 131 · Testing the join

- **Add.** Compare machine (6,9), sufficient for either job, with (8,13), needed for both under additive resource accounting.
- **Remove or move.** Move the operational scheduling caveat above the first problem.
- **Revise.** Derive both upper-bound inequalities by applying test to the join itself. Show how the converse proves minimality for arbitrary machines.

### Page 132 · Mutual reachability

- **Add.** Draw two clusters with an arrow between them. Trace u → x → y → v and the reverse representative substitution.
- **Remove or move.** Move the example about floors after defining the relation by integer division.
- **Revise.** Point out that stable only requires transitivity. Reflexivity is needed later for class membership.

### Page 133 · Order on components

- **Add.** Define the carrier as the realized tickets and spell out the comparison induced by R. Use stable to justify representative independence.
- **Remove or move.** Move the general warning about distinct vertices into the antisymmetry solution.
- **Revise.** State the exact scope of equalTickets. A complete partial-order construction also needs well-definedness, reflexivity and transitivity on tickets.

### Page 134 · Graphs overview

- **Add.** Give the vertices distinct letter names alongside the degree labels. Ask students to pair the ten endpoint incidences into five edges.
- **Remove or move.** Move the total degree sum from the caption to a calculation beneath the figure.
- **Revise.** Identify the drawing as a simple undirected graph and flag the later switch to lists permitting repeated edges.

### Page 135 · From reports to edges

- **Add.** Draw the directed report 7 → 8 and the two self-reports, then draw the single undirected edge retained by Near.
- **Remove or move.** Move the definition of a loop before the simplicity condition.
- **Revise.** Explain that a relation records whether an edge exists. Irreflexivity and symmetry suffice here because edge multiplicities have no representation.

### Page 136 · Minimal graph

- **Add.** Show the two branches of the proof for a report in each direction. Highlight the application of symmetry of E in the reversed branch.
- **Remove or move.** Move the two-way communication alternative into a worked comparison with stations seven and eight.
- **Revise.** Describe minimality as inclusion of edge sets, with the same vertex domain fixed throughout.

### Page 137 · Two-step walks

- **Add.** Color terminals 0, 1, 2 on one side and 3, 4, 5 on the other. Trace a path from 1 through 5 to 2.
- **Remove or move.** Move the definition of degree to Figure 10.
- **Revise.** State that Across includes every crossing pair, whereas a split alone only requires existing edges to cross.

### Page 138 · Triangle obstruction

- **Add.** Draw a pentagon and alternate colors until the last edge fails. This gives a triangle-free obstruction to the converse.
- **Remove or move.** Move the five-cycle comment out of the takeaway and into this explicit counterexample.
- **Revise.** In the deletion proof clarify that the same color function is reused on the same vertices and only the edge predicate shrinks.

### Page 139 · Relabeling a graph

- **Add.** Place two Boolean adjacency matrices side by side. Swap rows and columns simultaneously and check the two diagonal zeros.
- **Remove or move.** Move the four-entry verification before the Lean expression so the case split has a visible purpose.
- **Revise.** Label backward as a theorem about binary relations. It applies to the directed example as well as symmetric graphs.

### Page 140 · Isomorphism composition

- **Add.** Draw the chain U → V → W with reverse maps. Write g(q(p(f(x)))) = x and give the other composite as a check.
- **Remove or move.** Move the advice on searching for candidates below the proof.
- **Revise.** Identify the loop equivalence as adjacency preservation specialized to x twice. Explain how each direction transports absence.

### Page 141 · Closed sets and walks

- **Add.** Draw the two disjoint parity chains of Rail and highlight 1 → 3 → 5. Show which parity is preserved at each step.
- **Remove or move.** Move the definition of connectedness beside the interpretation for undirected graphs.
- **Revise.** Contrast Walk, built by adding an initial edge, with Trip on page 126, built by extending the final vertex.

### Page 142 · Constructing a cut

- **Add.** Instantiate the general obstruction with odd stations and test both directions of a distance-two edge.
- **Remove or move.** Move the computational caveat after the explicit proof of closure.
- **Revise.** Write S(u) = ¬Walk E u y. If a successor reached y, attaching the edge would let its predecessor reach y too.

### Page 143 · Euler and Hamilton tests

- **Add.** List the four consecutive directed edges of 0,1,0,2,0 beside the five vertices. Identify both separate permutation checks.
- **Remove or move.** Move the definitions of permutation and edge validity next to their first use.
- **Revise.** Distinguish a closed Euler trail from the Hamilton path test. A repeated starting vertex requires a separate cycle convention.

### Page 144 · Incompatible coverage

- **Add.** Show the short path’s two arrows in the edge list. Highlight exactly which arrows remain unused.
- **Remove or move.** Move the Hamilton-cycle convention to the preceding definitions.
- **Revise.** Write the conflicting length constraints explicitly. The edge permutation forces four later vertices, whereas the vertex permutation requires only two.

### Page 145 · Route potentials

- **Add.** Draw the triangle of directed roads with costs 9, 3 and 4. Put the candidate potential next to each vertex.
- **Remove or move.** Move the reminder about repeated vertices beside the induction on routes.
- **Revise.** Use one notation consistently for p and d. Derive the bound by composing two successive edge inequalities before passing to arbitrary walks.

### Page 146 · Certifying optimality

- **Add.** Show the three edge checks 3 ≤ 0+3, 7 ≤ 3+4 and 7 ≤ 0+9. Mark the slack on the direct edge.
- **Remove or move.** Move the warning that all edges must be checked above the first solution.
- **Revise.** Combine a route attaining seven and a bound applying to every route in two explicitly named parts of optimum.

### Page 147 · Euler’s counting invariant

- **Add.** Illustrate point, leaf and split with triples (1,0,1), (2,1,1) and the eventual triangle (3,3,2). Include the exterior face.
- **Remove or move.** Move the scope warning from the next exercise to the theorem heading.
- **Revise.** Name the result as an invariant of inductively generated triples. Connecting arbitrary plane embeddings to these constructors requires another proof.

### Page 148 · Face bounds

- **Add.** Calculate the forced face counts. The first pair gives seven faces and 21 > 20. The second gives five faces and 20 > 18.
- **Remove or move.** Move the lone-edge exception beside the face-length assumption.
- **Revise.** Explain why these are conditional arithmetic obstructions. Supply a separate geometric justification before applying them to specific graphs.

### Page 149 · A coloring lower bound

- **Add.** Draw jobs 0, 1 and 2 as a triangle and indicate which distance justifies each edge.
- **Remove or move.** Move the general definition of chromatic number after the two- and three-slot bounds.
- **Revise.** Explicitly reuse the bipartition obstruction on page 138. Explain why a coloring on infinitely many jobs restricts to these three.

### Page 150 · A repeating coloring

- **Add.** List the colors of jobs zero through eight. Show that any two jobs separated by one or two steps have different residues.
- **Remove or move.** Move the injective-renaming question after the conclusion of the scheduling problem.
- **Revise.** Combine noTwo with the Fin 3 construction. Demonstrate why merging two colors can destroy properness using the triangle.

### Page 151 · Endpoint counts

- **Add.** Expand the example to the list [0,0,0,1,0,1]. Count four zeros, two ones and no twos directly before introducing total.
- **Remove or move.** Move the shift from simple graphs to multigraphs into a visible conventions box.
- **Revise.** State why bump adds the roster multiplicity of x, which can differ from one before validity is imposed.

### Page 152 · The handshake identity

- **Add.** Write 3+3+3+2+2 = 13 and show that twice any edge count is even. Give a valid roster with a duplicate isolated vertex.
- **Remove or move.** Move the exact roster restriction before invoking the lemma.
- **Revise.** Derive the two increments for a loop using bump twice. Each occurrence contributes one even though its endpoints coincide.

### Page 153 · Trees overview

- **Add.** List all eight length-three strings under their prefixes 0, 10 and 11. Label each group by its size.
- **Remove or move.** Move the claim about a unique path beside the connected, acyclic definition.
- **Revise.** Use separate visual styles for individual edge bits and whole leaf words so the label 10 is unambiguously a path.

### Page 154 · Unary and binary nodes

- **Add.** Draw the example fork with one unary link. Mark leaves, links and forks with a different symbol for each.
- **Remove or move.** Move the abstract graph definition into a bridge explaining the chosen recursive representation.
- **Revise.** State that the equality involves forks alone. A unary node counts as internal but adds no leaf, unlike the full trees on page 70.

### Page 155 · Edges and vertices

- **Add.** Display edges+1 = 2 forks+links+1 = tips+forks+links. Color the substitution supplied by the preceding excess theorem.
- **Remove or move.** Move the chain example beside the unary constructor.
- **Revise.** Specify the class of rooted trees covered by treeCount. A proof for all finite graph trees would need another representation or reduction.

### Page 156 · Binary interviews

- **Add.** Draw the asymmetric three-answer tree. Label its leaf depths 1, 2, 2 and its maximum depth two.
- **Remove or move.** Move the sentence about capacity as a bound to a caption under the example.
- **Revise.** Explain that answers counts terminal leaves. Distinguishing actual cases also needs an assignment giving different cases distinct terminal outcomes.

### Page 157 · Sharp interview capacity

- **Add.** Use 2⁴ = 16 < 20 ≤ 32 = 2⁵ to locate the first possible depth, then draw a small complete tree.
- **Remove or move.** Move the caveat on restricted questions to the problem statement.
- **Revise.** Separate existence of a tree with 32 leaves from existence of permitted tests distinguishing twenty specific cases.

### Page 158 · Traversal orders

- **Add.** Draw the labeled tree once and number the visits for pre-, in- and postorder. Show the mirrored preorder [4,9,1].
- **Remove or move.** Move the list-reversal lemma before the induction calculation.
- **Revise.** Explain why reversing a concatenation exchanges child blocks as well as reversing each block, matching the recursive mirror operation.

### Page 159 · Reversing inorder

- **Add.** Use the example to check that [1,4,9] becomes [9,4,1]. Add a repeated-label case with visibly different branch shapes.
- **Remove or move.** Move any repeated explanation of the mirror base case to the first solution.
- **Revise.** Point out that equality of traversals alone cannot establish shape recovery. The structural induction proves the stronger tree equality directly.

### Page 160 · Falling ranks

- **Add.** Draw the parent chain 3 → 2 → 1 → 0. Put the rank above each vertex and verify adjacency separately.
- **Remove or move.** Move the spanning-tree terminology after the conditions needed for that interpretation.
- **Revise.** State that reaches proves eventual arrival at the root for a parent function. Adjacency, edge selection and graph acyclicity need explicit links.

### Page 161 · Excluding parent cycles

- **Add.** Extend the two-cycle contradiction to a finite directed cycle by chaining strictly decreasing ranks back to the start.
- **Remove or move.** Move the note about adjacency alongside the predecessor example.
- **Revise.** Separate directed cycles from undirected acyclicity. For a finite roster, use connectivity and exactly one distinct selected edge per nonroot to finish the graph argument.

### Page 162 · Three-station optimum

- **Add.** Draw the three possible trees and list the costs for 5, 2 and 8 as 10, 13 and 7 by omitted edge.
- **Remove or move.** Move the general minimum-spanning-tree definition into the figure caption.
- **Revise.** Show how comparing a+b with b+c and a+c yields each inequality. Keep criterion explicitly scoped to a triangle.

### Page 163 · Ties and uniqueness

- **Add.** Show costs 14, 10 and 10 for the three omissions when the edge costs are 3, 7, 7.
- **Remove or move.** Move the reminder about general graph exchanges below the triangle-specific proof.
- **Revise.** Use strict inequalities to eliminate both competing omissions. Clarify that uniqueness concerns the chosen tree, as several trees can share a minimum value.

### Page 164 · Code-tree capacity

- **Add.** Mark the complete groups 000–011, 100–101 and 110–111 on Figure 11. Trace each leaf’s contribution to the three-bit budget.
- **Remove or move.** Move the prefix explanation before the first count.
- **Revise.** Limit kraft to the full binary trees generated by word and branch. Arbitrary prefix-free codes can leave unused capacity.

### Page 165 · Insufficient bit budgets

- **Add.** Draw a cut after one bit. Only word 0 has ended, leaving one of the two bit positions counted as occupied.
- **Remove or move.** Move the fractional equality into a corollary that assumes a budget at least the tree height.
- **Revise.** Distinguish the unconditional inequality upper from the exact equality. Explain the zero-budget branch case before induction.

### Page 166 · Boolean algebra overview

- **Add.** Place the equation x+y = low+2 carry above Figure 12. Ask which column requires a natural number rather than a single bit.
- **Remove or move.** Move the answer about the carry to the first worked row.
- **Revise.** Label the inputs and two outputs as bits and the last column as the decimal interpretation of their sum.

### Page 167 · Truth tables

- **Add.** Display the four outputs of agree as 1, 0, 0, 1 beside the corresponding equality tests.
- **Remove or move.** Move the reminder about input ordering into the table heading.
- **Revise.** Explain why the proof uses function extensionality twice, once for each argument, before splitting into the four possible input pairs.

### Page 168 · Unary functions

- **Add.** Tabulate output pairs 00, 01, 10 and 11 with their constant, identity or negation formulas.
- **Remove or move.** Move the count of sixteen binary functions after deriving the count of four unary functions.
- **Revise.** Explain how a pair of outputs determines a function by extensionality. Count functions separately from the rows in a single table.

### Page 169 · Shannon expansion

- **Add.** Draw a selector with its two branches labeled F false z and F true z. For XOR substitute y and its negation.
- **Remove or move.** Move the minterm definition to the exercise where all four rows are built.
- **Revise.** Clarify that the selector is a bit while z may belong to any type. Show each selector value separately.

### Page 170 · Minterms and redundancy

- **Add.** At input 10 cross out three incompatible minterms and display the surviving value f true false.
- **Remove or move.** Move the claim about saved decision nodes into an implementation note with an explicit sharing assumption.
- **Revise.** Distinguish equality of restrictions as functions from agreement at one parameter value. The latter cannot justify eliminating the selector.

### Page 171 · NAND constructions

- **Add.** Draw the four gates computing low. Identify the shared first gate and trace its two outgoing wires for input 11.
- **Remove or move.** Move the arithmetic interpretation of the low bit to the half-adder proof.
- **Revise.** Describe basis as three gate identities. General functional completeness needs an argument extending normal forms to arbitrary finite arity.

### Page 172 · Half-adder value

- **Add.** Attach the gate labels low and carry to Figure 12. Check the row 11 by writing 1+1 = 0+2×1.
- **Remove or move.** Move the gate-count note beside the circuit diagram, where sharing can be seen.
- **Revise.** Explain that lowXor determines only the low output, whereas half establishes the exact sum including carry.

### Page 173 · Consensus and merging

- **Add.** Set y and z true and split on x to see why the term y ∧ z is already covered. Draw the two covered blocks.
- **Remove or move.** Move the general statement about dropping literals beside a concrete pair of adjacent rows.
- **Revise.** Distinguish the consensus identity from the separate simplification that joins complementary z cases.

### Page 174 · Essential inputs

- **Add.** Put rows 010 and 110 side by side. They keep y and z fixed while changing slim from false to true.
- **Remove or move.** Move the discussion of cost models after the two counterexamples.
- **Revise.** State exactly what needFirst and needsX rule out. Establishing a minimum gate count would require lower bounds for the chosen gate basis.

### Page 175 · Ripple carry

- **Add.** Draw both stages of 3+1, with incoming carry zero and outgoing carries one. Mark the final carry’s weight four.
- **Remove or move.** Move the full-word promise to the exercise on page 176.
- **Revise.** Clarify that stage proves one-bit arithmetic and overflowExample returns the natural number four, retaining the final carry.

### Page 176 · Word-length induction

- **Add.** Write the recursive invariant with arbitrary carry. At the empty word check that the remaining value is the incoming carry.
- **Remove or move.** Move the explanation of generalizing c before the induction as a hint.
- **Revise.** Correct “one fixed pair” to “every paired word” in the second exercise. Use correct at true and false to derive oneMore.

### Page 177 · Machine models overview

- **Add.** Insert a row for the previous input, beginning at zero, above the output row. Mark the two transitions that emit one.
- **Remove or move.** Move the explanation of the third output after the reader predicts it.
- **Revise.** Label the diagram a transducer and contrast its stream of outputs with a recognizer’s single final acceptance test.

### Page 178 · Balanced words

- **Add.** Display the grammar with the empty, wrap and join rules. Draw the nested derivation from ε to () to (()).
- **Remove or move.** Move the encoding convention for opening and closing parentheses next to the first Boolean list.
- **Revise.** Explain why even length is only a necessary test. A complete characterization would control prefix balance as well.

### Page 179 · Grammar exercises

- **Add.** Draw the two child derivations producing ()() and compare their join with a second wrap producing (()).
- **Remove or move.** Move the advice on induction over derivations beside the preceding lemma.
- **Revise.** Contrast the rejected odd-length word with an even-length word beginning with a closing parenthesis. Explain why evenSize alone cannot reject the second.

### Page 180 · Remembering a bit

- **Add.** Trace both encoding and decoding in a table for 0110, showing the previous state used to reconstruct each symbol.
- **Remove or move.** Move the example back beside Figure 13 as a worked annotation.
- **Revise.** Identify the common initial state as part of the hypothesis of roundTrip. Length preservation in the short companion is a separate weaker property.

### Page 181 · Ambiguous starts

- **Add.** Place the two one-symbol runs side by side. Both emit false although their initial states and inputs differ.
- **Remove or move.** Move the shared-state requirement into the problem’s opening line.
- **Revise.** Show how equality of output lengths follows independently of the decoding law. Recoverability depends on carrying the initial bit as additional information.

### Page 182 · Running a recognizer

- **Add.** Trace 1011 as two chunks, 10 and 11. Starting at false, the intermediate state is true and the suffix leaves it true.
- **Remove or move.** Move the finite-state requirement beside the definition of automaton.
- **Revise.** Specify that splitRun holds for any state type because it is a fold identity. Distinguish the final state from the acceptance predicate.

### Page 183 · Indistinguishable futures

- **Add.** Give two prefixes that end at the same parity state and append a common suffix. Then show prefixes distinguished by an empty suffix.
- **Remove or move.** Move the contrapositive into a named bridge to page 188.
- **Revise.** Use splitRun to display both final states as the same suffix computation started from equal states.

### Page 184 · Product machines

- **Add.** Trace the state pairs for 1101 from (false,false) through (true,true), (false,true), (false,false) and (true,true).
- **Remove or move.** Move the claim of acceptance after defining the two final predicates.
- **Revise.** Identify the pair-state identity as the reusable theorem. A particular final pair alone does not determine the language accepted.

### Page 185 · Intersection and union

- **Add.** Add a four-row table for the final predicates P and T, highlighting the rows where the two acceptance rules differ.
- **Remove or move.** Move the state-count observation into the construction of the product.
- **Revise.** Expand the local binding p in both theorem statements when exporting them. Preserve the conjunction or disjunction following the binding.

### Page 186 · Tape locality

- **Add.** Draw a three-cell window at −1, 0 and 1 before and after the write. Mark the old write position and the new head separately.
- **Remove or move.** Move the general control-state discussion to a scope note.
- **Revise.** Describe Config as a tape and a head. The tick model takes a supplied bit and direction and omits the finite controller.

### Page 187 · Two tape steps

- **Add.** Trace writes a at h and b at h+1, ending with the head back at h. Distinguish the two cells visually.
- **Remove or move.** Move the warning about termination after this finite execution.
- **Revise.** State that returning the head restores only its coordinate. A configuration with changed symbols can differ from the original despite head equality.

### Page 188 · Counting with finite memory

- **Add.** Construct the two words 00001111 and 0000001111. Highlight their identical suffix and count the two unmatched zeros.
- **Remove or move.** Move the general impossibility claim after the collision proof.
- **Revise.** Distinguish the target language of all equal-count words from the special block words used as test cases. The theorem here concerns those blocks.

### Page 189 · Distinct prefix states

- **Add.** Write the suffix of i ones after prefixes of i and j zeros. Use the common future to force i = j.
- **Remove or move.** Move the explanation that the suffix depends on the pair ahead of the proof.
- **Revise.** Label finiteQ as an explicit collision hypothesis. Link to page 205 for its discharge on Fin n and page 209 for the quantitative result.

### Page 190 · Toolkit guide

- **Add.** Add links from each appendix to a place where its result is used, including cancellation, binary search and interpretation of bit streams.
- **Remove or move.** Move the numerical answer for 13 below the labeled interval.
- **Revise.** Mark 8 as included and 16 as excluded. Explain why the zero input falls outside the logarithm convention.

### Page 191 · Cancellation by order

- **Add.** List comparability of distinct points, irreflexivity and preservation of strict comparisons as three separate proof inputs.
- **Remove or move.** Move the reference to real arithmetic below the abstract result.
- **Revise.** Show exactly how equal images turn each possible strict comparison into self-comparison. Transitivity of the relation is unnecessary for this argument.

### Page 192 · Offset and truncation

- **Add.** Compare addition of two and subtraction of two on inputs zero through three, highlighting the collision between zero and one.
- **Remove or move.** Move the remark about real completeness out of the arithmetic example.
- **Revise.** Name the failed hypothesis of cancel for truncated subtraction. The map fails to preserve 0 < 1 since both outputs are zero.

### Page 193 · Floor logarithms

- **Add.** Show the intervals [512,1024) and [1024,2048) beside the binary forms of 1023 and 1024.
- **Remove or move.** Move the convention on indexing binary positions next to the example.
- **Revise.** Explain the positive-input restriction by testing zero against the lower bound. Identify the library inequalities used in establishing interval.

### Page 194 · Doubling and bit width

- **Add.** Work a threshold example with width four. Fifteen fits and sixteen requires five bits. Include the impossibility of fitting a positive number in zero bits.
- **Remove or move.** Move the upper-limit observation beside the width question.
- **Revise.** Multiply both interval inequalities by two and explicitly increment both exponents before invoking uniqueness.

### Page 195 · Register recursion

- **Add.** Display a loop beside the recursive equations. Trace the register from three through seven, fourteen and twenty-nine.
- **Remove or move.** Replace the palindromic word as the sole test with an additional asymmetric word, such as 110.
- **Revise.** State that the register consumes the most significant bit first and contrast the low-bit-first decoder on page 53.

### Page 196 · Concatenating numerals

- **Add.** Evaluate prefix 11 followed by suffix 01. The formula gives 4 × 3 + 1 = 13, with both suffix positions affecting the shift.
- **Remove or move.** Move the compiler comparison after the derivation.
- **Revise.** Show where resume changes the seed and affine supplies the multiplier. Explain why the suffix length determines the power of two.

### Page 197 · Further proofs guide

- **Add.** Add prerequisite links for each extension, particularly the state collision lemma feeding E.6 and the three bit conventions feeding E.5.
- **Remove or move.** Remove the unexplained numbering gap after Appendix C or label E explicitly as extensions.
- **Revise.** State in the caption that inputs 1 and 3 share output 2. Add dashed arrows for a monochrome copy.

### Page 198 · Prime divisor lemma

- **Add.** Show that a nontrivial divisor d of n satisfies 2 ≤ d < n before applying strong induction. Explain divisibility transitivity at the final step.
- **Remove or move.** Move the factorial construction to the example and following exercise.
- **Revise.** Distinguish existence of a prime divisor from primality of the whole number. The displayed equality 721 = 7 × 103 certifies compositeness.

### Page 199 · Infinitely many primes

- **Add.** Display the contradiction p divides N! and N!+1, hence p divides one. Explain why p ≥ 2 rules this out.
- **Remove or move.** Move the note on an empty list to the conclusion of the finite-list argument.
- **Revise.** Separate factorial positivity, which permits the factor lemma, from divisibility of each candidate up to N.

### Page 200 · Weighted Pascal identity

- **Add.** Expand H(n,2) as y² + C(n,1)xy + C(n,2)x². Explain why the exponent is k−i until the final diagonal is reached.
- **Remove or move.** Move the cubic calculation after this smaller expansion.
- **Revise.** Identify the recursive polynomial as the formal object. Add an induction equating that recursion to the displayed finite sum.

### Page 201 · Binomial expansion

- **Add.** Write H(n+1,n+1) = xH(n,n)+yH(n,n), showing where extend replaces the longer prefix.
- **Remove or move.** Move the repeated proof of out-of-range coefficients to a shared Pascal lemma.
- **Revise.** Specify natural inputs and the recursive definition of H in the theorem title. A general commutative-ring statement would require extending the formal domain.

### Page 202 · Fibonacci addition

- **Add.** Draw a seven-cell strip cut after cell three. Count 3 × 5 tilings respecting the cut and 2 × 3 crossing it.
- **Remove or move.** Move the shift between Fibonacci indices and strip lengths into a boxed identity.
- **Revise.** Make explicit that splitSeven computes F(8) = 21. A separate bridge identifies F(n+1) with the tiling count.

### Page 203 · Squares and doubling

- **Add.** Draw a rectangle assembled from squares with sides 1, 1, 2 and 3. Check area 15 = 3 × 5.
- **Remove or move.** Move the reminder about induction patterns beside the respective proof starts.
- **Revise.** Display the factoring step F(n)F(n+1)+F(n+1)² = F(n+1)F(n+2) and identify the recurrence used.

### Page 204 · Compressing labels

- **Add.** Draw the map from labels 0, 1, 3, 4 to 0, 1, 2, 3 after deleting 2. Mark the two disjoint target ranges.
- **Remove or move.** Move the first-state deletion until after checking for an immediate repeat.
- **Revise.** Explain why both x and y must avoid the deleted label. At a = 0 the unguarded inputs 0 and 1 would collide.

### Page 205 · Finite pigeonholes

- **Add.** Show the two branches explicitly. A later occurrence of f(0) finishes immediately, otherwise compress the remaining labels and shift the indices back by one.
- **Remove or move.** Move the vacuous n = 0 case to the induction base.
- **Revise.** Distinguish the bounded collision from the weaker existence claim for arbitrary sequences in Fin n. Explain the role of Fin.ext.

### Page 206 · Reversing binary input

- **Add.** Write the weights 4, 2, 1 over the register’s reading of 110 and 1, 2, 4 over the decoder’s reading.
- **Remove or move.** Move the warning about symmetric test words beside page 195’s trace.
- **Revise.** Show how reversing a head and tail produces an appended final bit. Apply the concatenation lemma at that single bit.

### Page 207 · Adapting the input order

- **Add.** Show the chain from power on the reversed word through decode and value to the original register exponent.
- **Remove or move.** Move the proof of decoder agreement beside the first repeated decoder definition, leaving a cross-reference here.
- **Revise.** Mark the double reversal explicitly. Test the adapter with base two and input 110 to distinguish 64 from eight.

### Page 208 · A short failure

- **Add.** Draw the n+1 states after prefixes of lengths zero through n and mark repeated positions i < j. Include the empty prefix.
- **Remove or move.** Move the headline conclusion to a two-page theorem with the length argument on page 209.
- **Revise.** State here that repeatState establishes the collision. A common suffix and the acceptance predicate still determine which word fails.

### Page 209 · Bounding a counterexample

- **Add.** Write the two candidate lengths 2i and j+i. Since i < j ≤ n, both are at most 2n−1.
- **Remove or move.** Move the uniformity comment beside the quantified statement of shortError.
- **Revise.** Show the two acceptance cases explicitly. Accepting misclassifies the unequal block, rejecting misclassifies the equal block. The word can depend on the machine.

### Page 210 · Subject index A–K

- **Add.** Add separate entries for algorithm cost, case analysis, covariance, disjointness and function extensionality with links to their actual arguments.
- **Remove or move.** Remove leading articles from alphabetization. Consolidate duplicate headings for binary search and the diagonal argument.
- **Revise.** Expand extensionality beyond page 167 to include predicate equality on page 27 and function equality on page 32.

### Page 211 · Subject index L–Z

- **Add.** Add cross-references for left inverse on pages 31 and 61, parity on page 20, and state separation on pages 189 and 209.
- **Remove or move.** Replace generic chapter-title entries with the mathematical concepts readers are likely to look up.
- **Revise.** Qualify minimum spanning trees as a triangle example and replace transitive closure with reflexive transitive closure for page 126.

### Page 212 · Verification and references

- **Add.** Link all 376 results to their full types, source files, page numbers and proof dependencies. Provide a pinned rebuild command and the verification date.
- **Remove or move.** Remove upload-specific wording and unlinked distribution filenames. Keep bibliographic records in their proper reference context.
- **Revise.** Distinguish the archived 4.28.0 reports from a fresh repository build. Report assumptions and finite-instance scope beside each result.
