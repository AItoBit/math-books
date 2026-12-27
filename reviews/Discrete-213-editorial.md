# Discrete Mathematics with Lean 4

[Second edition · 213 physical pages · fd23d63](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf)

PDF SHA-256 `8706c3a27fa40698078ed16b88c02941e0e7da72391edd7e1d6df4ade5026ea1`

## Where to start

Keep the worked examples and the two solved exercises per lesson. The best test of this book is whether a reader can explain why a formal result answers the original question. In several places the calculation is correct but the link from the motivating object to that calculation is left to the student.

## 01   Fix the guidance before expanding the syllabus

On page 24 the hint for 2.1.2 points in the wrong direction. To prove that S is contained in T from inclusion of their power sets, use S as the test subset. On page 74 match the hint to the contrapositive argument. On page 126 induct on the trip that exposes the last edge. On pages 140–141 either follow the cut construction in the hint or explicitly present two solutions.

## 02   Repair figures at their source

The drawings on pages 61, 136, 154 and 202 intrude into their captions. The shared drawing routine ties height to a table row count. Measure the lowest label and add padding in both PDF and SVG. On page 154 illustrate four leaves and the missing fifth outcome. Page 161 needs the third vertex. On page 90 supply the dice grid that the prose asks readers to inspect.

## 03   State exactly what the code proves

On page 55 a stride of three on eight banks does not by itself establish the result for every odd stride. On page 94 independence of the complement and conditioning have different hypotheses. On pages 163–165 derive the finite sum of codeword weights from the recursive slot count. On pages 198–199 prove that the recursive polynomial evaluates the advertised finite sum.

## How to use the page notes

Each entry below refers to a physical PDF page, counting the cover as page 1. “Cut or move” often relocates an explanation to the point where it becomes useful. The notes compare prose, drawings and printed Lean statements. They are editorial recommendations for this edition. They do not record changes to the textbook or a fresh kernel replay.

## A path to a stronger degree course

Make a route through the book that a student can complete without following external links. Keep the existing connections between tilings, formal power series and Fibonacci numbers. Use that sequence as a model for other chapters.

## From examples to general results

Start a topic with one problem small enough to solve by hand. Define the objects, state the theorem with its quantifiers, and give both a worked example and a counterexample to a tempting stronger claim. Finish with one transfer problem in which the learner must choose the representation.

## Two capstones worth developing

First, turn the code-tree section into a proof of Kraft equality for full finite binary trees. Count extensions to a common depth, prove the sets of extensions are disjoint, then divide by the number of strings at that depth. Treat missing children separately for the inequality. Second, move from the three-station network to an exchange proof for spanning trees, stating connectedness and the effect of tied weights.

## Make formal coverage inspectable

For each result provide a cross-reference between the problem, mathematical model, English proof, Lean name and exact hypotheses. Mark any simplification, such as a fixed modulus or a complete tree, beside the claim. Give the first proof in each chapter a line-by-line explanation. Allow later code to fold in the reader.

## A release test for the next edition

Ask a first-year reader to solve the exercises with the solutions covered. Record where a definition, figure or hint is missing. Require every hint to advance a valid proof, every named example to match its domain, and every diagram to survive a grayscale print. Recheck all page references after layout changes, compile the pinned project, inspect the axiom report and compare the prose to the elaborated types.

### [Page 1](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=1) · Pascal’s triangle

- **Add** — Label the top row n = 0 and the next two totals 2 and 4.
- **Cut or move** — Keep the question. Move the compiler version to the verification page if the imprint gets crowded.
- **Revise** — Make the triangle itself link to Section 6.4 and return to the cover from the solution.

### [Page 2](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=2) · Course map

- **Add** — Give one sample destination per chapter, such as proving a counting identity in Chapter 6.
- **Cut or move** — Drop the leading zero on numbered chapters to match the chapter openings.
- **Revise** — Label entries 14 and 15 with their internal numbering A–C and E.1–E.6 so the study routes can be followed directly from the map.

### [Page 3](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=3) · Reading guide

- **Add** — Show a value with its type, such as (3 / 2 : Nat) = 1, beside the rational calculation.
- **Cut or move** — Move the advanced automation list to a margin beside its first use.
- **Revise** — Print the executable tactic names decide and omega in lowercase. Explain the difference between True and true.

### [Page 4](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=4) · First Lean session

- **Add** — Show the expected two goals immediately after constructor and how to identify a successful build.
- **Cut or move** — Remove the second instruction to open the project and find pack.
- **Revise** — Give the proof route a short prerequisite on conjunction, implication and projections before starting at 1.4.

### [Page 5](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=5) · Truth of a conditional

- **Add** — Trace a false-premise row using a promise about a ticket that was never presented.
- **Cut or move** — Combine the two opening invitations to test a promise.
- **Revise** — Connect the exceptional row to the concrete act of providing P and refuting Q.

### [Page 6](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=6) · Two interfaces for assumptions

- **Add** — Explain why the right-hand arrow associates to the right and where the second input is awaited.
- **Cut or move** — Use a cross-reference for the repeated pack listing if space is needed to keep both solutions together.
- **Revise** — In the empty-premise example, show how a contradiction closes an arbitrary goal before invoking omega.

### [Page 7](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=7) · Exposure policy

- **Add** — Give a short key mapping E, S and T to the sensor and its two checks.
- **Cut or move** — Replace the broad classical scope footer with the exact clause used by interlock.
- **Revise** — Place the two arrows of Policy directly below the corresponding necessary and sufficient statements.

### [Page 8](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=8) · Consistency and diagnosis

- **Add** — Contrast the idle assignment with the all-true operating state to demonstrate that exposure is possible.
- **Cut or move** — Cut the hint that repeats the prescribed values in 1.2.2. Ask why the necessary condition can hold vacuously.
- **Revise** — Explain why h.1 in idle can serve as a proof of False. It projects the impossible shutter condition.

### [Page 9](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=9) · Distributing evidence

- **Add** — Annotate one rintro pattern to show where it splits a pair and where it branches.
- **Cut or move** — Condense the paragraph on carrying a pair, which anticipates both directions of the proof.
- **Revise** — Justify the count of truth assignments by giving each successive variable two independent choices.

### [Page 10](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=10) · Classical reasoning and predicates

- **Add** — Give a direct example of scope by writing the two bounded and unbounded claims about x < 3 in symbols.
- **Cut or move** — Remove the second reminder that the domain belongs to the assertion.
- **Revise** — Label the forward direction of clause as the only place using excluded middle. Link the reverse direction to disjunction elimination.

### [Page 11](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=11) · Existential witnesses

- **Add** — Write out the three tests passed by 13, including the two strict bounds.
- **Cut or move** — Shorten the hint for 1.4.2 to a question about which object must be retained.
- **Revise** — Explain the different roles of the pair brackets in introducing an existential and introducing a conjunction.

### [Page 12](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=12) · One witness or many

- **Add** — Give a two-element example where P and Q each have witnesses but no shared witness.
- **Cut or move** — Trim the paragraph that restates the diagonal table before the reader sees it.
- **Revise** — Use the same row and column labels as the Bool proof on the next page, or explicitly map 0 and 1 to false and true.

### [Page 13](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=13) · Uniform witnesses

- **Add** — Spell out the chain false = y = true and identify which equality needs symmetry.
- **Cut or move** — Cut the final clause about a row chosen after the argument is written.
- **Revise** — Put the uniform and local forms side by side, indicating which variable may depend on the other.

### [Page 14](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=14) · Unbounded requests and resolution

- **Add** — Display P ∨ Q and ¬P ∨ R before discussing their branches.
- **Cut or move** — Move the instruction to write P and ¬P on opposite sides next to the resolution proof.
- **Revise** — Mark m as the fixed choice and n as the adversarial reply in the second half of unbounded.

### [Page 15](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=15) · Resolving two clauses

- **Add** — Show the intermediate R ∨ G followed by G ∨ G in the logging example.
- **Cut or move** — Remove the general closing assurance about covering all cases.
- **Revise** — Explain that id in each branch returns the same evidence for G, so no choice between two types is required.

### [Page 16](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=16) · Eliminating a witness

- **Add** — Give the assignment P true, Q and R false to demonstrate why the altered sign breaks resolution.
- **Cut or move** — Save the formula for the half of an odd sum for the proof on the next page.
- **Revise** — Introduce EvenN and OddN by unpacking one specific witness for each before discussing arithmetic automation.

### [Page 17](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=17) · Adding odd numbers

- **Add** — Show the line 2a + 1 + (2b + 1) = 2(a + b + 1) immediately before the Lean proof.
- **Cut or move** — Move Solution 1.7.1 beside Solution 1.7.2 on page 18 if space permits, leaving both practice prompts visible together.
- **Revise** — Distinguish the parity proof in pairExample from the separate equality check that certifies 21 as a valid half.

### [Page 18](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=18) · Cancellation and half-open intervals

- **Add** — Demonstrate the boundary case n = 0 in cancelEven, where a = b.
- **Cut or move** — Remove the generic classical-scope line here and use its space for the arithmetic condition a ≤ b.
- **Revise** — Identify k and n − k as the two pieces. Show why the second is k or k + 1 under Fits.

### [Page 19](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=19) · The unique lower half

- **Add** — Supply a short parity argument or a precise reference for division with remainder by two.
- **Cut or move** — Move the phrase giving the answer 18 out of the question if it is meant as a discovery example.
- **Revise** — Write the two separate obligations left by refine so readers see where existence ends and uniqueness begins.

### [Page 20](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=20) · Adjacent detectors

- **Add** — Give the four possible truth assignments for the two inputs to One, marking the two accepted rows.
- **Cut or move** — Save the inference about two consecutive changes until the reader has tried the endpoint problem.
- **Revise** — In the ordered proof, identify the source of each inequality in the chain, especially the strict bound from Fits m j.

### [Page 21](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=21) · The detector triangle

- **Add** — Trace one branch of the contradiction with the pair in the order C, A required by the last report.
- **Cut or move** — Trim the first hint to avoid suggesting that an arbitrary truth value must be chosen by excluded middle.
- **Revise** — Explain how .mp and .mpr transport a proof in opposite directions and why this argument is constructive.

### [Page 22](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=22) · Reconstruction

- **Add** — Display the combined result (∃ B, One A B ∧ One B C) ↔ (A ↔ C) and cite its two proofs.
- **Cut or move** — Replace the repeated chapter-wide scope text with a note identifying the exact classical step.
- **Revise** — Break the nested pair in one branch into separate presence and exclusion checks for each detector.

### [Page 23](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=23) · Membership levels

- **Add** — Display x : A, S : A → Prop and power S : (A → Prop) → Prop in a vertical progression.
- **Cut or move** — Remove the promise to follow an ID unless that example is carried through the chapter.
- **Revise** — Describe a sequence and a matrix as functions with index domains. A change of codomain may take a function outside the class of predicates.

### [Page 24](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=24) · Inclusions and separating elements

- **Add** — Show the intermediate goal created by apply extensional before change unfolds membership.
- **Cut or move** — Move the reassurance that a single witness suffices into the title of 2.1.1.
- **Revise** — Correct the hint for 2.1.2. Choosing S itself proves the forward implication from power-set inclusion to inclusion of S in T.

### [Page 25](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=25) · Power sets and preimages

- **Add** — Annotate h S with its input S ⊆ S and its output S ⊆ T to settle the direction of the previous hint.
- **Cut or move** — Defer union and difference until they take part in an example.
- **Revise** — Expand both sides of preMeet at x to the exact common expression U (f x) ∧ V (f x).

### [Page 26](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=26) · A collision of images

- **Add** — Draw the two Boolean sources with arrows to 0 and circle each singleton separately.
- **Cut or move** — Shorten the hint for 2.2.1 so the student chooses whether one or two sources are needed.
- **Revise** — Label the failed inclusion explicitly in the example and contrast it with the surviving direction in Exercise 2.2.1.

### [Page 27](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=27) · Inverse laws

- **Add** — Show the reverse trip 0 → 0 → 1 for truncated predecessor followed by successor.
- **Cut or move** — Trim the sentence about evaluation order once the two composite domains are displayed.
- **Revise** — Display the two composite identities side by side, g ∘ f = id on A and f ∘ r = id on B, with f mapping A to B.

### [Page 28](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=28) · Recovering an input

- **Add** — Give two possible values of the left inverse at zero for the shift by three and discuss why both work.
- **Cut or move** — Trim the solution of 2.3.1 to its witness and its verification.
- **Revise** — Explain that in the subtraction formula (x + 3) − 3 the argument of subtraction belongs to the image. Define g on all naturals.

### [Page 29](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=29) · Splitting finite sums

- **Add** — Write total a 3 = a 0 + a 1 + a 2 and show how the final entry arose.
- **Cut or move** — Merge the repeated induction instructions above the definition of total.
- **Revise** — State the index range as 0 ≤ i < n so truncated subtraction cannot suggest an entry at n = 0.

### [Page 30](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=30) · The shifted sequence

- **Add** — Apply splitSum to the numerical example with m = 2 and n = 3, obtaining 8 + 42.
- **Cut or move** — Keep one numerical calculation if the two summing methods crowd the exercises.
- **Revise** — Show the induction hypothesis with m fixed, then identify the two differently parenthesized sums in the step.

### [Page 31](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=31) · Squares and diagonalization

- **Add** — Draw the new row, column and shared corner in the move from a square of side two to one of side three.
- **Cut or move** — Move the square argument back beside Exercise 2.4.2 if the diagonal proof needs more space.
- **Revise** — Describe diagonal F as negating the proposition F x x. Calling this a membership decision suggests an algorithm the proof never assumes.

### [Page 32](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=32) · A missing subset

- **Add** — Show the first four initial segments, marking the four excluded diagonal entries.
- **Cut or move** — Keep the uniqueness check in the statement of 2.5.2 and trim its hint to the suggestion to divide by two.
- **Revise** — Introduce the remainder symbol % before asking the reader to recognize even numbers via m % 2 = 0.

### [Page 33](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=33) · Even numbers and matrix entries

- **Add** — Display the two arrays M and N with entries a through h before expanding the product.
- **Cut or move** — Move the diagonalization takeaway next to initialSegments so the transition starts from the even-number bijection.
- **Revise** — Explain which index of an entry identifies the source state and which identifies the destination when multiplying column vectors.

### [Page 34](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=34) · Matrix composition

- **Add** — Trace the coefficient of x along the two paths contributing ae and bg.
- **Cut or move** — Shorten the repetition of the preceding expansion in the first-coordinate proof.
- **Revise** — Separate the formal test of unequal matrix products by decide from the witness-vector argument and relate them through their first columns.

### [Page 35](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=35) · Columns and streams

- **Add** — Show how testing at (1,0) recovers a and c before using simp on both equalities.
- **Cut or move** — Drop the verbal list of six positions already printed in the interleaving table.
- **Revise** — Rename the stream labels to left and right so A can consistently denote the common reading type.

### [Page 36](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=36) · Recovering two streams

- **Add** — Give the two tests (2i) % 2 = 0 and (2i + 1) % 2 ≠ 0 beside the corresponding conditional rewrites.
- **Cut or move** — Move the proposed preimage in 2.R.2 into the hint. Ask first whether every stream can occur and invite a construction.
- **Revise** — Explain the two levels of extensionality, first comparing components with Prod.ext and then readings at each i with funext.

### [Page 37](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=37) · Replay and injectivity

- **Add** — State n = 2(n / 2) + n % 2 and explain why the only possible remainders are 0 and 1.
- **Cut or move** — Trim the repeated engineering summary to one sentence on each inverse law.
- **Revise** — Connect the injectivity proof explicitly to the general result in 2.3, using separate as the left inverse.

### [Page 38](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=38) · Linear search correctness

- **Add** — State k ∈ (x :: xs) ↔ k = x ∨ k ∈ xs and give the empty-list rule before the induction.
- **Cut or move** — Combine the two explanations of the decreasing list length.
- **Revise** — Separate the list scanned here from the abstract monotone predicate used in binary search, so the opening promises match the models.

### [Page 39](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=39) · Success, failure and repeated keys

- **Add** — Mark each comparison in the two runs and show the unvisited suffix [5,3] for key 3.
- **Cut or move** — Shorten the second hint to a reference to scanSpec so students identify the needed membership fact.
- **Revise** — Explain why the name e in cases e : scan k xs retains an equality that the true branch needs.

### [Page 40](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=40) · Eventual bounds

- **Add** — Give the quantifier string for Bound and link its order to the row-and-column example in 1.5.
- **Cut or move** — Merge the repeated warnings against choosing c after seeing n.
- **Revise** — Show how both original estimates hold at max M N before applying multiplication monotonicity.

### [Page 41](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=41) · Startup costs and two phases

- **Add** — Compare c = 8 with c = 9, for which the earliest threshold is 12.
- **Cut or move** — Leave one of the two witness choices in 3.2.1 for the student.
- **Revise** — Replace the reference to independent phases with the pointwise addition of two inequalities. No independence assumption occurs in phases.

### [Page 42](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=42) · Lower bounds and comparison costs

- **Add** — Place the two branches of scan beside those of cost to justify the cost recurrence.
- **Cut or move** — Merge the two descriptions of what counts as a comparison.
- **Revise** — In quadratic, underline where positivity of n is needed to preserve strict inequality and where n ≥ N is used separately.

### [Page 43](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=43) · A tight worst case

- **Add** — Combine upper and tight into one precise worst-case statement with k and n fixed and the list varying.
- **Cut or move** — Trim the second hint so the length-zero case remains an explicit student check.
- **Revise** — Use the last occurrence in the second list as a concrete counterexample to the converse of fullMiss.

### [Page 44](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=44) · Candidates in binary search

- **Add** — Show a five-candidate interval with its two possible child intervals to illustrate unequal splits.
- **Cut or move** — Move the repeated comparison-cost footer into a local note on the round counter.
- **Revise** — Write the new bound as 2^(k − 1) and explain that seek keeps probing a singleton when unused rounds remain.

### [Page 45](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=45) · Proof of the probe budget

- **Add** — Derive m − l = floor((r − l)/2) and the corresponding right-hand width under m < b.
- **Cut or move** — Condense the repeated numerical trace of 8 to 15 to a reference to Figure 3.R.
- **Revise** — Explain why induction must generalize both endpoints, then label the three obligations after each application of ih.

### [Page 46](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=46) · An insufficient budget

- **Add** — Trace the same five candidates for b = 0 and b = 1 to show identical replies with different correct cuts.
- **Cut or move** — Remove the duplicate general cost reminder beneath the more precise takeaway.
- **Revise** — Specify that insufficient exhibits one failing cut. A universal lower bound on every search strategy would require an additional argument.

### [Page 47](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=47) · Divisibility by witnesses

- **Add** — Give a short proof of uniqueness of quotient and remainder or link to a precise supporting result.
- **Cut or move** — Remove one of the two reminders that zero is allowed as a divisor.
- **Revise** — Explain that ac_rfl regroups and permutes factors after distribution. Label r and s as natural coefficients in the heading.

### [Page 48](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=48) · Full turns and binary digits

- **Add** — Work out x = 14, m = 5 and k = 2 to show the change in quotient with the same remainder.
- **Cut or move** — Move the general advice about witnesses back beside combine if the new section would otherwise split.
- **Revise** — Explain why revolutions keeps a positivity hypothesis for the clock interpretation even though the library lemma takes none.

### [Page 49](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=49) · Little-endian word values

- **Add** — Place the weights 1, 2, 4 and 8 above the four bits of the example.
- **Cut or move** — Condense the opening comment about high zeros so Exercise 4.2.2 still has a question to resolve.
- **Revise** — Distinguish uniqueness of the low bit from uniqueness of the entire word when lengths can vary.

### [Page 50](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=50) · The gcd and bounded divisor tests

- **Add** — Show that if p > 0 and p = d·k then k ≥ 1 and d ≤ p, justifying the finite test.
- **Cut or move** — Move the preliminary Euclidean reduction into the proof of common to avoid explaining the same recursion twice.
- **Revise** — Explicitly include gcd(0,0) in the zero case and state why the next positive remainder is smaller.

### [Page 51](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=51) · Euclid and the gcd property

- **Add** — Spell out why mutual divisibility gives equality even if one of the two naturals is zero.
- **Cut or move** — Shorten the primality hint by referring to the finite range already justified on the preceding page.
- **Revise** — Annotate the two arguments of Nat.dvd_antisymm as the two opposite divisibilities. Link each to its hypothesis.

### [Page 52](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=52) · Arrival times on a wheel

- **Add** — Justify the changed modulus by writing 6x − 9 = 15k over the integers and cancelling three throughout.
- **Cut or move** — Replace the repeated recital of five residues in the proof with a pointer to the table.
- **Revise** — Use step for one advance of six stops and revolution for a full circuit, keeping these units distinct.

### [Page 53](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=53) · From schedules to bank addresses

- **Add** — Display the first three successful times 4, 9 and 14 as a check of the quotient formula.
- **Cut or move** — Drop the spoken lists of bank numbers already in the table.
- **Revise** — Label the two rows as an eight-lane window at base zero. Explain that base changes will be handled in the next proof.

### [Page 54](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=54) · Two stride patterns

- **Add** — Show that 3·3 = 8 + 1 in the cancellation argument and contrast this with the stride-two period.
- **Cut or move** — Shorten the table-search hint in 4.5.1 to a conjecture about the period. Ask explicitly for a proof covering indices beyond seven.
- **Revise** — Interpret address differences as integers, or explicitly order the indices before using subtraction on Nat.

### [Page 55](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=55) · The scope of a round trip

- **Add** — Identify enc with f and dec with g in the left-inverse theorem of Section 2.3.
- **Cut or move** — Use the earlier inverse theorem to shorten the duplicate calculation of injectivity.
- **Revise** — Replace the reference to an odd-stride result with the exact stride-three result proved for eight banks.

### [Page 56](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=56) · Composing conversions

- **Add** — Display the type path A → B → C → B → A with the corresponding functions f, g, v, u.
- **Cut or move** — Shorten the toggle prose by using a two-row input and output table.
- **Revise** — For spare, show what re-encoding the decoded pair (true,true) actually produces to illustrate the failed reverse law.

### [Page 57](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=57) · Synchronizing two clocks

- **Add** — Derive the step from 5q ≡ 1 to q ≡ 3 using 15 = 2·7 + 1.
- **Cut or move** — Leave the initial search list as motivation and remove the unsupported general divisibility shortcut if it is not proved here.
- **Revise** — Distinguish a working period from the least positive gap, which is established on the next page.

### [Page 58](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=58) · The next coincidence

- **Add** — Give the two representations t = 35a + 17 and u = 35b + 17 and infer b ≥ a + 1 when t < u.
- **Cut or move** — Place both cumulative exercise prompts together before their solutions.
- **Revise** — Make the final compatibility example explicit with the two conditions t % 2 = 0 and t % 4 = 1.

### [Page 59](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=59) · Odd borders and squares

- **Add** — Draw the step from a 3 × 3 square to a 4 × 4 square, with three tiles on each arm and one corner.
- **Cut or move** — Let the picture replace the second description of the strip construction.
- **Revise** — Connect odds n to the earlier total (fun i => 2*i+1) n by checking the same base and recurrence.

### [Page 60](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=60) · An eighty-tile frame

- **Add** — Display 17 + 19 + 21 + 23 = 80 as the four successive differences of squares.
- **Cut or move** — Move the generalization about positive increments to a separate challenge with a stated hypothesis.
- **Revise** — Explain that a concentric frame has the same area as four successive L-shaped extensions. The declaration border checks the count.

### [Page 61](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=61) · Strong induction with packs of three and five

- **Add** — Reserve space inside the shaded figure for the row 10, 13, 16. Give the caption its own baseline below the row.
- **Cut or move** — Remove the word “column” from the caption.
- **Revise** — Write “Add three as you move right along each row.” Identify seven as the last unattainable total.

### [Page 62](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=62) · Orders and descent

- **Add** — Test the proposed packing with 47 = 3·9 + 5·4 and identify nine as the witness.
- **Cut or move** — Shorten the repeat of the residue-class explanation after the solved order.
- **Revise** — Clarify that order47 fixes four large packs. Connect the least-counterexample hint in 5.2.2 to the strong induction used by descent.

### [Page 63](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=63) · Counting tips and forks

- **Add** — Draw the input tree from uneven and mark the two subtrees used by the fork case of balance.
- **Cut or move** — Consolidate the verbal descriptions of the two constructors beside their declarations.
- **Revise** — Annotate ha and hb with the equations for the left and right branches and show where the new fork contributes one.

### [Page 64](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=64) · Mirroring a tree

- **Add** — Use the two trees in uneven to exhibit distinct trees with the same number of tips.
- **Cut or move** — Move the warning about unary nodes next to the hypotheses of balance.
- **Revise** — At the transition to binary powers, call the head of the list the least significant bit. Specify which end a false bit occupies.

### [Page 65](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=65) · Decoding powers

- **Add** — Relate decode to the bit valuation from Section 4.2 by comparing the empty list and the two possible head bits.
- **Cut or move** — Keep one computation of the exponent five and use the space for the recursive call on its tail.
- **Revise** — Replace the hint for 5.4.1 with the induction step for the tail. Explain that powerSpec certifies the value and give a separate count if claiming a running time.

### [Page 66](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=66) · Loop state and invariant

- **Add** — Place a + 3(n + 1) = (a + 3) + 3n under the first transition of Figure 5.5.
- **Cut or move** — Trim the prose that enumerates states already visible in the table.
- **Revise** — Use separate column labels for the decreasing counter n and the constant expression a + 3n, so readers can distinguish termination from correctness.

### [Page 67](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=67) · Generalizing the accumulator

- **Add** — Write the induction hypothesis with its quantifier ∀ a and instantiate it at a + 3.
- **Cut or move** — Shorten the numerical trace once traceValue records its result.
- **Revise** — Read run n (run m a) from the inside out in restart and show how the two increments combine.

### [Page 68](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=68) · Recovering input and compiling expressions

- **Add** — Label the stack trace with the fully parenthesized expression 2 + (3 + 5) and mark the stack top.
- **Cut or move** — Combine the duplicated explanations of the push and add actions into a key for the figure.
- **Revise** — State exactly when the original stack is preserved. The remaining instructions may consume entries after the emitted expression finishes.

### [Page 69](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=69) · The compiler invariant

- **Add** — Show the suffix and stack for each child. Use emit y (none :: k) and s for hx, then none :: k and value x :: s for hy.
- **Cut or move** — Remove the description of none as a missing operand.
- **Revise** — Identify none as the add instruction and some n as a push. Explain how generalizing k and s allows both calls in compileOK.

### [Page 70](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=70) · Closed compilation and swapping children

- **Add** — Show why a subtraction variant needs an operand convention using 5 − 2 and 2 − 5 on natural numbers.
- **Cut or move** — Bring the prompt for 5.R.1 beside closed to avoid a page turn between the task and its solution.
- **Revise** — Separate the empty-suffix specialization of compileOK from the commutativity used by swap.

### [Page 71](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=71) · A rectangular product

- **Add** — Try two fabric positions both labelled 4 and a single cut numbered 1. Display the output [(4,1),(4,1)].
- **Cut or move** — Say once that entries count positions and let the repeated-label example carry the warning.
- **Revise** — Annotate grid ys xs with cut and fabric labels and explain why the output pair puts x first.

### [Page 72](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=72) · Changing the order of choices

- **Add** — List the four pairs for two fabrics and two cuts before and after the exchange.
- **Cut or move** — Condense the empty-list argument to the zero factor in the product formula.
- **Revise** — State precisely which lengths exchange equates. Give a dependent-choice example with row lengths two and one to show the limit of rectangular counting.

### [Page 73](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=73) · Overflow among boxes

- **Add** — In the induction step, subtract at most k from the total and write the strict inequality remaining for the tail.
- **Cut or move** — Move the worked equality case of twelve items at capacity three into the solution section so readers can test the strict bound first.
- **Revise** — For the five-server example, distinguish a witnessed occupancy value from a server index in the conclusion of overflow.

### [Page 74](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=74) · Capacity by contraposition

- **Add** — Write the implication from excessive total to an entry above k and negate it explicitly.
- **Cut or move** — Move the induction hint to an optional second proof of capacity.
- **Revise** — In the main hint, assume a total greater than the proposed bound, invoke overflow and contradict the bound for its witness.

### [Page 75](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=75) · Ordered teams and committees

- **Add** — Mark one candidate and partition the committees into those containing that candidate and those omitting it.
- **Cut or move** — Remove the prose enumeration of orders already shown in Figure 6.3.
- **Revise** — Connect the two cases to the two summands in choose and explain why the empty team has one ordering.

### [Page 76](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=76) · Relating selections and permutations

- **Add** — Write (C(n,k) + C(n,k+1))(k+1)! = (k+1)P(n,k) + P(n,k+1) = (n+1)P(n,k) and mark the use of shift.
- **Cut or move** — Replace the unnamed “second invariant” with the exact identity proved by shift.
- **Revise** — Separate the feasible-choice argument using n − k from the additive Lean identity, which still makes sense when k exceeds n.

### [Page 77](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=77) · Boundary cases for ordered teams

- **Add** — Put perm 3 4 = 0 and perm 3 3 = 6 side by side to distinguish the two boundaries.
- **Cut or move** — Move the takeaway about extending a team back alongside shift on page 76.
- **Revise** — In tooMany, explain why the k = 0 branch is contradictory and why the hypothesis has to cover the smaller role count.

### [Page 78](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=78) · Prefixes of Pascal’s triangle

- **Add** — Shade the first three entries of row three in Figure 6.4 and mark the two shorter prefixes that sum to seven.
- **Cut or move** — Delete the second sentence explaining inclusive endpoints once the shading makes the convention visible.
- **Revise** — Replace “A term x” with “A contribution to the coefficient of xᵏ⁺¹”. Explain the choices of k or k + 1 factors among the remaining n.

### [Page 79](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=79) · The full row sum

- **Add** — Display rowPart(n,n+1) = rowPart(n,n) + 0 before applying shifted and link the result back to the cover.
- **Cut or move** — Shorten the repeat of the endpoint convention after smallSets.
- **Revise** — Label the polynomial evaluation as an interpretation. Explain that rowSum proves the identity for the recursively defined coefficients and supply the subset correspondence separately.

### [Page 80](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=80) · Distributions as separator words

- **Add** — Write the occupied bar positions {3,4} under Figure 6.5 and add an end-bar example representing an empty first tray.
- **Cut or move** — Reuse the coefficient definition from Section 6.4, or explain why this section declares its own c.
- **Revise** — Label the two recursive terms of ways by their first symbol and state the positive-occupancy threshold n ≥ b + 1.

### [Page 81](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=81) · Counting separator positions

- **Add** — Beside the nested induction, identify ih with removing a tile and ib with removing a separator.
- **Cut or move** — Factor the local proof beyond into a shared out-of-range lemma with outside on page 79 after unifying c.
- **Revise** — Explain the two readings of starsBars. Lean compares recurrences here, and the encoding and inverse maps appear on pages 82–84.

### [Page 82](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=82) · One positive tile per tray

- **Add** — Show the map (1,1,3) ↔ (0,0,2) and spell out the admissible totals on each side.
- **Cut or move** — Move the note about changing the meaning of b to the first definition of ways and keep b as the separator count here.
- **Revise** — Identify reduced as the residual count. Add the positive-allocation correspondence needed to transport that count to the original question.

### [Page 83](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=83) · Two inverse maps

- **Add** — Trace splitWord on a two-bar word to recover three empty trays, then check encode on that result.
- **Cut or move** — Pull the local step inside recoverWord out as a named helper next to runTiles.
- **Revise** — Name the separate conclusions of recoverTrays and recoverWord. One rules out collisions between allocations and the other shows every word is reached.

### [Page 84](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=84) · Inventories and masks

- **Add** — Apply inventory to the recovered allocation from an arbitrary word and rewrite with recoverWord to obtain the counts in the reverse direction.
- **Cut or move** — Trim the second description of the two prefix decisions in Section 6.6.
- **Revise** — Signal the change in meaning of true from a separator to a selected position. Explain why masks 0 has one entry even though that entry is empty.

### [Page 85](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=85) · Coverage of a mask generator

- **Add** — Annotate the two blocks of masks 2 with the respective first-bit choices and mark their common tail list masks 1.
- **Cut or move** — Reduce the prose that reads out the four words already printed by two.
- **Revise** — In the hint for 6.6.1 distinguish the number of words, preserved by map, from the length of each prefixed word, which increases by one.

### [Page 86](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=86) · Excluding duplicate masks

- **Add** — Give a short list with one repeated mask that still satisfies the membership specification for length one.
- **Cut or move** — Move the alternative product-count argument into an optional note with its coverage hypothesis explicit.
- **Revise** — Label the three proof obligations after List.nodup_append as distinctness on the left, distinctness on the right and disjointness across halves.

### [Page 87](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=87) · From distinct blocks to job pairs

- **Add** — Instantiate distinctBlocks with false, true and two copies of masks n to recover the preceding induction step.
- **Cut or move** — Avoid printing two complete versions of the same distinctness argument by using the general lemma for uniqueMasks.
- **Revise** — At the section break, write 3 + 1 + 3·2 = 10 and state that pairs n counts conflicts when all n jobs share one machine.

### [Page 88](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=88) · Merging two groups

- **Add** — Draw a square of ordered pairs with its n diagonal entries and two triangles of size pairs n. Use the picture to motivate squareCount.
- **Cut or move** — Move the solution to 6.R.1 beside the other solution on the shorter following page.
- **Revise** — Expand (n + 1)² − n² = 2n + 1 beside the grind step and distinguish the arithmetic recurrence from the disjoint-group interpretation of merge.

### [Page 89](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=89) · When one move helps

- **Add** — Compare the moves (4,2) → (3,3) and (3,2) → (2,3) by evaluating the two conflict totals before and after each move.
- **Cut or move** — Replace the generic sentence about lengths and repetitions in the scope note with the assumptions on the two machines.
- **Revise** — State the strict condition in load units as a gap of at least two. Include the equality calculation for b = a alongside the strict theorem.

### [Page 90](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=90) · Rational shares

- **Add** — Add the six-by-six grid mentioned in the text, with the overlap of the two strips marked once. Label the complement of the highlighted event.
- **Cut or move** — Keep the definition of Rat in the prerequisites and remove the other repeated introductions of exact rationals.
- **Revise** — Give an explicit example such as a = 3 and t = 2 to show why the complement identity alone cannot guarantee valid probabilities.

### [Page 91](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=91) · Disjointness and scaling

- **Add** — Count the dice event a second way as 6 + 6 − 1 and point to the double six as the obstruction to direct addition.
- **Cut or move** — Reduce the repeated calculation of 25 outcomes if the grid appears on page 90.
- **Revise** — Call disjointSum the share-of-a-sum identity. Add the event-level step proving that a disjoint union has weight a + b.

### [Page 92](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=92) · From observed counts to probabilities

- **Add** — Give a single corollary for a nonempty list using bounded, the cast of both natural counts to Rat and unitInterval.
- **Cut or move** — Shorten the generic normalization paragraph once the list corollary is present.
- **Revise** — Use a test for equality to 2 on [2,2,5] to show explicitly how two successful positions contribute a probability of 2/3.

### [Page 93](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=93) · The four cells of a joint law

- **Add** — Derive the bottom-right cell by subtracting b − j from 1 − a and verify its column total.
- **Cut or move** — Delete the repeated four-cell list immediately before Figure 7.2.
- **Revise** — Say that a zero-mass column carries no positive probability. It can contain outcomes of weight zero. Retain the positivity condition in unchanged.

### [Page 94](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=94) · Independence and complements

- **Add** — Use the die example to test independence explicitly by comparing 2/6 with (3/6)(3/6).
- **Cut or move** — Move the isolated workshop heading at the foot of the page to the theorem on page 95.
- **Revise** — Rename 7.2.1 “Independence from the complement”. Conditioning on the complement would additionally need b < 1.

### [Page 95](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=95) · Feasible tables and base rates

- **Add** — Annotate Figure 7.3 with p = 100/10000, hit = 90/100 and stray = 495/9900. Derive the two terms in the denominator of posterior.
- **Cut or move** — Merge the two opening questions about the sorter into one question answered by reading down the flagged column.
- **Revise** — Use inclusive bounds max(0,a+b−1) ≤ j ≤ min(a,b) for feasible and indicate where each endpoint comes from.

### [Page 96](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=96) · Bayes’ rule and the sorter

- **Add** — Prove the link from the abstract identity to posterior by substituting j = p·hit and b = j + (1−p)·stray, with positivity for the divisions used.
- **Cut or move** — Remove the unexplained switch from 10,000 objects in Figure 7.3 to 2,000 or label the calculation as dividing every count by five.
- **Revise** — Align the hint and solution for 7.3.1 by using 900 genuine and 450 other flags out of 10,000, then reduce 900/1350.

### [Page 97](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=97) · No evidence versus a zero posterior

- **Add** — Add amongFlags 0 5 = some 0 alongside amongFlags 0 0 = none. This pair directly tests the distinction made by the workshop.
- **Cut or move** — Move the opening of Section 7.4 beside Law on the next page to keep the workshop self-contained.
- **Revise** — Clarify that the probability reading of noNews assumes p in [0,1] and r in (0,1], although the rational calculation has a wider domain.

### [Page 98](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=98) · Linearity of weighted sums

- **Add** — Define a predicate for a valid Law requiring nonnegative weights of total one. Test it on the two-point example.
- **Cut or move** — Combine the repeated normalization conditions from the section introduction and this page.
- **Revise** — Explain that f and g are evaluated on the same outcome x. Show the head term w(af(x)+bg(x)) splitting before the induction hypothesis is used.

### [Page 99](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=99) · Bernoulli variance and paired trials

- **Add** — Derive the single-success weight by adding the off-diagonal cells (a − j) and (b − j) from Figure 7.2.
- **Cut or move** — Replace the prose recital of all three means and variances with a question to answer using Figure 7.R.
- **Revise** — State the domain of the coin model and use p = 0 and p = 1 to check that coinVar gives zero in both deterministic cases.

### [Page 100](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=100) · The mean of two indicators

- **Add** — Display the three-entry Law for S and verify that avg f for that law agrees with moment a b j f.
- **Cut or move** — Move the answer to 7.R.1 to the facing solution page so that students can try both prompts first.
- **Revise** — For 7.R.2, guide the reader from E[S²] = 4j + (a + b − 2j) to the subtraction of (a + b)² used in the solution.

### [Page 101](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=101) · The covariance correction

- **Add** — Derive Cov(X,Y) = E[XY] − E[X]E[Y] = j − ab using the event on which the product is one. Apply correction at a = b = 1/2 and j = 1/4.
- **Cut or move** — Replace the repeated list of feasible bounds with a direct reference to feasible on page 95.
- **Revise** — Justify the second-moment step by expanding the square and using the facts that the weights sum to one and the first moment equals m.

### [Page 102](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=102) · Tiling a strip

- **Add** — Add a diagram for width four with a square followed by three free cells and a domino followed by two free cells. Mark the counts 3 + 2 = 5.
- **Cut or move** — Delete the second assertion that the empty strip has one tiling and combine the overlapping chapter previews.
- **Revise** — Label the table entries as count n and the generated words as tiles n so the next theorem has a visible purpose.

### [Page 103](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=103) · Length of the tiling generator

- **Add** — Brace the five lists in four into a block of three with first width one and a block of two with first width two.
- **Cut or move** — Trim the prose that describes each block once the generator order is marked.
- **Revise** — Identify what size establishes and point to exactTiles and distinctTiles for the remaining obligations of legality, coverage and uniqueness.

### [Page 104](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=104) · Strict growth and legal words

- **Add** — Test Legal 4 on [1,2,1], [1,3] and [2,1] to isolate failure of the width restriction from failure of the sum.
- **Cut or move** — Move the empty-list reminder to the initial conditions on page 102.
- **Revise** — Write count 0 = count 1 = 1 beside grows and show that the extra positive term in count (n+2) is count n.

### [Page 105](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=105) · Exact membership of a tiling

- **Add** — Display the two equivalences for Legal (k+2) after removing a leading one or two and state the corresponding smaller width in each.
- **Cut or move** — Extract the auxiliary zero-width argument from the middle of the cons branch as a separate lemma.
- **Revise** — Explain why induction is on the target width with w generalized and why the width-one case needs the empty-remainder fact.

### [Page 106](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=106) · Distinct tilings and recurrence roots

- **Add** — Use the earlier distinctBlocks lemma with heads 1 and 2, applied to tiles (n+1) and tiles n. Then summarize how size, exactTiles and distinctTiles certify the count.
- **Cut or move** — Remove the second derivation of the characteristic equation in Section 8.2 and retain the factorization over the integers.
- **Revise** — Compute model 0 = 2 and model 1 = 5. State the two initial values that, together with follows, characterize this particular solution.

### [Page 107](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=107) · Two initial values

- **Add** — Display a(n+2) + 6a(n) = 5a(n+1) beside the lemma so the reader can reconstruct the induction.
- **Cut or move** — Trim the multiplier paragraph to two aligned checks, one for each base.
- **Revise** — Replace “two successive equalities” with the actual induction data at n and n+1. Show exactly which equal summands cancel.

### [Page 108](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=108) · A recurrence and a merge tree

- **Add** — Give the failed initial pair (1, 0) its own short impossibility proof and Lean declaration.
- **Cut or move** — Move the next lesson’s opening paragraph next to its comparison table if the solutions need room.
- **Revise** — Mark the table entries as upper bounds. Trace one exhausted half to explain why the final item needs no comparison.

### [Page 109](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=109) · Exact merge budget

- **Add** — Write B(h+1) + 2N = 2(B(h) + N) + 2N − 1 and underline the term replaced by induction.
- **Cut or move** — Replace the long spoken power expressions with typeset exponents.
- **Revise** — State that N = 2^h is positive before subtracting one. Distinguish the equality for the budget from a claim of worst-case attainability.

### [Page 110](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=110) · Growth and coefficients

- **Add** — Show the bound ½ n log₂ n ≤ B(h) ≤ n log₂ n with n = 2^h and h ≥ 2.
- **Cut or move** — Consolidate the two explanations of the leading zero into a single row of shifted coefficients.
- **Revise** — Signal the change from natural counts to integer coefficients by computing the first difference of a falling sequence.

### [Page 111](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=111) · Formal geometric series

- **Add** — Write the degree-zero and positive-degree coefficient formulas side by side, including r = 0.
- **Cut or move** — Drop the repeated verbal rendering of the power recursion once the equality is displayed.
- **Revise** — In the alternating example line up −8, its predecessor 4 and the correction (−2)·4. Explain why funext turns this style of check into equality of series.

### [Page 112](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=112) · Sequence recovery and test counts

- **Add** — Show how applying congrFun to the product equality at n+1 yields the recurrence for a.
- **Cut or move** — Move the four Boolean outcomes into a compact table beside the definition of bit.
- **Revise** — Distinguish a running sum indexed from zero from a length count. Label each table column with the corresponding indicator.

### [Page 113](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=113) · Two overlapping tests

- **Add** — Annotate both occurrences of 2 in the list and record their individual contributions.
- **Cut or move** — Remove the repeated verbal case count if the four-row indicator table is added on p. 112.
- **Revise** — Display the exact three-test identity requested in 8.5.2 with pair terms on the left. Ask why the triple term is needed before giving the hint.

### [Page 114](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=114) · From indicators to schedules

- **Add** — Extend triple to a list theorem by induction, then identify the reusable one-entry equality.
- **Cut or move** — Move the full first-cycle computation to the worked example on p. 115.
- **Revise** — Justify the overlap period using coprimality of 3 and 5. Show which recursive clause excludes day zero.

### [Page 115](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=115) · A periodic sieve

- **Add** — Exhibit the four possible updates to the counters and prove that divisibility by 3 and 5 is equivalent to divisibility by 15.
- **Cut or move** — Cut the duplicated count of occupied days if the cycle was retained on p. 114.
- **Revise** — Explain which impossible combinations of the four divisibility tests omega rules out. Put the first solution after a visible pause for practice.

### [Page 116](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=116) · Quotients and shifted tilings

- **Add** — Add a diagram of a cut between cells m+1 and m+2 with both crossing cases, linked to 8.R.2.
- **Cut or move** — Move the repeated local quotient inductions to a single reusable lemma for a positive divisor once proved.
- **Revise** — Identify the first two columns of the shifted table as the initial conditions. Contrast them with the recurrence starting in degree two.

### [Page 117](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=117) · The tiling series

- **Add** — Translate the three branches of op into a single displayed coefficient calculation with separate boundary cases.
- **Cut or move** — Replace the list of seven intermediate values with a degree-labelled row extending Figure 8.R.
- **Revise** — Define the reciprocal notation by the product equation and point to 8.R.1 for uniqueness. Describe seven as an evaluation of t pending the bridge on p. 119.

### [Page 118](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=118) · Two proofs of the cut formula

- **Add** — For n = 0 and n = 1, simplify both sides explicitly before the induction step.
- **Cut or move** — Refer back to the cut diagram instead of repeating the full setup for crossing and noncrossing dominos.
- **Revise** — Separate the combinatorial proof from the algebraic proof in Lean. Give the common recurrence of both sides and explain how distributivity closes the step.

### [Page 119](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=119) · Matching counts and coefficients

- **Add** — Use coefficientCount to transfer cut to the original natural counts and work out m = n = 1 as 5 = 4 + 1.
- **Cut or move** — Replace the chapter-wide merge-budget footer with a note about the natural-to-integer cast.
- **Revise** — Show the conversion of a sum term by term. Link size, exactTiles and distinctTiles from §8.1 to explain why the recurrence counts each legal tiling once.

### [Page 120](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=120) · Reflexivity on the support

- **Add** — Draw an isolated vertex beside two active vertices and show the loops forced by symmetry and transitivity.
- **Cut or move** — Remove the second definition of a binary relation after the project example.
- **Revise** — Separate the two implications of onSupport and label the hypotheses used in each. Clarify why an active vertex may witness its own activity.

### [Page 121](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=121) · Two failures of implication

- **Add** — Add a two-row comparison of Nearby and the singleton relation, marking reflexivity, symmetry and transitivity.
- **Cut or move** — Shorten the second hint so the missing diagonal remains for the student to discover.
- **Revise** — Use “consecutive natural numbers” in 9.1.1 and explicitly connect the isolated zero to the support condition on p. 120.

### [Page 122](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=122) · Lossless joins

- **Add** — Print the two projected tables beside Figure 9.2 so the reader can physically recombine their rows.
- **Cut or move** — Condense the repeated account of Ada’s fabricated room assignment into the caption.
- **Revise** — State that course determining room is sufficient. Show the substitution z = c in the original row and contrast the other sufficient dependency on p. 123.

### [Page 123](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=123) · A fabricated row

- **Add** — Print both supporting Boolean triples in full, highlighting the shared middle entry.
- **Cut or move** — Trim the restatement of the dependency in the second hint.
- **Revise** — Combine inJoin and fabricated into a single counterexample to unconditional losslessness. Identify which supporting row is reused in otherKey.

### [Page 124](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=124) · Composition and transpose

- **Add** — Work one two-by-two entry where two intermediate choices give arithmetic 2 and Boolean true.
- **Cut or move** — Merge the two descriptions of an intermediate index into the matrix example.
- **Revise** — Label the generic theorem as a statement about predicates. Explain how its existential witness models a finite Boolean sum.

### [Page 125](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=125) · Regrouping and closure

- **Add** — Draw x → u → v → z with the two sets of parentheses aligned underneath.
- **Cut or move** — Move the row-convention reminder nearer the definition of Then on p. 124.
- **Revise** — Mark the shift from exactly three steps to any finite number of steps. Build the A-to-C example explicitly from stay and two extensions.

### [Page 126](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=126) · The least enlargement

- **Add** — After appendTrip, assemble stay, direct, appendTrip and least into the four claims characterizing the closure.
- **Cut or move** — Remove the hint that directs students to the trip whose first edge stays first.
- **Revise** — Replace 9.4.1’s hint with “Which trip exposes the final edge of the concatenation?” This matches induction on q and the extend constructor.

### [Page 127](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=127) · Barriers and equivalence classes

- **Add** — Give a short proof that noDrop still holds for any edge predicate implying strict increase.
- **Cut or move** — Move the parity example to the coarsening exercise where its role is clear.
- **Revise** — Specify that noDrop uses the full strict order as its edge relation. In overlap, mark where reflexivity is needed for the converse.

### [Page 128](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=128) · Coarsening labels

- **Add** — Use 1 and 3 modulo 12 followed by parity to exhibit a new pair after coarsening.
- **Cut or move** — Trim the repeated enumeration of the three equality laws in the hint.
- **Revise** — Ask when coarsen reverses and prove that injectivity on the image of f suffices. Identify the nonempty fibers as the partition blocks.

### [Page 129](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=129) · Product order

- **Add** — Plot the two requests and their join on a small grid with the common upper region shaded.
- **Cut or move** — Shorten the caption that repeats the coordinatewise maximum rule.
- **Revise** — Contrast antisymmetry with symmetry by comparing a request to a strictly larger one. Explain how Prod.ext assembles the two coordinate equalities.

### [Page 130](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=130) · Universal property of joins

- **Add** — Use antisymmetry to prove uniqueness of the least upper bound derived by isLeast.
- **Cut or move** — Move the repeat warning about simultaneous jobs to the example, with actual capacities (8,13).
- **Revise** — Display the two directions of test separately and trace how each supplies one clause of isLeast.

### [Page 131](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=131) · Comparing representatives

- **Add** — Draw u → x → y → v and reverse the two endpoint changes for the converse.
- **Cut or move** — Merge the abstract rooms paragraph with the numbered floor example.
- **Revise** — Mark transitivity as the only assumption used by stable. Introduce Ticket as a predicate listing every point mutually reachable from its representative.

### [Page 132](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=132) · Tickets and predicates

- **Add** — Explain funext and propext in successive lines by writing the pointwise equivalence they leave to prove.
- **Cut or move** — Defer the claim of antisymmetry of before until the relation and its laws appear on p. 133.
- **Revise** — Call 9.R.2 “Mutual reachability gives equal tickets” and distinguish equality of labels from equality of locations.

### [Page 133](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=133) · The component order

- **Add** — Give the empty predicate as a failed candidate label under reflexive R. Check why before cannot relate it to itself.
- **Cut or move** — Factor repeated applications of Ticket into an abbreviated display of the three order laws.
- **Revise** — Pair fromTicket with equalTickets to state the exact equivalence and explain how onLabels transports each law to represented labels.

### [Page 134](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=134) · From reports to simple edges

- **Add** — Show a loop, one unilateral report and two reciprocal reports before and after applying Near.
- **Cut or move** — Delete the second verbal list of discarded reports once the diagram is present.
- **Revise** — Qualify the opening claim about a closed set. It must contain the start and exclude the destination. Link simplicity to the separate minimality proof on p. 135.

### [Page 135](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=135) · Minimality of adjacency

- **Add** — Place Hears 7 8 and Hears 8 7 together and compare the results under OR and AND.
- **Cut or move** — Trim the restatement of the forward branch in the solution of 10.1.1.
- **Revise** — Call out the two different reversals in minimal, one of distinctness and the other of adjacency. State that only symmetry of E is needed here.

### [Page 136](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=136) · Two-step parity

- **Add** — Number the five edges in Figure 10.2 and distinguish forced equal sides by shape as well as color.
- **Cut or move** — Remove the collision in Figure 10.2. Vertices D and E cover words in the caption. Increase the reserved height before reflowing the text.
- **Revise** — Compare SplitBy with Across explicitly. A subgraph permits some crossing edges and the complete bipartite graph permits all.

### [Page 137](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=137) · Odd closed walks

- **Add** — Generalize twoMoves by induction to a walk of length 2k and close with the last edge of a walk of length 2k+1.
- **Cut or move** — Remove the five-cycle preview immediately before the workshop proof.
- **Revise** — Explain why fiveSteps allows repeated vertices. Distinguish this obstruction from the additional proof that the particular pentagon has no triangles.

### [Page 138](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=138) · Relabeling matrices

- **Add** — Draw the two Boolean adjacency matrices for Up and Down with the same row and column order.
- **Cut or move** — Replace the second description of simultaneous swaps with the effect of swapping only the rows in this example.
- **Revise** — Expand the inverse step as E(g u,g v) iff F(u,v) before reversing it. Indicate where the inverse law is used twice.

### [Page 139](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=139) · Composing isomorphisms

- **Add** — Write U → V → W above W → V → U, naming each map and the two composites.
- **Cut or move** — Move the opening definition of a cut to the page with Closed if the section would otherwise split.
- **Revise** — Explain that loops proves an equivalence for loop presence. Derive the equivalence for absence by negating both sides.

### [Page 140](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=140) · Walks and closed sets

- **Add** — Compare a Walk built by prepending the first edge with a Trip built by appending the last edge. Prove the two notions equivalent.
- **Cut or move** — Replace the general first-exit repetition with the concrete Rail trip 1 → 3 → 5.
- **Revise** — Align hint 10.4.2 with the solution by suggesting vertices unable to reach y. Alternatively prove the forward-reachable version with an append lemma.

### [Page 141](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=141) · A cut from nonreachability

- **Add** — Show both valid cuts, the vertices reachable from x and those unable to reach y, with a proof that the first lies inside the second.
- **Cut or move** — Move the five-occurrence count to the diagram of the four arrows.
- **Revise** — Distinguish the two cut constructions explicitly. The printed solution chooses the second and uses step to prepend an edge, while the hint suggests the first.

### [Page 142](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=142) · Route certificates

- **Add** — List the four consecutive pairs of the Euler example opposite the five vertex occurrences.
- **Cut or move** — Shorten the explanation of the vertex permutation so students still have to find the transposition.
- **Revise** — Show separately that the route ends where it begins. The displayed euler conjunction checks edge coverage and failed Hamilton coverage.

### [Page 143](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=143) · Two coverage tests and a potential

- **Add** — Derive the general necessary condition that an edge-covering trail visiting each listed vertex once needs one fewer edge than vertices.
- **Cut or move** — Move the Hamilton-cycle convention to the margin beside the permutation test.
- **Revise** — Use distinct symbols for vertices and costs in the two-edge substitution. Show d(z) ≤ d(y) + b ≤ d(x) + a + b.

### [Page 144](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=144) · A lower bound for all routes

- **Add** — Tabulate each road with potential increase, weight and slack. The slacks are 0, 0 and 2.
- **Cut or move** — Replace the general advice to subtract in the hint with explicit inequalities to avoid truncated natural subtraction.
- **Revise** — Mark detour as an upper bound and feasible as the input to the universal lower bound. Keep both linked to optimum.

### [Page 145](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=145) · From shortest paths to plane counts

- **Add** — Draw the four stages of Figure 10.7 and label the unbounded face in each.
- **Cut or move** — Remove the second description of the two move increments. Preserve the caveat about constructing an embedding.
- **Revise** — Explicitly map the rows to point, leaf, leaf and split. State that the indices count objects and omit the positions of vertices and edges.

### [Page 146](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=146) · Euler’s invariant

- **Add** — Exhibit Counts 2 1 1 to show why the face inequality is an extra assumption.
- **Cut or move** — Compress the repeated triangle construction by referring back to the four stages in Figure 10.7.
- **Revise** — Give the separate hypotheses 3f ≤ 2e and 4f ≤ 2e in 10.7.2. Show that eulerCount alone cannot establish either one.

### [Page 147](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=147) · Numerical obstructions and coloring

- **Add** — Explain the six faces forced in the first test and the five in the second, and derive both side-count contradictions.
- **Cut or move** — Move the paragraph revealing the exact three-slot pattern behind the exercise as a hint.
- **Revise** — Distinguish the numerical exclusions from a geometric nonplanarity proof. Identify the additional embedding and minimum-face arguments each graph requires.

### [Page 148](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=148) · Three slots suffice

- **Add** — Print six consecutive jobs with their slot labels and highlight why equal labels are separated by at least three.
- **Cut or move** — Reuse the triangle obstruction from p. 137 instead of repeating the eight-assignment argument after proving the predicate translation.
- **Revise** — Connect the Boolean lower bound to all palettes of size at most two via injective relabeling. Pair it with schedule to give an exact bound.

### [Page 149](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=149) · Color renaming and rosters

- **Add** — Give an example of a roster with one missing endpoint and another with a duplicated incident vertex.
- **Cut or move** — Remove the second explanation of loops and parallel edges after introducing ends.
- **Revise** — Contrast the neighbor count for a simple graph with this endpoint count for a multigraph. State that Roster allows repeated isolated vertices.

### [Page 150](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=150) · One endpoint at a time

- **Add** — Write the flattened sample list [0,0,0,1,0,1] and show the three counts on the roster.
- **Cut or move** — Cut the repeated total from the solution if the sum appears directly under the sample list.
- **Revise** — Explain why bump is proved before assuming Roster. Prepending 0 with roster [0,0,1] raises the total by two.

### [Page 151](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=151) · The degree sum

- **Add** — Deduce that the number of odd-degree vertices is even, first by reducing the sum modulo two and then with a list proof.
- **Cut or move** — Shorten the restatement of the odd-total contradiction once 13 = 2m is displayed.
- **Revise** — Give the empty-edge base case in prose even for a nonempty roster. Trace the two applications of bump separately for a loop.

### [Page 152](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=152) · Leaves, links and forks

- **Add** — Draw the three constructor shapes and list their increments to tips, forks, links and edges.
- **Cut or move** — Move the general network warning next to the parent-chain lesson where edge membership matters.
- **Revise** — Explain why two different simple paths would give a cycle. Distinguish the inductive rooted binary trees used here from arbitrary undirected trees.

### [Page 153](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=153) · An excess of one

- **Add** — Write the fork calculation as (F₁ + 1) + (F₂ + 1) = (F₁ + F₂ + 1) + 1.
- **Cut or move** — Replace the second verbal walk through the uneven split with a small labelled tree.
- **Revise** — Call the right child a unary link. Ask for the edge count of this same example before proposing the general identity.

### [Page 154](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=154) · Decision-tree capacity

- **Add** — Give Figure 11.2 enough vertical room for the four labelled leaves to sit above a separate caption.
- **Cut or move** — Remove the present mismatch between a depth-two drawing and a caption about depth four and twenty outcomes.
- **Revise** — Caption the actual four answer strings and the missing fifth outcome. Save the sixteen-versus-twenty comparison for 11.2.1.

### [Page 155](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=155) · Bounding the leaves

- **Add** — Show explicitly that max(d₁,d₂) + 1 ≤ k + 1 implies each child depth is at most k.
- **Cut or move** — Move the complete definition to the sharpness exercise if more space is needed for the induction.
- **Revise** — Explain why answers counts leaves even when verdicts might coincide. A separate injectivity argument links distinguishable cases to those leaves.

### [Page 156](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=156) · Sharpness and traversal

- **Add** — Construct a depth-five tree with exactly twenty leaves by splitting four leaves of a complete depth-four tree.
- **Cut or move** — Trim the hint about depth five, since the lower bound uses the depth-four capacity alone.
- **Revise** — Distinguish attaining the capacity 32 from constructing an interview for twenty specified cases. Introduce traversal as a new question after that distinction.

### [Page 157](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=157) · Reversal of traversal

- **Add** — Draw both two-node trees with the same inorder sequence and certify the collision as a counterexample to injectivity.
- **Cut or move** — Replace the opening warning about shape loss with the paired diagrams and their lists.
- **Revise** — Explain the change from the earlier leaf/link/fork type to labelled nodes with empty subtrees. State the reversal law for list concatenation before swapOrder.

### [Page 158](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=158) · Reflection and parent pointers

- **Add** — Write the reversed inorder expression before and after applying the two induction hypotheses.
- **Cut or move** — Group 11.3.2 with 11.3.1 above the answers so students can try both reflections together.
- **Revise** — Close the mirror argument with an explicit empty-tree case. Introduce the parent function separately and state that a root’s stored parent is ignored.

### [Page 159](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=159) · A decreasing rank

- **Add** — Strengthen reaches with a count of steps bounded above by the initial rank and illustrate one chain.
- **Cut or move** — Trim the repeated adjacency caveat here only if the scope footer retains the distinction.
- **Revise** — Write the induction invariant with both n and the quantified vertex y. Explain why induction on a single fixed vertex would be too weak.

### [Page 160](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=160) · Excluding a parent cycle

- **Add** — Generalize noPair to a nonempty cycle of nonroot vertices by chaining strict decreases around the cycle.
- **Cut or move** — Remove the duplicate reminder about host adjacency from the takeaway after showing where line.1 supplies it.
- **Revise** — Separate the use of line.2 to prove termination from the use of line.1 to prove that every chosen step is legal.

### [Page 161](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=161) · A three-station network

- **Add** — Restore the missing lower-right vertex marker in Figure 11.5 and label all three edges a, b and c.
- **Cut or move** — Move the numerical answer for costs 3, 7 and 7 behind the tie exercise so the figure can serve as its prompt.
- **Revise** — Identify the omitted edge and retained pair in each candidate. Explain why Omit has exactly the right three possibilities for this triangle.

### [Page 162](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=162) · Optimal omission

- **Add** — Align the two cost inequalities with the common summand cancelled in each direction.
- **Cut or move** — Move the solution to 11.5.1 below a clear answer divider so the two prompts can be attempted together.
- **Revise** — State why equality is allowed in criterion. Contrast equality of costs with the distinct constructors second and third in tie.

### [Page 163](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=163) · Strict optimality and code trees

- **Add** — Draw the three leaves labelled 0, 10 and 11 and list the length-three extensions under each.
- **Cut or move** — Delete the duplicate sentence giving the extension count at depth d just after the same rule with k.
- **Revise** — Specify that Code always branches twice and cannot represent a missing child. Define slots at an exhausted branch before introducing Kraft equality.

### [Page 164](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=164) · Exact filling

- **Add** — Show the budget-three strings as 0**, 10* and 11*, where a star is one free bit.
- **Cut or move** — Shorten the first hint to ask which branches are still open at budget one.
- **Revise** — Explain the role of height in excluding the branch-at-zero case. Separate the recursive slot equality from an explicit bijection with bit strings.

### [Page 165](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=165) · Incomplete budgets

- **Add** — Derive the sum over leaf depths by induction, then divide by 2^n to obtain the fractional formula when n reaches the height.
- **Cut or move** — Replace the unrelated spanning-tree footer with a note about full binary trees and truncation.
- **Revise** — Contrast an insufficient budget for a full tree with a genuinely incomplete prefix code such as {0, 10}. Explain why the latter requires a richer type.

### [Page 166](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=166) · Truth tables and equality

- **Add** — Place input pairs for binary functions alongside the output pairs that classify unary functions. Label the two uses of 00 through 11.
- **Cut or move** — Remove the second adder preview immediately before 12.1.
- **Revise** — Give an example comparing Bool with Prop, such as x == y and x = y, before using funext to compare functions.

### [Page 167](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=167) · Equality detection

- **Add** — Add the four outputs of agree as a table next to those of Boolean equality.
- **Cut or move** — Avoid giving the unary classification twice by leaving its derivation here and posing the question on p. 166.
- **Revise** — Explain why the output pair fixes a unary function uniquely, then count the choices for the four binary rows separately.

### [Page 168](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=168) · Minterms and selectors

- **Add** — Reconstruct exclusive OR from the two active minterms and compare it with mux x y (!y).
- **Cut or move** — Remove the vague sentence about choosing an entire row. Describe which minterms survive instead.
- **Revise** — Explain that each f-value in rows is a fixed table entry enabling its minterm. Clarify why a constant-false table also works.

### [Page 169](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=169) · When an input disappears

- **Add** — Instantiate irrelevant with a two-bit function that returns its second input and evaluate both restrictions.
- **Cut or move** — Qualify the claim about saving every node below a duplicated branch. The saving depends on existing sharing.
- **Revise** — Separate the two-input domain of normalForm from the arbitrary parameter type of irrelevant. Show why the high-selector branch uses symmetry.

### [Page 170](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=170) · What NAND generates

- **Add** — Prove finite-arity completeness by induction using selector expansion. Explain how a spare input generates constants for positive arity.
- **Cut or move** — Remove any suggestion that basis alone proves the arbitrary-arity result. It supplies the three local gate identities.
- **Revise** — Draw the four NAND gates in low with a shared t wire and show where an additional output supplies the carry.

### [Page 171](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=171) · The half adder

- **Add** — Tabulate t, both middle gates and the final low bit for all four pairs so trace11 is reproducible.
- **Cut or move** — Shorten the repeated explanation of the 11 output once the signal table is visible.
- **Revise** — Distinguish the four-gate cost for low from the total for a NAND-only half adder. Show how negating t yields the carry.

### [Page 172](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=172) · The consensus identity

- **Add** — Outline the two overlapping product groups in Figure 12.4. Use distinct border patterns and name the redundant column.
- **Cut or move** — Remove the pre-theorem paragraph giving away the full consensus proof.
- **Revise** — Explain the order 00, 01, 11, 10 and the wraparound adjacency. Link merge to a specific pair in the bottom row.

### [Page 173](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=173) · Essential inputs

- **Add** — Give the complementary witness x = false, z = true showing that the second product also cannot simply be deleted.
- **Cut or move** — Remove any inference of irredundancy of both terms from needFirst alone.
- **Revise** — Place the two rows used by needsX together and explain why a fixed pair (y,z) cannot produce both outputs. Distinguish input dependence from a gate-count lower bound.

### [Page 174](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=174) · A full-adder stage

- **Add** — Write the two projected words from Figure 12.R in both low-first list order and conventional binary notation.
- **Cut or move** — Replace the second overview of the recursion with the numerical result 7 + 1 = 8 and its final carry.
- **Revise** — Specify that ripple returns the natural value of the result. A separate bit-list output and a hardware timing model would require further definitions.

### [Page 175](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=175) · An arbitrary incoming carry

- **Add** — Display the induction equation low + 2(A + B + high) = (x + 2A) + (y + 2B) + c using numeric bit values.
- **Cut or move** — Move the result of the long-carry example below its input trace to let readers predict the high bit.
- **Revise** — Give the induction hypothesis with a universal carry and instantiate it at hi x y c. Explain why a zero-only hypothesis would fail.

### [Page 176](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=176) · Full sum and overflow

- **Add** — Use the available space for a fixed-width extension. Reduce both sides of correct modulo 2^length and compare outputs for 3 + 1 on two bits.
- **Cut or move** — Merge “The ripple theorem” with the takeaway since both repeat the same induction point.
- **Revise** — Show why oneMore would fail as an ordinary equality for a truncated output. Include the empty word as the smallest full-sum boundary case.

### [Page 177](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=177) · A parenthesis grammar

- **Add** — Work the minimum prefix balance of )( and prove the prefix invariant by cases on wrap and join.
- **Cut or move** — Move the three-machine comparison to an actual shared input trace after the tape update is defined.
- **Revise** — Distinguish even length, equal final counts and nonnegative prefix balances. State which implications the forthcoming length theorem proves.

### [Page 178](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=178) · Induction on derivations

- **Add** — Draw the derivation trees for (()) and ()() side by side, naming the last constructor of each.
- **Cut or move** — Trim the line about reduction by computation in favor of one explicit Boolean list concatenation.
- **Revise** — Explain why the proof follows derivation evidence, with two hypotheses for join. Compare the witnesses 1+1 from joining and 1+1 from wrapping.

### [Page 179](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=179) · A one-bit transducer

- **Add** — Print the input 110 and output 101 as words beside Figure 13.2, then decode the same output using the opposite initial bit.
- **Cut or move** — Remove one of the repeated descriptions of output zero and output one once the two traces are shown.
- **Revise** — Separate the rejection of (() by length from rejection of )( by prefix balance. Label which statement oddWord establishes.

### [Page 180](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=180) · Recovering a signal

- **Add** — Prove the other round trip, changes p (undo p ds) = ds, by induction with p generalized.
- **Cut or move** — Shorten the hint for 13.2.2 so it does not supply both inputs of the counterexample.
- **Revise** — Mark where the first decoded bit becomes the next initial state. Relate 0110 to the table on p. 179 by adding the first unchanged bit.

### [Page 181](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=181) · State after a prefix

- **Add** — Trace two different prefixes of the same word and show how a left fold resumes at each cut.
- **Cut or move** — Condense the repeated starting-state warning into the ambiguity example.
- **Revise** — Give the type of step and the two defining equations of run beside the proof. Mark List.foldl_append as the imported identity used for the Lean version.

### [Page 182](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=182) · Indistinguishable futures

- **Add** — Use the suffix 1 to separate the empty prefix and prefix 1 under odd-parity acceptance.
- **Cut or move** — Replace the second mention of “arbitrary suffix” in 13.3.1 with the two-state transition calculation.
- **Revise** — State the missing link from equal final states to equal truth of any fixed acceptance predicate. Then derive the contrapositive used for lower bounds.

### [Page 183](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=183) · Product simulation

- **Add** — Trace the four pairs for 1101 from (false,false) and mark which states pass the two individual tests.
- **Cut or move** — Trim the duplicate observation that union changes only the acceptance test.
- **Revise** — Separate the proof for arbitrary state spaces from the finite mn bound. Give an unreachable-pair example using two identical toggles starting together.

### [Page 184](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=184) · Combining acceptance tests

- **Add** — Show a word accepted by just one of the two machines, such as 10 for odd parity and final bit one.
- **Cut or move** — Replace duplicated projection explanations with a shared computation followed by the two different connectives.
- **Revise** — Mark that P and T are propositions about states. When introducing the tape, identify the control state and halting test as omitted components.

### [Page 185](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=185) · One cell changes

- **Add** — Draw cells −1, 0 and 1 before and after leftStep, indicating the old write position and the new scanning position.
- **Cut or move** — Trim the repeated description of the tape and head at the top after the setup on p. 184.
- **Revise** — Label the two Boolean arguments of tick as symbol and direction. Explain how the conditional proves the universal unchanged-cell clause.

### [Page 186](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=186) · Head return and state collisions

- **Add** — Write the completed words 0011 and 00011 next to Figure 13.R and mark the required decisions on separate lines.
- **Cut or move** — Move the introductory finite-memory question to a new block clearly separated from the tape solutions.
- **Revise** — Specify the position immediately before the second write in hint 13.5.2. The final head position is the original one.

### [Page 187](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=187) · Distinguishing suffixes

- **Add** — Make a table of the four counts for zeros i and ones j, including the empty-block case.
- **Cut or move** — Shorten the fixed 4-versus-6 calculation after displaying the table.
- **Revise** — Call finiteQ a collision property used as a hypothesis. Direct the reader to E.4 and E.6 for its concrete finite-state justification.

### [Page 188](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=188) · An obstruction to finite memory

- **Add** — Draw the order of choices as two colliding prefix lengths followed by a suffix tailored to the first length.
- **Cut or move** — Replace “every prefix” in the takeaway with “every distinct pair of all-zero prefixes” to avoid extending the lemma to arbitrary words.
- **Revise** — Relate the proof by contradiction to the explicit witness constructed later. Explain why finiteQ is applied to one particular function into Q.

### [Page 189](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=189) · Order and arithmetic assumptions

- **Add** — Give a short example of an incomparable pair and a constant map preserving an empty relation. This shows why strict preservation alone is insufficient.
- **Cut or move** — Trim the second toolkit overview once the three cross-references are listed.
- **Revise** — Replace “precisely the assumptions required” with a statement of sufficient assumptions. Include irreflexivity explicitly and explain that transitivity is unused.

### [Page 190](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=190) · Cancellation via strict comparison

- **Add** — Demonstrate the second comparison branch with the substituted contradiction lt (f y) (f y).
- **Cut or move** — Remove the repeated generalization about addition when the scaling example already illustrates a different map.
- **Revise** — Label the contradiction step as classical and name the roles of cmp, irr and hf. Explain why the scale example certifies preservation before injectivity.

### [Page 191](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=191) · Truncation and binary length

- **Add** — Pair the natural evaluations 0 − 2 = 1 − 2 = 0 with the distinct integer results −2 and −1.
- **Cut or move** — Compress the repeated recital of lengths 3, 4 and 4 into the caption of Figure B.
- **Revise** — Ask why the interval fails at n = 0 even though Nat.log2 has a value there. Refer back to the type distinction in Appendix A.

### [Page 192](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=192) · Binary intervals

- **Add** — State the binary comparison law n.log2 < k iff n < 2^k for positive n before applying it, with a proof or a precise local reference.
- **Cut or move** — Shorten the spoken interval bounds for 1023 and 1024 into two half-open intervals.
- **Revise** — In the doubling argument, show exactly how multiplying both endpoints by two shifts the exponents and preserves the strict upper inequality.

### [Page 193](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=193) · Register invariant

- **Add** — Put a two-line loop next to run and align the successive states for seeds zero and one on input 10.
- **Cut or move** — Move the unsigned-capacity takeaway above the appendix break, keeping the start of C visually distinct.
- **Revise** — Rewrite the induction step with a named tail length k and digit d. Exhibit the common run(tail,0) term before simplifying.

### [Page 194](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=194) · Pause and resume

- **Add** — Split 101 after the first bit and verify joinWords numerically, with suffix 01 retaining its leading zero.
- **Cut or move** — Replace the second verbal account of the suffix shift with this calculation.
- **Revise** — Explain why the shift depends on suffix length even when a leading zero leaves the suffix value unchanged. Connect resume to the fold law on p. 181.

### [Page 195](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=195) · Euclid’s construction

- **Add** — State a Lean equivalence between PrimeN and the earlier bounded divisor condition, using positivity for the divisor bound.
- **Cut or move** — Remove the second preview of the finite recognizer result so the prime argument begins sooner.
- **Revise** — Separate bounding a finite list from choosing a prime divisor of N! + 1. Emphasize that the latter number itself can be composite.

### [Page 196](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=196) · A prime divisor by descent

- **Add** — Display the negation of the divisor condition as an explicit witness d dividing n with d different from 1 and n.
- **Cut or move** — Cut the repeated preview of the factorial argument from the hint once the contradiction is visible on the next page.
- **Revise** — Explain why d cannot be zero and why excluding n makes the recursive argument smaller. Label exampleSix as a factorization without requiring primality of the factors.

### [Page 197](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=197) · Primes exceed every bound

- **Add** — Formalize the final finite-list conclusion by bounding entries with a list maximum initialized at zero, then applying beyond.
- **Cut or move** — Merge the “Infinitude of primes” paragraph with the takeaway. Preserve its empty-list case.
- **Revise** — Write out the divisible difference (N! + 1) − N! = 1 and indicate why the chosen order of subtraction is safe for naturals.

### [Page 198](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=198) · Weighted Pascal recursion

- **Add** — Prove that poly equals the stated finite sum and relate c to the earlier coefficient definition. Both are needed to identify the recursive objects.
- **Cut or move** — Replace the repeated explanation of the first two partial polynomials with an off-diagonal worked value H(3,2).
- **Revise** — Typeset the two coefficient contributions in the inductive step and track the powers of x and y separately. Keep the natural-number domain explicit.

### [Page 199](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=199) · The diagonal expansion

- **Add** — Give the row-sum specialization as a short corollary linking this c to the earlier Pascal row.
- **Cut or move** — Remove the repeated x = y = 1 observation from one of the two concluding paragraphs.
- **Revise** — State the general out-of-range claim before proving extend. Explain why the induction allows k to vary and how both predecessors lie outside their row.

### [Page 200](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=200) · Fibonacci addition

- **Add** — Place a two-row index strip for count(n) and F(n+1) above the addition formula, with a link to fibonacciCount on p. 202.
- **Cut or move** — Remove the second verbal description of the one-place shift when the strip is shown.
- **Revise** — Distinguish the combinatorial split from the algebraic induction. At n = 0 or m = 0, explain why no crossing object can occur.

### [Page 201](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=201) · Fibonacci squares

- **Add** — Draw the rectangle step from side lengths 2 and 3 to 3 and 5, with the added square shaded.
- **Cut or move** — Replace the second explanation of the seven-cell split with a small two-case tally.
- **Revise** — Write the product recurrence underlying squareSum explicitly. Handle the degenerate n = 0 rectangle and equal sides at n = 1 before calling a side shorter.

### [Page 202](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=202) · A shifted sequence and a deleted label

- **Add** — End E.3 with the chain from integer coefficient through natural count to F(n+1), giving the two relevant bridges.
- **Cut or move** — Clear the collision in Figure E.4. The lower labels and “New label” cover the caption. Allocate at least 80 points to the drawing in both print and SVG.
- **Revise** — State that closing the gap is injective only on surviving labels and refer to compress on the next page for the proof.

### [Page 203](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=203) · Compression on surviving labels

- **Add** — Work the boundary a = 0 explicitly. Both 0 and 1 map to 0 if the deleted label is retained.
- **Cut or move** — Condense the middle-label example after repairing the diagram on p. 202.
- **Revise** — Separate the range claim from the injectivity claim. Explain how the two mixed cases contradict the disjoint output ranges.

### [Page 204](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=204) · Finite pigeonholes

- **Add** — Name the induction input g(i) = closeGap(f(0),f(i+1)) and tabulate its new domain and range bounds.
- **Cut or move** — Move the longer implementation of pair into a labelled proof step to expose the shorter logical structure.
- **Revise** — Explain why the strict inequality between indices survives adding one and why Fin.ext turns equality of numerical labels into equality of states.

### [Page 205](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=205) · Binary orientation

- **Add** — Show 110, its reverse 011 and the weights assigned under both conventions in one alignment.
- **Cut or move** — Remove the answer 6 versus 3 from the introduction so the worked example still asks a question.
- **Revise** — Clarify that the two decoders agree directly and only the register bridge requires reversal. Trace how resume processes a final singleton.

### [Page 206](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=206) · The exponent adapter

- **Add** — Compute the adapter at base two and input 110. Compare 2^6 = 64 with 2^3 = 8 without reversal.
- **Cut or move** — Trim the generic closing paragraph about interfaces and retain the precise input-order requirement.
- **Revise** — Display the four rewrites in adapter on separate lines, making clear why reverseValue is used backwards and why two reversals cancel.

### [Page 207](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=207) · A repeated prefix state

- **Add** — Derive 2i ≤ 2n − 2 and i + j ≤ 2n − 1 from i < j ≤ n before the table.
- **Cut or move** — Remove the repeated qualitative impossibility statement once the quantitative goal is displayed.
- **Revise** — Specify that the n + 1 prefixes include the empty word. Show how Fin.isLt supplies the bound needed by finite and Fin.ext converts its answer.

### [Page 208](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=208) · The singleton recognizer

- **Add** — Use the one-state example to predict which of the empty word and 0 is wrong for each possible acceptance decision.
- **Cut or move** — Shorten the first hint to ask which missing hypothesis E.4 supplies.
- **Revise** — Keep the positive-state assumption visible beside the choice of q and distinguish disproving exact recognition from locating a bounded error.

### [Page 209](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=209) · The short-input theorem

- **Add** — Set out the two branches of the final decision. An accepting state gives a false positive on the longer block word, rejection a false negative on the shorter one.
- **Cut or move** — Merge the theorem recap and takeaway, which repeat the same point about quantifier order.
- **Revise** — Write the order explicitly as every transition, start and acceptance predicate followed by some word. Distinguish this existence proof from an executable search with decidable acceptance.

### [Page 210](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=210) · Verification and reading

- **Add** — Give the expected outcome of each command, the project subdirectory and one worked lookup from printed theorem to source and axiom report.
- **Cut or move** — Delete the inline copy of the three commands above the dedicated command block.
- **Revise** — Distinguish building, printing assumptions and replaying the kernel. Explain that checking a declaration does not by itself validate a modeling choice in prose.

### [Page 211](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=211) · Index A through F

- **Add** — Add conceptual entries such as “Adjacency matrix” (138), “Bipartition” (136) and “Closed set of vertices” (140).
- **Cut or move** — Remove initial articles from sort keys so “A generating function for tilings” is filed under generating functions.
- **Revise** — Differentiate the relation between vertices from the order on their components by linking to definitions on p. 131 and the order theorem on p. 133.

### [Page 212](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=212) · Index F through S

- **Add** — Add “Inclusion–exclusion” (112–115), “Minterm” (168) and “Mutual reachability” (131–133).
- **Cut or move** — Combine the two pigeonhole headings targeting p. 202 and keep the earlier general entry as a cross-reference.
- **Revise** — Distinguish the database join on p. 122 from the order-theoretic join on p. 129. Give both entries a common searchable term.

### [Page 213](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf#page=213) · Index S through W

- **Add** — Use the free space for “Transducer” (179), “Truth-table extensionality” (166) and “Weighted Pascal identity” (198).
- **Cut or move** — Move titles starting with “The” under their subject nouns, especially binomial theorem and merge cost.
- **Revise** — Point “Truncated subtraction” to the concrete failure on p. 191 as well as the introduction on p. 189. Add a link from “Strong induction” to the prime-divisor proof on p. 196.
