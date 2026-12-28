# Discrete Mathematics with Lean 4 · Editorial audit

[Reviewed PDF](https://github.com/AItoBit/math-books/blob/d92c705a9be1ab45a646d8ff0716c815f9280aba/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf) · [Lean source](https://github.com/AItoBit/math-books/blob/d92c705a9be1ab45a646d8ff0716c815f9280aba/MathBooks/Discrete.lean) · 253 pages · revision `d92c705`

A good first reading should end with a student able to vary a hypothesis and predict which part of the proof will fail. This edition already offers examples and solutions. Its most useful next step is to mark where a worked case ends and a general claim begins. Start with the corrections below.

## Correct a hint at the boundary of the model

On p. 117 only the success term can contribute to the mean of a bit. At p = 0 both products vanish. Check every claim about a nonzero term at each endpoint. Keep a second example outside the probability domain to show what algebra alone can establish.

## Separate proof directions and levels of generality

On p. 31 formalize the singleton argument that recovers injectivity. On p. 54 distinguish one failed search from a lower bound for all two-probe strategies. On p. 192 prove exclusion of longer nonroot cycles in addition to the two-vertex case.

## Make the diagrams carry the hypotheses

On p. 159 add arrowheads to the directed reports. The five edges and four degrees counted on p. 161 need a graph of their own. Move that example to the incidence lesson. On p. 145 name the column being determined, since that is the column that varies.

## Connect computational definitions to mathematical ones

On p. 114 derive the posterior from a valid table with positive denominators. On p. 239 prove the finite-sum interpretation of the recursive polynomial for every truncation index before specializing to the diagonal. Show how each formula is recovered by the recursion.

## Make the reference pages teach

Send the Bijection entry on p. 251 to the definition on p. 32 and retain p. 94 as an application. Write scope notes for the result on the current page. For instance, p. 31 needs a note on witnesses and injectivity instead of the matrix and diagonal arguments from later lessons.

## Worked replacement for p. 31

Suppose that taking images preserves intersections of all pairs of subsets. Choose x and z with f(x) = f(z). This common value belongs to the images of both singletons {x} and {z}. By preservation it belongs to the image of their intersection. Unpack that membership. The witness equals x because it lies in the first singleton and equals z because it lies in the second. Hence x = z. Give this argument its own Lean declaration beside fromBoth, which proves the other implication.

## Worked replacement for p. 117

A bit has value zero with weight 1 − p and value one with weight p. Multiply each value by its weight before adding. The first product vanishes for every p. The second is p and may vanish too. Thus the mean is p, including both endpoints. Since squaring either bit leaves it unchanged, the second moment is also p. Subtract the square of the mean to obtain p(1 − p). At p = 2 the expression becomes −2, a warning that these weights cannot define a probability law.

## A route to independent work

Start with the failed search on p. 54. Draw an adaptive depth-two query tree. Label its four possible transcripts and try to assign five different cuts to distinct transcripts. Next have students bound the leaves of a depth-k tree by induction and deduce the lower bound for every deterministic binary strategy. Finally compare that bound with the interval invariant on p. 53. State separately what the formal search theorem and the new counting theorem guarantee.

## Keep the repairs already made

The hint on p. 29 now tests the correct subset. The drawings on pp. 72, 162, 185, 193 and 242 resolve earlier print defects. The induction hint on p. 149 follows the recursive argument. The exactScan result on p. 214 connects the recognizer to balanced prefixes. Retain these improvements and check the same pages after the next reflow.

## Page register

The numbers below refer to physical pages of this PDF. These are editorial recommendations. The source edition is unchanged.

PDF SHA-256 `ee569da3ae98f356b18c6db0bf32ad33c60bcd8b8899443efd227fec01055222`

### Page 1 · Reading the cover illustration

- **Add** — Show row numbers 0 through 4 with the first few totals so readers can investigate doubling before the workshop.
- **Remove or move** — Move the software version to the verification page if the totals need room.
- **Revise** — Connect the highlighted 1 and 3 to the 4 they produce, letting the two edges identify the parents without relying on color.

### Page 2 · Contents and routes

- **Add** — Add a separate workshop entry for page 5 and a short key to the R suffix used for cumulative problems.
- **Remove or move** — Remove the link back to Contents from this page’s own footer.
- **Revise** — Include the first pages of A, B and C as subentries and give the extensions a second level of navigation.

### Page 3 · Reading a Lean proof

- **Add** — Pair a proposition such as 2 < 5 with its Boolean decision and identify which expression can appear as a proof goal.
- **Remove or move** — Move the list operations into a small lookup box for later reference.
- **Revise** — Introduce ↔ by naming the two directions and use contrasting typography for a command, its input and the resulting goal.

### Page 4 · First build and study routes

- **Add** — Show the expected successful build message and identify the standalone archive separately from the repository instructions on page 5.
- **Remove or move** — Cut the second instruction to open the project and find pack.
- **Revise** — Break the computing route into milestones and attach a page number to each. Explain what E.6 establishes before sending readers there.

### Page 5 · Six starting points

- **Add** — Turn the Boolean comparison into a runnable example showing the equality law that connects the result to evidence.
- **Remove or move** — Move the repository build command beside the archive command on page 4 and label their different working directories.
- **Revise** — Clarify the swap experiment. A true Q cannot supply a false P. That assignment cannot itself provide the original pair either.

### Page 6 · A gate controlled by a scan

- **Add** — Add a key equating 0 with false and 1 with true. Ask readers to identify the row for an open gate without a scan.
- **Remove or move** — Trim the generic question about broken promises and begin with the concrete gate rule.
- **Revise** — Place a symbol beside the failing row so it remains visible in grayscale, and identify P as scan and Q as opening.

### Page 7 · Two interfaces to a proof

- **Add** — Write the types of h.1 and h.2 beside the reverse construction and show how Lean groups consecutive arrows to the right.
- **Remove or move** — Remove the second full truth table or merge it with the highlighted table on page 6.
- **Revise** — Refer to the runnable pack proof on page 4 and mark where the pair is built and split.

### Page 8 · Vacuity and keeping an assumption

- **Add** — Bring the explanation of False.elim from page 9 alongside emptyPremise and explain what omega discharges.
- **Remove or move** — Move the first exercise solution so the two answers can be read together.
- **Revise** — Keep the two roles of p visible in the proof of keepInput. Label one occurrence as evidence for P and the other as input to f.

### Page 9 · Converse and sensor policy

- **Add** — Display E → S ∧ T and S ∧ T → E beside the two sentences that produce them.
- **Remove or move** — Cut the paragraph titled Testing the converse, which repeats the solution immediately above it.
- **Revise** — Use one ticket scenario throughout the introduction. Distinguish ticket possession from an actual scan if the example changes between pages.

### Page 10 · Which sensor clause is needed

- **Add** — Compare two assignments with both checks true and opposite exposure readings. Ask which one satisfies both clauses.
- **Remove or move** — Remove the directive to keep both checks true in the second hint, since the prompt already supplies that information.
- **Revise** — Label h.1 in interlock and h.2 in diagnose by their roles as necessary and sufficient conditions.

### Page 11 · A minimal safety rule

- **Add** — Give the weaker Lean statement taking only E → S ∧ T and the reported fault, then derive interlock from it.
- **Remove or move** — Combine the two idle-instrument descriptions with the example on page 10.
- **Revise** — Clarify that the existing interlock declaration assumes the whole policy even though its proof uses a single projection. Mark the difference between assumption and use.

### Page 12 · Distribution and absorption

- **Add** — Decode the first rintro pattern by showing the two resulting contexts and the shared evidence p.
- **Remove or move** — Move the explanation of how to follow a disjunction from page 13 beside the distribution proof.
- **Revise** — Explain how the eliminator for a disjunction combines id and And.left in absorb, and name the input accepted by each function.

### Page 13 · Excluded middle in one direction

- **Add** — Formalize the substitution Q = P yielding ¬P ∨ P from the unrestricted clause translation. Identify the direction that gives it.
- **Remove or move** — Remove the repeated assertion that the domain belongs to the claim.
- **Revise** — Write the two versions of x < 3 with explicit binders over Nat and Fin 3, using x.val for the latter.

### Page 14 · Opening an existential

- **Add** — Bring the three arithmetic checks for 13 from page 15 into the worked example before invoking decide.
- **Remove or move** — Move the question about constructors in Exercise 1.4.1 into a one-sentence definition of Empty.
- **Revise** — Explain how obtain unpacks the same two pieces of data that the forward proof constructed with angle brackets.

### Page 15 · One witness or two

- **Add** — Use 0 and 1 as explicit witnesses to evenness and oddness and point ahead to incompatible on page 21 for disjointness.
- **Remove or move** — Move the least-integer discussion to the domain comparison on page 13.
- **Revise** — Make the critical premise of sameObject visible by applying the universal implication at the very witness chosen by the existential.

### Page 16 · A diagonal of Boolean values

- **Add** — Display the equality chain false = y = true and underline the equality reversed by symm.
- **Remove or move** — Cut the final clause about a row chosen after the argument is written. The order of binders already makes this precise.
- **Revise** — Explain that Bool supplies the row and column values while the table entries report whether equality holds.

### Page 17 · The second player’s response

- **Add** — Add the quantifier strings for both orders of the response game beside the problem and identify the choice that may depend on n.
- **Remove or move** — Remove the paragraph reconstructing the diagonal table already printed on page 16.
- **Revise** — Use the request 5 example before the general proof, then explain why the same choice n = m defeats every announced response.

### Page 18 · Resolution and the missing log

- **Add** — Display modus ponens and modus tollens in symbolic form and identify the rule needed in the first exercise.
- **Remove or move** — Move the two intermediate disjunctions from page 19 beside the compact proof of logging.
- **Revise** — Explain why G ∨ G reduces to G by either branch and how the first case split may terminate without inspecting the other premise.

### Page 19 · Following a submitted file

- **Add** — Write the rule for the file example with a universal quantifier, then specialize it to the file identified in the failure report.
- **Remove or move** — Move the parity introduction onto the next page beside EvenN and OddN.
- **Revise** — Explain how the proof of item reuses the same witness when changing its certificate from a failed check to a flag.

### Page 20 · Building an even sum

- **Add** — Use two highlighted pairs plus two single units to show how the extra pair arises in the new witness.
- **Remove or move** — Move the formula for a + b + 1 from the opening paragraph into the lemma so readers can derive it first.
- **Revise** — Distinguish the existential conclusion of oddPair from the numerical identity checked separately in pairExample.

### Page 21 · Subtraction of even witnesses

- **Add** — Give a short example with m = 6 and m + n = 10, identifying the two multipliers and the new witness.
- **Remove or move** — Remove the repeated computation of 21 once it has been explained on page 20.
- **Revise** — Link the inequality a ≤ b to the order line in cancelEven. Explain where natural subtraction could otherwise hide an invalid calculation.

### Page 22 · Half-open intervals

- **Add** — Provide a key for filled and open dots and identify the dashed segment as the beginning of the next interval.
- **Remove or move** — Trim the general advice about proof strategies in favor of a direct question about the boundary at 4.
- **Revise** — Supply the two-remainder division fact used in existence or give a precise pointer to its proof before splitUnique.

### Page 23 · Using uniqueness at 37

- **Add** — Demonstrate how to apply splitUnique at 37 and compare the resulting witness with the independently verified candidate 18.
- **Remove or move** — Cut the duplicate order argument once the general uniqueness theorem is used.
- **Revise** — Mark exactly which endpoint changes in Exercise 1.8.1 and show the two closed intervals witnessing overlap at 2 in the answer.

### Page 24 · Boundary cases and signal reports

- **Add** — Give one sample row of Figure 1.R in words, naming both the presence and exclusion clauses of One.
- **Remove or move** — Move the two endpoint examples back into the corresponding interval solutions on page 23.
- **Revise** — Introduce the detector rule before showing its table. Rename the review to indicate that the inference uses two adjacent reports.

### Page 25 · Closing the detector triangle

- **Add** — Draw the two edges AB and BC, with the closing edge CA set apart for Exercise 1.R.1.
- **Remove or move** — Move the triangle solution to the spare space on page 26 so readers can attempt both questions unaided.
- **Revise** — Distinguish eqv.mp and eqv.mpr by naming their source and target endpoints in the two cases.

### Page 26 · Reconstructing the hidden signal

- **Add** — State the combined equivalence between A ↔ C and the existence of B with both reports, and give the short Lean proof joining endpoints and reconstruct.
- **Remove or move** — Replace the repeated sensor scope note with the exact use of excluded middle here.
- **Revise** — Give a forward reference defining bipartite graphs before invoking that connection in the final paragraph.

### Page 27 · Sets and streams

- **Add** — Label the alternating entries with subscripts and give the page of the recovery theorem, 42, as the destination of the opening question.
- **Remove or move** — Remove the promise to follow an ID unless the same identifier appears in the later examples.
- **Revise** — Explain that changing the codomain from Prop to Nat turns a predicate into a numerical function.

### Page 28 · Equality of membership predicates

- **Add** — Insert a dictionary for x ∈ S, S ⊆ T and S ∈ power T, including the type of each argument.
- **Remove or move** — Move Exercise 2.1.1 beside the second problem on the next page.
- **Revise** — Display the passage from pointwise equivalence to equality of propositions to equality of functions as two labeled steps, naming propext and funext.

### Page 29 · A set belongs to its power set

- **Add** — Use two boxes to separate the types of ordinary elements and candidate subsets in the proof of powerOrder.
- **Remove or move** — Move the three-by-five grid to the matrix introduction, where a picture could support the indexing example.
- **Revise** — Keep the correct forward hint and unpack h S explicitly as a function taking S ⊆ S to S ⊆ T.

### Page 30 · Images and preimages

- **Add** — Sketch true and false as separate inputs with arrows to the same output 0. Use the picture to identify the two witnesses.
- **Remove or move** — Defer union and difference to a lesson using them. Only intersection is needed for preMeet.
- **Revise** — Write U (f x) ∧ V (f x) as the common expansion explaining why rfl suffices.

### Page 31 · When images preserve intersection

- **Add** — Give a Lean declaration for the singleton argument deriving injectivity from preservation for every pair of subsets.
- **Remove or move** — Cut the full retelling of the Boolean collision already demonstrated on page 30.
- **Revise** — Label fromBoth as the implication that assumes injectivity and join it to the new converse in an explicit equivalence.

### Page 32 · Left and right inverses

- **Add** — Include a second table column for subtracting one first and then adding one, with 0 mapping to 1.
- **Remove or move** — Trim the repeated guidance about order of evaluation in favor of a diagram of the two domains.
- **Revise** — Clarify that the reverse composite fails to fix 0 and identify the starting set for each composite in the diagram.

### Page 33 · Recovering a shifted input

- **Add** — Give a key to calc explaining how each underscore repeats the previous right side and why symm starts the chain on page 32.
- **Remove or move** — Cut the tautology about a preimage belonging to the domain from Solution 2.3.1.
- **Revise** — Explain how shifting by three generalizes shifting by one. Identify all three missing outputs.

### Page 34 · Freedom outside the image

- **Add** — Show the two left inverses at 0 and 3 side by side, making the difference at an unreachable input visible.
- **Remove or move** — Combine the repeated shift commentary and takeaway into one comparison before introducing sequences.
- **Revise** — Define the summation range by 0 ≤ i < n. This avoids treating n − 1 as a valid last index when natural subtraction truncates.

### Page 35 · Splitting a finite prefix

- **Add** — Bring the computation 8 + 42 from page 36 into the arithmetic example and label the suffix indices 0, 1, 2.
- **Remove or move** — Move the constant-sequence solution beside the odd-square argument so readers can compare their induction steps.
- **Revise** — Mark m as fixed and n as the induction variable. Label the rearrangement performed by Nat.add_assoc.

### Page 36 · Constructing a diagonal predicate

- **Add** — Place a small membership grid beside the definition of diagonal and identify the row and column selected simultaneously.
- **Remove or move** — Move the square-growth example next to the diagram on page 70, with a pointer from oddSquares.
- **Revise** — Replace the language of choosing a membership decision by taking the negation of F x x. The construction requires no decision procedure.

### Page 37 · The contradiction in Cantor’s proof

- **Add** — Write P for F d d and expand why a proof of P yields its own refutation. Apply the other direction only after establishing ¬P.
- **Remove or move** — Move the initial-segment discussion on page 38 beside initialSegments.
- **Revise** — Explain the passage from equal functions to equivalent propositions through congrFun followed by Iff.of_eq.

### Page 38 · Doubling and the even naturals

- **Add** — Annotate the three conjuncts in evens as landing in the target, covering every target and preventing repetitions.
- **Remove or move** — Cut the second verbal recital of these checks once the code is labeled.
- **Revise** — Expand the Eq.mp step in singletonInj to show how the equality at a transports the proof of a = a into a = b.

### Page 39 · Composition in row order

- **Add** — Introduce the letters e, f, g and h in a labeled display for N alongside a, b, c and d for M.
- **Remove or move** — Move the coefficient derivation on page 41 here instead of presenting it after the exercises.
- **Revise** — Illustrate the two paths contributing to ae + bg and identify which intermediate coordinate each path uses.

### Page 40 · The order of two matrix actions

- **Add** — Write the square of the update matrix explicitly and connect the pair (8, 5) to the Fibonacci recurrence.
- **Remove or move** — Move the swap-and-projection solution beside the tests on page 41.
- **Revise** — Tell readers how the distinguishing input (1, 0) demonstrates unequal actions and how the formal proof instead compares the matrix entries directly.

### Page 41 · Reading columns and stream positions

- **Add** — State the four entry equalities extracted by the two tests and identify the pairs consumed by the two obtain commands.
- **Remove or move** — Remove the repeated product expansion once it appears on page 39.
- **Revise** — Connect the symbols L and R in Figure 2.R to p.1 and p.2 in the upcoming definition of weave.

### Page 42 · Recovering both streams

- **Add** — Explain that Prod.ext creates two function equalities and funext then reduces each to a pointwise calculation.
- **Remove or move** — Trim the first hint to a reference to the left-inverse theorem so students still choose the recovering function.
- **Revise** — Print the namespace S2_R beside recover to distinguish this result from S2_3.recover on page 32.

### Page 43 · Replaying an arbitrary recording

- **Add** — Combine injective with the preimage separate s and its certificate replay s in a single bijectivity declaration.
- **Remove or move** — Move the first four numeric readings to the earlier example with positions 18 and 19.
- **Revise** — Use a two-way diagram labeling which composite acts on pairs of streams and which acts on single recordings.

### Page 44 · Two different kinds of search

- **Add** — Give the colored grid a key distinguishing remaining cuts, probes and discarded positions. Label the answers to probes 11, 13 and 12.
- **Remove or move** — Cut the repeated termination argument about deleting the first element.
- **Revise** — Revise the preview of binary search. Theorem correct on page 53 proves the result under a supplied round budget. A separate count would certify the actual cost.

### Page 45 · Contract of linear search

- **Add** — Include the membership rule for a list with head x and tail xs. A key k occurs iff k = x or k ∈ xs.
- **Remove or move** — Move the empty-input discussion from page 46 beside the base case.
- **Revise** — Replace the reference to evaluating both definitions with two calls to scan. The displayed equality checks Boolean results.

### Page 46 · Failure and concatenation

- **Add** — Show that the false case of miss closes immediately after splitting on the Boolean result and identify where the true case contradicts absence.
- **Remove or move** — Move the shaded-cell explanation to the binary-search figure on page 44.
- **Revise** — Label the three separate rewrites by scanSpec in chunks, distinguishing the whole list from each of its two pieces.

### Page 47 · Growth bounds with witnesses

- **Add** — Place the order of quantifiers in Bound beside the witness game on page 16. Mark the constants chosen before the input.
- **Remove or move** — Cut the second reminder that the order of choices matters.
- **Revise** — Use unequal thresholds in a short example. Explain why the larger threshold is selected while the two multipliers are multiplied.

### Page 48 · Absorbing a fixed startup cost

- **Add** — Compare c = 8, N = 24 with c = 9, N = 12 by checking the boundary values in a table.
- **Remove or move** — Shorten the first hint to ask which quantities are added and which must hold simultaneously.
- **Revise** — Explain that the second conjunct of startup establishes the precise cutoff, while the first asserts existence of some bound.

### Page 49 · A positive constant at zero

- **Add** — Use c = n + 1 in the pointwise example so even n = 0 receives a positive multiplier as required by Bound.
- **Remove or move** — Remove the second repetition of the challenge n = c + N + 1 in the reverse estimate.
- **Revise** — Align scan and cost branch by branch and state the proof needed to connect their answers to a single instrumented search.

### Page 50 · Counting each comparison

- **Add** — Show the two recursive cases in a table with columns for the head comparison, tail call and total cost.
- **Remove or move** — Move the singleton comparison from page 51 to the empty and nonempty base examples here.
- **Revise** — Decode split and the following tactic combinator so readers can identify which inequality omega proves in each case.

### Page 51 · A maximum at every length

- **Add** — Combine upper and tight into one worst-case statement with an arbitrary length-n input and an attaining example. Include n = 0.
- **Remove or move** — Trim the repeated contrast between late success and complete failure once the two length-three lists have established it.
- **Revise** — Separate the universal choice k + 1 from the particular repeated value 8 for key 7.

### Page 52 · Closed intervals in binary search

- **Add** — Add a column to the trace counting the remaining candidates and a five-candidate example showing rounding.
- **Remove or move** — Remove the ambiguous wording about two to the power k minus one.
- **Revise** — Write the bound as 2^(k − 1) and state that the test is nonincreasing under false < true. Explain why seek still probes a singleton if rounds remain.

### Page 53 · A changing interval in the induction

- **Add** — Bring the two width calculations from page 54 next to their use in the proof. Include a separate line for the singleton case.
- **Remove or move** — Replace the repeated three-probe narrative with a reference to Figure 3.R and one worked inequality.
- **Revise** — Explain generalizing l r by spelling out the hypothesis for an arbitrary smaller interval containing the same cut.

### Page 54 · Two probes and four leaves

- **Add** — Draw the decision tree on [0, 4], highlighting the leaf shared by cuts 0 and 1 under seek.
- **Remove or move** — Cut the duplicated reminder about a fixed probe budget in the scope line.
- **Revise** — Separate the specific counterexample insufficient from the general lower bound. Specify deterministic adaptive tests and formalize the limit of four leaves before claiming coverage for every strategy.

### Page 55 · Two periodic schedules

- **Add** — Label both rows with their clock conditions and mark the first period as 0 ≤ t < 35. State why the highlighted 17 matters.
- **Remove or move** — Remove the repeated observation that a divisibility witness makes sense for zero.
- **Revise** — Use a common horizontal time scale or label the rows as separate lists of event times. Define d ∣ n as filling all trays without gaps.

### Page 56 · Combining multiplication witnesses

- **Add** — Explain that ac_rfl regroups products and sums after distribution. Label r × u + s × v as the new witness.
- **Remove or move** — Move the numerical check using 402 items from page 57 beside trays.
- **Revise** — Distinguish the claim that six divides the total from the explicit tray count 67, which a separate equality would certify directly.

### Page 57 · Whole turns and positive moduli

- **Add** — Show 17 = 5 × 3 + 2 before and after two full turns, identifying the changed quotient.
- **Remove or move** — Move the early clock coincidences next to the diagram on page 55 and shorten the inventory recap.
- **Revise** — Explain why _hm is unused in revolutions. The physical clock has positive size, while Lean defines a remainder even for modulus zero.

### Page 58 · Bounds from bit length

- **Add** — Bring the weights from page 59 into the example, aligned above the four Boolean entries. Circle the three weights selected.
- **Remove or move** — Move Solution 4.2.1 to face the padding proof so the practice prompts stay together.
- **Revise** — Use the implication from v < 2ᵏ to v ≤ 2ᵏ − 1. Calling the latter the maximum also requires showing attainment.

### Page 59 · Padding and a finite divisor test

- **Add** — Justify the restricted search. If p > 0 and p = dk then both factors are positive and d ≤ p.
- **Remove or move** — Remove the duplicate account of reversing the bit order once the weights appear beside the example.
- **Revise** — Show how appending a zero and prepending a zero act on the same word. Give both the lists and their numerical values.

### Page 60 · The gcd as a universal property

- **Add** — Arrange 84, 30, 24, 6 and 0 as successive input pairs, showing which quantity decreases and which common divisors persist.
- **Remove or move** — Move the Euclidean-step paragraph from page 61 into the proof of common.
- **Revise** — Name Nat.dvd_gcd as the imported reverse implication. Explain why the zero case and the decreasing remainders complete the mathematical argument.

### Page 61 · Mutual divisibility and congruence

- **Add** — Give the short proof that mutual divisibility forces equality over Nat, treating zero separately before using order on positive inputs.
- **Remove or move** — Cut the paragraph repeating the complete divisor test of 13 from page 60.
- **Revise** — Use “step” for one six-stop advance and “revolution” for fifteen stops. The five-step period then has a clear meaning.

### Page 62 · All successful wheel times

- **Add** — Put the integer equation 6x − 9 = 15k beside arrival and show how the five possible residues exhaust all natural x.
- **Remove or move** — Remove the repeat of the position list below Figure 4.4 by referring back to the row for the first five steps.
- **Revise** — Identify the direction of arrival used in each exercise and explain how .mpr handles the distant-time example.

### Page 63 · From a dial to memory banks

- **Add** — Show the unreduced word address base + stride × lane before the table. Mark one repeated pair of lanes with a bracket.
- **Remove or move** — Remove the prose recitation of both complete rows of bank numbers.
- **Revise** — Explain that each bullet in the Same bank row joins two lane indices. The bank identifier belongs to the row immediately above.

### Page 64 · Two collision periods

- **Add** — Show how adding a complementary residue cancels the shared base and display 3 × 3 = 8 + 1 in the next step.
- **Remove or move** — Move the solution for stride two next to the restricted-index result on page 65.
- **Revise** — Label the point where ordering i ≤ j protects the subtraction and the point where a factor of two changes the modulus.

### Page 65 · Recovering lane indices

- **Add** — Use a two-column table comparing the domain of distinct with the unrestricted domain of spread. Test the pair 0 and 8 explicitly.
- **Remove or move** — Cut the repeated list of all eight bank labels already shown in Figure 4.5.
- **Revise** — Introduce RoundTrip by mapping the encoder and decoder to the left-inverse law of Section 2.3.

### Page 66 · Reversing two conversions

- **Add** — Demonstrate how unique follows immediately by instantiating S2_3.recover with enc, dec and the round-trip hypothesis.
- **Remove or move** — Remove the repeated calculation after giving the earlier proof a precise cross-reference.
- **Revise** — Draw the A to B to C path for layers and place the two inverse arrows underneath it. Label the intermediate value returned by v.

### Page 67 · Unused outputs and synchronized clocks

- **Add** — Expand 5q ≡ 1 modulo 7 into 15q ≡ 3 and then q ≡ 3 by removing 14q.
- **Remove or move** — Cut the recap of toggling one bit, which was already proved by cases on page 66.
- **Revise** — State that spare rules out any right inverse for this encoder. The takeaway currently suggests an additional inverse could cover unreachable pairs.

### Page 68 · The first meeting

- **Add** — Display the candidate t = 35q + 17 with q = 0 singled out and show why larger q cannot produce an earlier meeting.
- **Remove or move** — Move Solution 4.R.1 beside the next solution to reserve space for independent work.
- **Revise** — Replace the vague hint about distinct residues with a question about the quotient of a time strictly below 35.

### Page 69 · The least positive gap

- **Add** — Give a compatible pair of clock readings of periods four and six and an incompatible pair. Compare their parity before searching.
- **Remove or move** — Move the repeated list of four candidate times back to the derivation of simultaneous.
- **Revise** — Write that 12 is the least common multiple of 4 and 6, smaller than their product 24. A shared period need not imply a meeting.

### Page 70 · The corner of a growing square

- **Add** — Link the nine original cells, six strip cells and single corner to the equation 3² + 7 = 4² directly on the figure.
- **Remove or move** — Cut the repeated verbal count below the introductory picture.
- **Revise** — Explain how odds and the earlier total encode the same sum and state a bridge lemma that would let readers transfer oddSquares.

### Page 71 · Counting a concentric border

- **Add** — Bring the distinction from page 72 into the answer itself. The concentric rings add 36 and 44 tiles as the side grows through ten.
- **Remove or move** — Move the four increments 17, 19, 21 and 23 into a separate corner-aligned calculation.
- **Revise** — Identify border as a check of the area difference. Its type contains no information about how the squares are positioned.

### Page 72 · Changing the induction step

- **Add** — Put n = 0 beside the two-step formula as its smallest test. Then contrast adding two terms with the three-step descent in Section 5.2.
- **Remove or move** — Move the two geometric expansions beside the previous worked problem.
- **Revise** — Label each horizontal chain of Figure 5.2 with its remainder modulo three and identify the initial witnesses as the independent starting cases.

### Page 73 · Using strong induction at n − 3

- **Add** — Identify the two arguments supplied to ih separately, namely n − 3 < n and 8 ≤ n − 3. Work them out at n = 11.
- **Remove or move** — Remove the sentence implying the witness of order47 stores a pair. Only the small-pack count is quantified.
- **Revise** — Show which pack count becomes a + 1 when reconstructing the original target.

### Page 74 · Descent and the final gap

- **Add** — Combine gap and allLarge in an explicit statement that seven is unattainable and every greater total is attainable.
- **Remove or move** — Remove the second full case split for seven in the paragraph about the last failure.
- **Revise** — Explain how the least-witness hint and the induction proof express the same obstruction. A smaller witness would contradict the first possible failure.

### Page 75 · Structure of an uneven tree

- **Add** — Draw the uneven example and its mirror side by side, marking three tips and two forks on each.
- **Remove or move** — Cut the paragraph that gives the surplus argument immediately before repeating it in the proof.
- **Revise** — Label the two induction hypotheses with their respective children. Explain why a tip is a whole tree and no empty constructor occurs.

### Page 76 · Twice mirrored trees

- **Add** — Display the intermediate fork after one swap and the restored fork after two, with ha and hb attached to the appropriate subtrees.
- **Remove or move** — Move the warning about unary nodes beside balance, where the tip relation depends on fullness.
- **Revise** — Define the leading bit as the head of the stored list when introducing low-first exponents.

### Page 77 · Repeated squaring by bit list

- **Add** — Add a nonpalindromic trace such as [false, true], whose exponent is two. Reversing the bits changes it to one.
- **Remove or move** — Trim the first trace of exponent five because the worked example repeats it.
- **Revise** — Write x^(n + n) explicitly and identify let y as the shared recursive result. The theorem powerSpec checks the returned value.

### Page 78 · Multiplication cost of exponentiation

- **Add** — Define an operation counter for power and prove it equals the list length plus the number of true bits.
- **Remove or move** — Cut the second recital of the product law once the three calls have been rewritten.
- **Revise** — Separate the five-multiplication count in the chosen model from the equality proved by product. Explain how padding changes this count while preserving the answer.

### Page 79 · The invariant and the variant

- **Add** — Label n as the decreasing quantity and a + 3n as the preserved quantity in the table headings.
- **Remove or move** — Remove the prose enumeration of the same four states already visible in Figure 5.5.
- **Revise** — Write the induction hypothesis with its explicit universal quantifier over the accumulator, then instantiate it at a + 3.

### Page 80 · Restarting and recovering a loop

- **Add** — Give a Lean check that one step from 3 and two steps from 0 both yield 6, demonstrating the need for equal lengths.
- **Remove or move** — Move the repeated trace of 19 alongside traceValue on page 79.
- **Revise** — Point to the two substitutions in recover and name the identical additive term that allows cancellation without natural subtraction.

### Page 81 · Stack conventions and suffixes

- **Add** — Label Figure 5.R with the expression 2 + (3 + 5), initial stack [9] and empty continuation. Identify where the second subtree starts.
- **Remove or move** — Merge the repeated descriptions of pushing a literal and adding operands.
- **Revise** — State precisely when the original stack is preserved. The compiled expression leaves its result above it before the suffix runs, and the suffix can consume entries.

### Page 82 · The compiler simulation

- **Add** — Expand the plus case into three intermediate execution equations, showing the suffix passed to hx and the stack passed to hy.
- **Remove or move** — Move the closed-program solution beside the swap argument on page 83.
- **Revise** — Define none as the addition instruction before discussing missing operands. A short stack is handled by addTop and is separate from the instruction encoding.

### Page 83 · Swapping subexpressions safely

- **Add** — Use a nonempty example with stack [9] and suffix [none]. Both expression orders produce 10 above 9 before the suffix leaves [19].
- **Remove or move** — Cut the repeated empty-stack trace after comparing it with Figure 5.R.
- **Revise** — Identify the equality requiring commutativity in swap. Label subtraction as a hypothetical language extension since Expr currently has only literals and sums.

### Page 84 · Counting paths and list entries

- **Add** — Give the lists of fabric and cut labels for one concrete grid, then repeat a fabric to compare the number of occurrences with distinct pairs.
- **Remove or move** — Remove the repeated instructions to check order, repetition and empty choices.
- **Revise** — Restrict the caption to complete root-to-leaf paths. Shorter paths encode prefixes, while exactly four complete paths represent two-bit masks.

### Page 85 · 6.1 · Counting list positions

- **Add** — Label xs as fabrics and ys as cuts above gridSize. The expression grid ys xs takes the cut list first, while each output pair starts with a fabric.
- **Remove or move** — Move the noCuts solution beside exchange on page 86.
- **Revise** — In the first hint replace “second length” with “cut count” to avoid confusion about argument order.

### Page 86 · 6.1–6.2 · Exchanging the lists

- **Add** — Compare the first two outputs after switching stages, (1,4) and (1,7), with the original first row. Both coordinates and traversal order change.
- **Remove or move** — Move “Where ten comes from” to the committee recurrence on page 89.
- **Revise** — Use the existing unequal-row example to ask which extra choice the incorrect product counts, then transition to occupancies.

### Page 87 · 6.2 · Strict surplus

- **Add** — Trace overflow on [4,3,7,5,4] at capacity four. Discarding the first two entries raises the surplus from three to four.
- **Remove or move** — Move the alternative induction hint below the main solution so the reader tries contraposition first.
- **Revise** — Explain that the witness x is a load. An implementation returning a server number needs an index too.

### Page 88 · 6.2 · Capacity and sharpness

- **Add** — Contrast [4,3,3,2] with the exact fit. The same total permits an overload as well as a balanced assignment.
- **Remove or move** — Cut the repeated twelve-versus-thirteen explanation already given on page 86, retaining the empty-list boundary.
- **Revise** — Turn the 23-job sharpness example into a checked witness with length five, sum 23 and every load at most five.

### Page 89 · 6.3 · Roles and committees

- **Add** — Label the two summands in choose with “includes the distinguished candidate” and “excludes the distinguished candidate.”
- **Remove or move** — Drop the six-item enumeration in the paragraph because the table already gives every ordering.
- **Revise** — Explain why the empty committee counts once and how fact counts arrangements of the members of a fixed committee.

### Page 90 · 6.3 · Ordering factor

- **Add** — Display the algebraic step combining the two Pascal summands with the additive shift identity. Make cancellation of the forbidden repeats visible.
- **Remove or move** — Move the marked-person interpretation from page 91 to just before the local lemma.
- **Revise** — Use the additive equation throughout so the proof covers k greater than n without appealing to subtraction on naturals.

### Page 91 · 6.3 · Impossible committees

- **Add** — Prove positivity of fact by induction, then combine it with orders and tooMany to verify the new claim about impossible committees in Lean.
- **Remove or move** — Bring Exercise 6.3.1 here so both boundary questions precede their answers.
- **Revise** — End by deriving C(n,n) = 1 from fullOrder, orders and the same positivity argument.

### Page 92 · 6.4 · Prefixes of Pascal rows

- **Add** — Explain why c has the same initial conditions and recurrence as choose in §6.3, or reuse that definition.
- **Remove or move** — Cut the repeated description of the inclusive endpoint after retaining the numerical prefix through two.
- **Revise** — Change “a term x” to “a term of degree k” and label the two contributions by degrees k−1 and k for k positive.

### Page 93 · 6.4 · Beyond the diagonal

- **Add** — Show the first out-of-range entry in row four as the sum of the two zero entries at indices four and five in row three.
- **Remove or move** — Bring the worked prefix example from page 94 beside the small-subsets computation.
- **Revise** — Explain the need for generalizing k. The induction hypothesis must be applied at two distinct column indices.

### Page 94 · 6.4–6.5 · Zeros and empty trays

- **Add** — Bridge the two topics by asking why selecting b separator positions from n + b slots always gives an in-range coefficient.
- **Remove or move** — Move the compulsory-tile paragraph next to Exercise 6.5.1 so missing tiles do not distract from the unrestricted problem.
- **Revise** — Link the polynomial evaluation at one to the later proof of the two-variable binomial theorem.

### Page 95 · 6.5 · Counting separator words

- **Add** — Work the split ways(2,1) = ways(1,1) + ways(2,0) = 3 and label each branch by its first symbol.
- **Remove or move** — Reuse outside from page 93 after unifying the coefficient definitions, removing the local duplicate beyond.
- **Revise** — Identify which induction hypothesis reduces the tile count and which reduces the bar count in the final branch.

### Page 96 · 6.5 · Positive occupancies

- **Add** — Show the six reduced triples beside their restored positive triples and link reduced to reserveThree on page 99.
- **Remove or move** — Move the empty-middle-tray paragraph beside the encoder on page 97.
- **Revise** — Use t for the number of trays in the takeaway so that b continues to count bars. Explain why ways 2 2 counts three trays.

### Page 97 · 6.5 · Decoding tray counts

- **Add** — Trace the word bar, tile, bar from right to left, starting at (0,[]) and ending at (0,[1,0]).
- **Remove or move** — Move the verbal catalogue of permitted bars into a caption for that trace.
- **Revise** — Clarify that the recursive call decodes the suffix first. The first symbol in the input is therefore the last operation applied to the counts.

### Page 98 · 6.5 · Two inverse maps

- **Add** — Apply inventory to the decoded word and substitute recoverWord to derive the reverse count implications explicitly.
- **Remove or move** — Move the single-tile identity called step outside the long final proof and explain it before case analysis.
- **Revise** — Identify which round trip rules out collisions of allocations and which guarantees that every Boolean word has a preimage.

### Page 99 · 6.5 · Undoing the reservation

- **Add** — Use the open lower half for an explicit failure of recovery on (0,2,3). Natural subtraction fixes zero and restoration then creates an unwanted tile.
- **Remove or move** — Move the repeated counting conclusion into a short reference to page 96.
- **Revise** — Split the two clauses of reserveThree visually and identify which triple is the input in each direction.

### Page 100 · 6.5 · Any number of trays

- **Add** — Give the zero-tray example explicitly. Only the empty list can have length zero, so both specifications require n = 0 in that case.
- **Remove or move** — Remove the overloaded b in the three-coordinate example by changing its middle coordinate to y.
- **Revise** — Explain the shift in convention from ways. For t positive trays the earlier formula uses t−1 bars.

### Page 101 · 6.5 · The inverse on positive lists

- **Add** — Spell out the equation sum(release xs) + b = n + b and show the cancellation before naming Nat.add_right_cancel.
- **Remove or move** — Move the warning about the predecessor of zero beside the proof of inv, where positivity first matters.
- **Revise** — Separate the established bijection from an enumerative corollary linking positive lists of length b to ways n (b−1) when b is positive.

### Page 102 · 6.6 · Membership versus length

- **Add** — Read one Boolean word first as separators and then as selected positions to connect the two encodings.
- **Remove or move** — Move Exercise 6.6.1 beside the filter exercise on page 103 so the questions can be compared.
- **Revise** — Call the length-one outputs the two singleton lists [false] and [true]. Label the two directions of generated as soundness and coverage.

### Page 103 · 6.6 · Filtered masks

- **Add** — List the accepted masks 0111, 1011, 1101 and 1110 and mark each omitted position.
- **Remove or move** — Remove “Why no mask repeats” here, since page 104 immediately supplies the same proof.
- **Revise** — State explicitly that the counting argument needs coverage. A list of the expected length can duplicate one word while omitting another.

### Page 104 · 6.6 · Two disjoint blocks

- **Add** — Demonstrate failure with equal prefixes and the same singleton family on both sides, then specialize distinctBlocks to false and true.
- **Remove or move** — Move the general lemma before uniqueMasks to avoid proving the block argument twice.
- **Revise** — Label each of the three obligations as distinct left block, distinct right block and disjointness between blocks.

### Page 105 · 6.R · Counting conflicts

- **Add** — Draw a ten-by-ten ordered-pair array and identify its diagonal and the two copies of every unordered pair.
- **Remove or move** — Move the closed-form question to page 106 beside the balancing move.
- **Revise** — Distinguish disjointness of the pictured job groups from the arithmetic identity merge, whose inputs are simply two natural numbers.

### Page 106 · 6.R · Balancing two loads

- **Add** — Derive an exact additive equation saying the old conflict count equals the new count plus a−b when b ≤ a.
- **Remove or move** — Remove the repeated three-job and two-job example already explained on page 105.
- **Revise** — Extend the worked move to repeated balancing. Explain why a strictly decreasing natural conflict count guarantees termination, then prove the stopping condition.

### Page 107 · 7.1 · Counting dice outcomes

- **Add** — Count one way to roll two and six ways to roll seven, making the warning about the distribution of sums measurable.
- **Remove or move** — Cut the second introduction of exact rational arithmetic after the prerequisite paragraph.
- **Revise** — Use the existing grid to define the event as a set of positions. Distinguish the equal weights of the 36 cells from the unequal weights of their sums.

### Page 108 · 7.1 · Counting before dividing

- **Add** — Test a = 3 and t = 2 to show how complement can be true even when its shares fail the probability bounds.
- **Remove or move** — Move the convention for division at zero from the middle of the solution to a margin note.
- **Revise** — Say that six verifies the resulting fraction. Link the counts of ordered outcomes and avoiding pairs to gridSize.

### Page 109 · 7.1 · Tests on a list

- **Add** — Apply hits to the repeated observations [2,2,3], where two of the three positions carry an even value.
- **Remove or move** — Replace the third account of the double six with a reference to the grid on page 107.
- **Revise** — Clarify that the test receives an entry value. Equal entries occupy distinct positions but this predicate must classify them identically.

### Page 110 · 7.1–7.2 · From counts to probabilities

- **Add** — Conclude the workshop with a Lean theorem applying unitInterval to the rational casts of hits and length for a nonempty list.
- **Remove or move** — Move the two-point example to a cross-reference to nullSingleton on page 113.
- **Revise** — Label the conditioning column in Figure 7.2 and identify its mass b as the denominator in the new experiment.

### Page 111 · 7.2 · Testing independence

- **Add** — Use unchanged on the die example to deduce dependence explicitly from 2/3 ≠ 1/2. Ask readers to predict the result before evaluating the fraction.
- **Remove or move** — Move the four-cell enumeration on page 112 alongside this example.
- **Revise** — Explain that positivity supplies the nonzero factor used by both cancellation laws in Lean.

### Page 112 · 7.2 · The allowed joint weights

- **Add** — Give an impossible example with a = b = 3/4 and j = 1/4. The neither cell would have weight −1/4.
- **Remove or move** — Remove the repeated null-complement explanation after preserving the boundary b = 1 in Solution 7.2.1.
- **Revise** — Use “at least” and “at most” in feasible. Both endpoints are included, even when the interval is a single point.

### Page 113 · 7.3 · Which group is sampled?

- **Add** — Translate the prior p, hit rate and stray rate into the table entries 100/10000, 90/100 and 495/9900 before defining posterior.
- **Remove or move** — Combine the two questions about the direction of conditioning into one comparison of 90/100 and 90/585.
- **Revise** — Connect these names to a, b and j by explicitly identifying the denominator as b and numerator as j.

### Page 114 · 7.3 · Bayes’ rule in two directions

- **Add** — Prove in Lean that a table with positive row masses and positive flag mass gives posterior equal to j/b when the hit and stray rates are computed from its two rows.
- **Remove or move** — Move the batch-size explanation from page 115 before the switch to 200 objects.
- **Revise** — Qualify the probability interpretation of bayes with feasible cell weights. Positive marginals alone only support cancellation.

### Page 115 · 7.3 · Undefined versus zero

- **Add** — Evaluate amongFlags 0 5 as some 0 alongside amongFlags 0 0 as none, and include both in the checked example.
- **Remove or move** — Condense the repeated numerical discussion into one comparison table with clearly labeled batch sizes.
- **Revise** — Replace “empty population” with “batch with no flags.” A nonempty batch may have an empty conditioning group even if some items are marked.

### Page 116 · 7.4 · Weighted sums

- **Add** — Add a validity predicate requiring nonnegative weights of total one for the list type Law. Prove that the two-point example satisfies it.
- **Remove or move** — Cut the second repetition of the normalization conditions in the introduction.
- **Revise** — State linear first as a weighted-sum identity and identify when those sums represent expectations. No independence assumption is needed.

### Page 117 · 7.4 · A Bernoulli indicator

- **Add** — Calculate coinVar at p = 2 to show how invalid weights can even produce a negative algebraic result.
- **Remove or move** — Move the repeated definition of a valid law into the preceding lesson, keeping the example with weights 2 and −1.
- **Revise** — Correct the first hint to say only the success term can contribute. At p = 0 both products vanish.

### Page 118 · 7.R · The sum of two indicators

- **Add** — Express moment as avg on an explicit three-entry law and prove that equivalence. Use the same law to identify spread with variance.
- **Remove or move** — Move the numerical predictions for fair bits into the table so the prose can ask readers to predict the ordering first.
- **Revise** — Link admissibility of j to feasible on page 112.

### Page 119 · 7.R · Shared and opposite bits

- **Add** — Work the missing middle case of independent fair bits. The sum takes values zero, one and two with weights 1/4, 1/2 and 1/4, yielding variance 1/2. Check it in Lean.
- **Remove or move** — Bring Solution 7.R.2 onto this page if space permits.
- **Revise** — Label the cross term in the hint as twice XY to prepare for covariance.

### Page 120 · 7.R · The covariance term

- **Add** — Show the expansion E[(S−m)²] = E[S²] − 2mE[S] + m² and indicate where total mass one is used.
- **Remove or move** — Replace the repeated list of feasible bounds in the takeaway with a link to the earlier table test.
- **Revise** — Explain why XY is the indicator of joint success. The contribution to variance is twice its covariance term j − ab.

### Page 121 · 8.1 · Tiles and the empty word

- **Add** — Number the five pictured rows and match them to the output of four on page 122. Point to pages 228–230 for binary intervals.
- **Remove or move** — Cut the second statement that the empty strip has one tiling.
- **Revise** — Qualify “changes every later term.” If count(1) stays fixed, changing count(0) first changes a later count at width two.

### Page 122 · 8.1 · Size of the generator

- **Add** — Use a list repeating [1,1] twice at width two to show how the correct length can conceal a missing domino.
- **Remove or move** — Move both width-four suffix lists on page 123 next to four to make the output order easier to check.
- **Revise** — Specify that the two calls in size appeal to strictly smaller indices even though the proof has two initial cases.

### Page 123 · 8.1 · When growth begins

- **Add** — Write [] and [[]] next to their interpretations to expose the extra list layer in the generator.
- **Remove or move** — Move the exact-enumeration claim to the workshop, where the proofs of coverage and uniqueness can be linked separately.
- **Revise** — Explain that positive uses just one positive summand and nonnegativity of the other, matching its single recursive call.

### Page 124 · 8.1 · Strong induction on width

- **Add** — Test [2,1], [3] and [1,1] at width three. One passes, one violates the allowed widths and one misses the total.
- **Remove or move** — Extract the width-zero characterization as a named lemma before the main proof.
- **Revise** — Correct “precisely these two lists” to “the two families of shorter tilings.” State the induction hypothesis for every possible suffix.

### Page 125 · 8.1–8.2 · From lists to recurrences

- **Add** — Close §8.1 by combining size, exactTiles and distinctTiles explicitly, then link count to the Fibonacci indexing in §E.3.
- **Remove or move** — Reuse distinctBlocks from page 104 with prefixes 1 and 2 in place of the repeated concatenation proof.
- **Revise** — Give the characteristic polynomial once, identifying integer factorization as the discovery step and natural arithmetic as the verification domain.

### Page 126 · 8.2 · Uniqueness by cancellation

- **Add** — Write both recurrence equations at n and underline the shared term 6a(n) after substituting the two induction equalities.
- **Remove or move** — Remove the suggestion in Exercise 8.2.1 to repeat the power substitution already checked by candidate.
- **Revise** — Point to the two smaller recursive calls by name and explain why they justify the cancellation for every n.

### Page 127 · 8.2 · Uniqueness and existence

- **Add** — Formalize the impossible initial pair (1,0) alongside ambiguity. It distinguishes lack of a solution from failure of uniqueness.
- **Remove or move** — Delete the repeated discussion of the impossible pair in the takeaway.
- **Revise** — Ask readers to compare the three cases in one table. Record two different continuations for one initial value, a unique continuation for (2,5) and none for (1,0).

### Page 128 · 8.3 · The comparison budget

- **Add** — Display the substitution 2 budget(h) + 4N − 1 = 2hN + 2N + 1 and identify N = 2^h.
- **Remove or move** — Move the spoken list of level costs into Figure 8.3 to make room for this intermediate line.
- **Revise** — Write the identity symbolically before the proof and name the two recursive budgets and final merge cost in the definition.

### Page 129 · 8.3 · Bounding comparison counts

- **Add** — Tabulate the exact budget, h times the size and twice the budget at heights zero through four. Check where each inequality first holds.
- **Remove or move** — Move the two contrasting merge traces from page 130 beside the sixteen-entry example.
- **Revise** — Explain why the stated lower bound starts at height two even though direct substitution works at smaller heights too.

### Page 130 · 8.3–8.4 · From heights to shifts

- **Add** — For N = 2^h and h ≥ 2, put both bounds in one line, hN/2 ≤ budget(h) ≤ hN, interpreted over the rationals.
- **Remove or move** — Remove the second description of inserting a leading zero.
- **Revise** — Draw aligned rows for A and rxA, then subtract by columns to motivate factor. Explain the change from natural counts to signed coefficients.

### Page 131 · 8.4 · A geometric series

- **Add** — List the first four coefficients for r = −2 and the corresponding product coefficients 1, 0, 0, 0.
- **Remove or move** — Move the explanation of function extensionality to the first line of the proof, where it motivates choosing an arbitrary index.
- **Revise** — Call the result the series for the constant polynomial 1 to distinguish it from the sequence of all ones.

### Page 132 · 8.4 · Products and first differences

- **Add** — Give the general finite coefficient sum for a product and derive its specialization to the coefficients of 1 − rx.
- **Remove or move** — Move “Multiplying two series” before geometric so that the meaning of multiplication is available when first needed.
- **Revise** — Explain that congrFun evaluates a functional equality at an index, reversing the use of funext in recover.

### Page 133 · 8.5 · Counting repeated observations

- **Add** — Relate the new hits definition to the generic function on page 109, either by reuse or an explicit equality.
- **Remove or move** — Replace the two verbal lists of indicator totals with a four-row table for the two inputs, union, intersection and sum.
- **Revise** — Reword “No entries give zero on each side” as “For the empty list both sides equal zero.”

### Page 134 · 8.5 · A third test

- **Add** — Complete the prose extension with a Lean theorem on lists proved by induction using triple at the head and the shorter-list result at the tail.
- **Remove or move** — Move the repeated-value trace next to the example on page 133.
- **Revise** — State the target additive equation for Exercise 8.5.2 explicitly so readers can locate the triple term before seeing the solution.

### Page 135 · 8.6 · One day at a time

- **Add** — Tabulate the increments of the five counters on days 1, 3, 5 and 15 to account for every case in sieve.
- **Remove or move** — Move the coprimality justification for the overlap period here from page 136.
- **Revise** — Replace the repeated fifteen-day tally with a check at day fourteen followed by the simultaneous update. Explain why the number of free days stays at eight.

### Page 136 · 8.6 · Counting by the quotient

- **Add** — Test the floor formula at n = 16, where sixteenth-day availability raises the count to nine. Explain why a fixed division count still leaves operand sizes to consider.
- **Remove or move** — Consolidate the three near-identical inductions into one lemma for positive d.
- **Revise** — State the formula for freeDays explicitly with the overlap added before subtracting individual counts.

### Page 137 · 8.R · Aligning coefficients

- **Add** — Mark the degree-zero and degree-one branches of op directly in Figure 8.R so the exceptional cases are visible.
- **Remove or move** — Move the paragraph about cutting a strip to Exercise 8.R.2 on the next page.
- **Revise** — Reuse Series and unitSeries from §8.4 or give an explicit identification with the new definitions, clarifying why the constant series has two names.

### Page 138 · 8.R · Reading a coefficient

- **Add** — Show how the recurrence calculates degree seven from 13 and 8, then link to coefficientCount on page 140 for the identification with strip counts.
- **Remove or move** — Move the all-square remark into the generator example, where it illustrates coverage.
- **Revise** — Name the multiplier in Exercise 8.R.1. Specify that op a = delta is the hypothesis needed to recover T.

### Page 139 · 8.R · Two ways to cut a strip

- **Add** — Draw the five width-four tilings from page 121 with a vertical cut at the middle. Mark the sole crossing domino.
- **Remove or move** — Move “The same recurrence over integers” next to coefficientCount on page 140.
- **Revise** — Spell out the n = 0 and n = 1 base calculations for the recurrence proof. Label the physical cut as its combinatorial motivation.

### Page 140 · 8.R · From words to integer coefficients

- **Add** — Use the open lower half for a chain from t(n) to the integer cast of count(n), then to the cast of the generator length using size.
- **Remove or move** — Remove the unrelated merge-budget warning from this closing page.
- **Revise** — Cite exactTiles and distinctTiles at the last step. Explain why the list length counts each legal word once.

### Page 141 · 9.1 · Active vertices

- **Add** — Label the axes on the chapter diagram with processors and memory, then link it to the example on page 154.
- **Remove or move** — Delete the second definition of a binary relation and reserve its space for a diagram showing an isolated vertex.
- **Revise** — Replace “every walk becomes a relation” with “existence of a walk defines a relation between its endpoints.”

### Page 142 · 9.1 · Reflexivity on the support

- **Add** — Show that a symmetric two-way edge without loops makes both endpoints active while violating transitivity. This isolates the hypothesis needed by onSupport.
- **Remove or move** — Remove the final sentence of the second hint, which repeats the instruction to test zero.
- **Revise** — Use “three consecutive natural numbers” to match the type of Nearby.

### Page 143 · 9.1 · Independent relation laws

- **Add** — Compare Nearby and the singleton relation in a table recording symmetry, transitivity, reflexivity and the active set.
- **Remove or move** — Move “Two kinds of closure” to §9.4. Its two-step example interrupts the discussion of symmetry here.
- **Revise** — Label the project-sharing example as a counterexample to transitivity and contrast its failure with the missing diagonal of isolated.

### Page 144 · 9.2 · Projection and reconstruction

- **Add** — Print the two projected tables beside the original rows. Highlight the shared course used to manufacture the extra pairings.
- **Remove or move** — Replace the second narration of Ada’s mistaken room with a question identifying the failed dependency.
- **Revise** — Explain the direction of each implication in lossless. Any original row survives projection and rejoining, while the dependency excludes spurious rows.

### Page 145 · 9.2 · A fabricated Boolean row

- **Add** — Map false and true to student and room labels so that readers can associate the Boolean construction with Figure 9.2.
- **Remove or move** — Move the two supporting triples from page 146 beside inJoin.
- **Revise** — Rename Exercise 9.2.2 “Changing the determined column.” The middle column remains the determinant while its dependent column changes from room to student.

### Page 146 · 9.2–9.3 · Which row survives?

- **Add** — Show a fully populated two-student, two-room table for one course. Rejoining is lossless even though neither proposed dependency holds, illustrating sufficiency without necessity.
- **Remove or move** — Move the matrix comparison to the start of the next page.
- **Revise** — Clarify that the fabricated row is created by rejoining projections. Projecting alone removes columns.

### Page 147 · 9.3 · Transposing a composite

- **Add** — Draw z to y to x under R then S, and x to y to z under their reversed relations, marking the unchanged middle witness.
- **Remove or move** — Move the arithmetic-versus-Boolean example from page 148 ahead of the Tick calculation.
- **Revise** — Explain that Tick is a relation on infinitely many natural states. Its square is defined by existence of an intermediate state.

### Page 148 · 9.3–9.4 · Grouping witnesses

- **Add** — Show how Trip.stay and two successive calls to Trip.extend build the new journey from A to C.
- **Remove or move** — Remove the second statement of the least-closure criterion after the station example.
- **Revise** — Place parentheses over the existing three-arrow path to show why the witness v is unpacked before u in one direction of regroup and after it in the other.

### Page 149 · 9.4 · Concatenating trips

- **Add** — Trace a fixed trip followed by a two-edge trip, removing the last edge of the second trip before restoring it.
- **Remove or move** — Move the direct-loop observation next to the comparison between stay and direct so readers see their different evidence.
- **Revise** — State the generalized induction hypothesis in words, quantifying over the starting station and any compatible first journey.

### Page 150 · 9.4 · A monotone travel rank

- **Add** — Give a graph with a direct route from 1 to 3 and no route from 1 to 2. Increasing station numbers alone cannot guarantee reachability.
- **Remove or move** — Move the takeaway after rankBarrier and uphill so it closes the argument.
- **Revise** — Contrast the exact edge relation in noDrop with the one-way implication used by uphill, citing their shared rank.

### Page 151 · 9.5 · Shared labels and classes

- **Add** — Write the two implications transporting membership of z as separate short lines under the shared-witness construction.
- **Remove or move** — Move Exercise 9.5.1 to page 152 to keep both questions together.
- **Revise** — Use the existing clock examples to distinguish a representative, such as 29, from its label 5 and from the entire class of numbers with that label.

### Page 152 · 9.5 · Forgetting part of a label

- **Add** — Prove the stated converse of coarsen for g injective on the image of f. Explicitly show that both f-labels are in this image.
- **Remove or move** — Cut the constant-map aside because the modulo-four example already supplies a concrete counterexample.
- **Revise** — Use the notation g ∘ f in the question and explain that relabeling preserves old matches while possibly creating new ones.

### Page 153 · 9.6 · A partial order of machines

- **Add** — Draw a small coordinate plot for the two requests and mark their common feasible region above and to the right of (4,5).
- **Remove or move** — Move the simultaneous-use warning to the worked comparison on page 155.
- **Revise** — Explain why two opposing Fits proofs give equality via Prod.ext, then contrast antisymmetry with the symmetry condition from §9.1.

### Page 154 · 9.6 · The least sufficient machine

- **Add** — Test capacities (6,8), (6,9) and (7,9) against both jobs to separate failure, the least upper bound and a larger bound.
- **Remove or move** — Bring Solution 9.6.2 here from page 155 to keep both uses of test together.
- **Revise** — Identify the forward and reverse directions of the equivalence. Derive uniqueness of the least bound by applying antisymmetry to two proposed joins.

### Page 155 · 9.6–9.R · Tickets and representatives

- **Add** — Justify the lower corner (2,4) by checking the dual property for coordinatewise minima, then contrast it with the join.
- **Remove or move** — Remove the repeated paragraph on simultaneous resource use after retaining the calculation (8,13).
- **Revise** — Introduce the building’s upward-only travel rule before collapsing rooms into floors. Define Ticket explicitly as a predicate taking a second room as input.

### Page 156 · 9.R · Changing representatives

- **Add** — Trace the trip from room 19 through rooms 16 and 20 to room 24, identifying both within-floor legs in stable.
- **Remove or move** — Move the general statement about antisymmetry to the workshop after before is defined.
- **Revise** — Retitle Exercise 9.R.2 “Mutual reachability gives equal tickets” to match the exact theorem proved at this stage.

### Page 157 · 9.R · Equality of tickets

- **Add** — Write the intermediate equivalence between membership of z in each of two tickets. Show how propext and funext convert those equivalences into equality.
- **Remove or move** — Remove the repeated argument for replacing representatives, already given in stable on page 156.
- **Revise** — Explain that before is a non-strict comparison. A component can precede itself by a zero-step journey.

### Page 158 · 9.R · An order on actual labels

- **Add** — Show that the constantly false predicate cannot be a ticket under reflexive reachability. Therefore before cannot compare it even with itself.
- **Remove or move** — Replace the repeated forward argument in ticketCriterion with a call to fromTicket.
- **Revise** — Move the criterion before the order theorem and show where onLabels uses equality of tickets to change representatives.

### Page 159 · 10.1 · A directed road diagram

- **Add** — Add arrowheads for the routes 0 to 1, 1 to 2 and 0 to 2. Those are exactly the directions allowed by Road on page 172.
- **Remove or move** — Remove the duplicate chapter preview about routes and cost bounds.
- **Revise** — Mark the numbers on edges as costs and the d values as vertex labels. Link the lower-bound assertion to §10.6.

### Page 160 · 10.1 · Reports become edges

- **Add** — Give a small table of Hears and Near Hears for the ordered pairs (7,7), (7,8), (8,7) and (8,8).
- **Remove or move** — Move the introductory summary of self-reports next to this comparison.
- **Revise** — Explain that a predicate already ignores duplicate reports. The unequal-endpoint test removes loops, and the disjunction permits either direction as evidence.

### Page 161 · 10.1 · An unexplained five-edge example

- **Add** — Supply the graph for the stated degrees 2,3,2,3. A four-cycle with a diagonal joining vertices two and four works.
- **Remove or move** — Move “Following an incidence” to §10.R. The opening road diagram has three edges and cannot support this count.
- **Revise** — Conclude the current exercise by combining simpleNear, survives and minimal to establish the least simple graph under inclusion.

### Page 162 · 10.2 · Two moves in a bipartition

- **Add** — Add the two surviving Boolean triples 010 and 101 to show exactly how the truth-table proof works.
- **Remove or move** — Move the degree definition to the first degree-counting argument.
- **Revise** — Specify that the triangle is the shortest odd obstruction among simple graphs. A loop already violates SplitBy in the more general relation model used in Lean.

### Page 163 · 10.2 · Two banks of terminals

- **Add** — Test a graph obtained by deleting the edge between 1 and 5. Those terminals still occupy different banks although they cease to be adjacent.
- **Remove or move** — Move the two-step terminal walk from page 164 beside this example.
- **Revise** — Explain that deletion keeps the same vertex type and side function while weakening the edge relation.

### Page 164 · 10.2 · A closed odd walk

- **Add** — Show a five-step walk with repetitions by traversing a triangle and then one edge out and back. Verify which hypotheses of fiveSteps it meets.
- **Remove or move** — Cut the premature summary of the four-step argument before the workshop.
- **Revise** — Distinguish proving that a five-edge closed walk forbids a split from verifying that the illustrated five-cycle is itself triangle-free.

### Page 165 · 10.3 · Relabeling both axes

- **Add** — Print the two-by-two adjacency matrices of Up and Down in the order false, true. Show the intermediate matrix obtained by swapping only rows.
- **Remove or move** — Move “Relabel both axes” from page 166 beside reflection to explain the new matrices.
- **Revise** — Mark the two inverse laws and the adjacency equivalence as separate obligations, then explain which law simplifies each preimage in backward.

### Page 166 · 10.3 · Inverse composition

- **Add** — Draw forward maps U to V to W and reverse maps W to V to U. Trace one vertex through the composition and back.
- **Remove or move** — Fold the additional diagonal-entry explanation into Solution 10.3.1 to keep the two implications together.
- **Revise** — Introduce the names g and q in the exercise itself. Explain how each simplification in compose cancels one adjacent inverse pair.

### Page 167 · 10.4 · A closed set as a barrier

- **Add** — Draw the natural-number stations in two rows by parity, marking 1 to 3 to 5 and leaving 4 visibly separate.
- **Remove or move** — Move Exercise 10.4.1 next to the second question on page 168.
- **Revise** — Specify that a walk may have zero edges and that the start vertex fixes that empty walk. Connect this case to the stop branch of trapped.

### Page 168 · 10.4 · A complete cut criterion

- **Add** — Combine cut and trapped into a checked biconditional between nonreachability and the existence of a closed separating set.
- **Remove or move** — Move the comparison of Trip and Walk to the workshop with appendEdge, where both translation directions can be verified.
- **Revise** — Explain why the parity certificate permits direct membership testing even though the general cut uses nonreachability itself.

### Page 169 · Two cuts in one network

- **Add** — Draw a source, an unreachable target and an isolated third vertex. Shade the two cuts differently so readers can see which includes the isolated vertex.
- **Remove or move** — Move the opening of 10.5 beside its route definitions.
- **Revise** — Explain why the inductive step in appendEdge preserves the far endpoint while the first edge is temporarily removed.

### Page 170 · Recording edges and vertices

- **Add** — Place the two ledgers for 0,1,0,2,0 side by side, with the start separated from its four later vertices.
- **Remove or move** — Move the opening comparison of four arrows with three vertices to the hint for 10.5.2.
- **Revise** — Explain why the arcCount hypothesis must work at y after emitting the pair (x,y).

### Page 171 · Coverage and adjacency

- **Add** — Use the permutation 1,2,0 as a failed Hamilton candidate. It covers the roster, but the first arrow is missing.
- **Remove or move** — Condense the repeated length calculation following incompatible into one implication about general routes.
- **Revise** — Label the edge and vertex requirements separately in the successful 1,0,2 certificate so that each conjunct has a clear job.

### Page 172 · Edge costs and potentials

- **Add** — Draw the three weighted roads and mark each vertex with its proposed potential, using separate styles for weights and potentials.
- **Remove or move** — Move the concrete function d below the abstract bound to avoid confusing it with the arbitrary p.
- **Revise** — Use p throughout the lemma and write p(y) ≤ p(u) + c ≤ (p(x) + w) + c explicitly.

### Page 173 · Testing a lower bound

- **Add** — Give a three-row table of cost, potential increase and slack, with values 0, 0 and 2 in the last column.
- **Remove or move** — Move the failed value eight beside the successful potential so the violated edge is immediately apparent.
- **Revise** — Request integer subtraction in the hint or compare the two sides directly. Natural subtraction can hide a negative slack.

### Page 174 · Plane moves and Euler’s invariant

- **Add** — Draw each construction stage beside its table row and shade the unbounded face of the final triangle.
- **Remove or move** — Cut the second account of the move increments. Keep the warning about deriving the rules from an embedding.
- **Revise** — State that Counts records a history of triples and does not store a graph, its incidences or its drawing.

### Page 175 · Face lengths as an extra condition

- **Add** — Trace a lone edge around its only face in both directions. Its two sides explain why a new assumption is needed.
- **Remove or move** — Move the discussion of edge sides ahead of Exercise 10.7.1.
- **Revise** — Show the intermediate equality 3v + 3f = 3e + 6, then mark the side where replacing 3f with 2e yields an upper bound.

### Page 176 · Numerical obstructions and geometry

- **Add** — Calculate f = 7 for the first candidate and compare its required 21 boundary sides with the 20 available, mirroring the second calculation.
- **Remove or move** — Move the conflict-graph introduction beside Conflict on page 177.
- **Revise** — Define a bridge by what deleting it does to connectivity, then explain why the rest of a cycle provides a replacement route.

### Page 177 · A lower bound from three jobs

- **Add** — Mark the three directed premises used in needThree on a triangle labeled 0,1,2. Check the closing edge against the second branch of Conflict.
- **Remove or move** — Move the general statement about optimality until the repeating schedule has been proved.
- **Revise** — Specify that Boolean colors encode two slots and identify the coercion from Fin 3 to its numerical residue.

### Page 178 · Relabeling a periodic schedule

- **Add** — Exhibit a failed relabeling that sends slots zero and one to the same value. Jobs 0 and 1 immediately witness the conflict.
- **Remove or move** — Condense the repeated lower-bound paragraph into the conclusion following rename.
- **Revise** — For the next workshop, distinguish endpoint occurrences in an edge list from distinct incident labels on the roster before introducing loops.

### Page 179 · Why the endpoint increment varies

- **Add** — Evaluate bump with roster [0,0,1]. Prepending 0 increases the total by two, although only one new endpoint was supplied.
- **Remove or move** — Remove the repeated explanation of loops at the top and print the sample’s endpoint stream instead.
- **Revise** — Separate the unrestricted increment lemma from the next theorem, which requires one roster copy of each incident label.

### Page 180 · Handshaking by induction

- **Add** — Explicitly expand the first edge’s contribution as the sum of its two roster counts. Repeat the expansion for a loop to expose the double contribution.
- **Remove or move** — Move the impossible-list question to the facing page if the theorem needs more room.
- **Revise** — Explain how a membership proof for the tail supplies the original roster condition via List.mem_cons_of_mem.

### Page 181 · Parity beyond one example

- **Add** — Formalize the even number of odd-degree vertices as a corollary by filtering the degree list and reducing the sum modulo two.
- **Remove or move** — Merge the repeated observation about isolated roster entries with the calculation using a second copy of 2.
- **Revise** — Point out that three odd entries give a second certificate against the proposed list, independent of explicitly adding thirteen.

### Page 182 · Rooted shapes and binary choices

- **Add** — Draw a rooted tree containing a unary link as well as a fork. Mark the unique parent of each nonroot vertex.
- **Remove or move** — Move the general inventory of tree applications below the question about long chains.
- **Revise** — Clarify that the upcoming constructors encode finite rooted shapes with ordered children, a particular class within the graph definition of a tree.

### Page 183 · One more leaf than fork

- **Add** — Annotate a fork with the two leaf surpluses inherited from its children. The new fork consumes one of those two units.
- **Remove or move** — Move the prediction about inserting a link below a prompt inviting the reader to test it.
- **Revise** — Write the induction step as tips(l) + tips(r) = forks(l) + forks(r) + 2 before counting the root.

### Page 184 · Counting edges by their parents

- **Add** — Include the three edges of the uneven example and show which two start at the fork and which one starts at the link.
- **Remove or move** — Move the example’s three constructor counts into a single row alongside that edge tally.
- **Revise** — Explain why no incoming edge to the root appears in the recursive definition, even when the pictured subtree will later be attached.

### Page 185 · Tree counts and decision capacity

- **Add** — Label the four leaves of Figure 11.2 with candidate cuts and ask where a fifth could go. State the mapping between the N,Y labels on page 182 and bits here.
- **Remove or move** — Move the unique-parent argument to the definition on page 182.
- **Revise** — Distinguish a count of available outcomes from the actual verdict a procedure assigns at each leaf.

### Page 186 · The budget in a quiz induction

- **Add** — List Y, NY and NN for the uneven quiz, marking which path lengths attain the maximum.
- **Remove or move** — Move complete next to the sharpness exercise so the first proof focuses on arbitrary quizzes.
- **Revise** — Explain why max(a,b) + 1 ≤ k + 1 yields both child budgets, and why the verdict branch works even at budget zero.

### Page 187 · Exactly twenty terminal leaves

- **Add** — Construct a depth-five tree with exactly twenty leaves by splitting four of the sixteen depth-four leaves. Each split adds one net leaf.
- **Remove or move** — Condense the repeated capacity calculations below sharp into a comparison of the two budgets.
- **Revise** — Label this construction as an available shape and explain that realizability still depends on the permitted questions.

### Page 188 · Traversal and reflection

- **Add** — Draw both trees whose inorder reading is [1,2] and compare their preorders. This gives a concrete witness to the loss of shape.
- **Remove or move** — Move the detailed reconstruction warning beside Exercise 11.3.1.
- **Revise** — Introduce the new Tree namespace explicitly. Here nil is an empty subtree, unlike the actual vertex represented by leaf in 11.1.

### Page 189 · A reflection exercised twice

- **Add** — Give the mirrored tree’s inorder list as a check for Exercise 11.3.2 and ask readers to mark the original root position.
- **Remove or move** — Move the three traversal lists into aligned rows under the example tree.
- **Revise** — Explain that applying twice to an arbitrary subtree restores labels and constructor positions simultaneously, even where individual traversal outputs coincide.

### Page 190 · From reflection to parent pointers

- **Add** — Show a failing graph certificate on the line 0,1,2 with a proposed step 2 → 0. Rank drops while adjacency fails.
- **Remove or move** — Move the worked preorder and postorder reversal back beside swapOrder on page 188.
- **Revise** — Define precisely which parent selections become edges, excluding the stored parent field at the root before discussing rank.

### Page 191 · A decreasing rank and its base case

- **Add** — Trace the induction on x = 3 along 3,2,1,0. Match the successive numerical bounds with the applications of Climbs.up.
- **Remove or move** — Move the line example’s rank choice into the question and leave the inequality for the solution.
- **Revise** — In the successor case say that the parent of any nonroot vertex has rank at most n, including when that parent is the root.

### Page 192 · When selected edges form a tree

- **Add** — Add a lemma converting Climbs to a graph walk under an adjacency hypothesis, using line.1 together with lineClimb for the example.
- **Remove or move** — Move the longer-cycle argument under a separate proposition, with selected edges defined explicitly.
- **Revise** — Distinguish the Lean result noPair from the general acyclicity argument. Explain why a maximal-rank cycle vertex must choose both adjacent edges.

### Page 193 · Costs on a three-station network

- **Add** — Use the open space for a table matching first, second and third to the omitted edge and the two retained edges in Figure 11.5.
- **Remove or move** — Remove the repeated assertion that deleting any single edge of a triangle leaves a tree.
- **Revise** — State that the model identifies candidates by their omitted edge, so equal costs may still name different trees.

### Page 194 · A maximum versus a strict maximum

- **Add** — Mark which comparison cancels a and which cancels b, then relate each surviving inequality to an omitted edge in the figure.
- **Remove or move** — Move the tie solution onto the facing page beside uniqueness.
- **Revise** — Separate existence of an optimal omission, certified here by weak inequalities, from the strict assumptions needed to force every optimizer to agree.

### Page 195 · Ties and code trees

- **Add** — Draw the complete code with leaves 0, 10 and 11. Mark where the first bit splits the set of allowable extensions.
- **Remove or move** — Move the second numerical comparison of triangle costs up beside the earlier example.
- **Revise** — Replace the repeated verbal extension count with 2 raised to n − k, using k consistently for leaf depth and n for the budget.

### Page 196 · Exact filling at sufficient depth

- **Add** — Compare budgets one, two and three for the same tree. Show where the count first becomes the full power of two.
- **Remove or move** — Move the insufficient-budget solution beside upper on page 197.
- **Revise** — Identify the recursive count established by kraft and propose a separate statement that counts the strings having a leaf as a prefix.

### Page 197 · Incomplete codes versus short budgets

- **Add** — Formalize a representation of optional branches if the incomplete code {0,10} is to become a checked example. Its missing branch cannot be represented directly by Code.
- **Remove or move** — Move the eight explicit extensions beside the sample on page 196.
- **Revise** — Distinguish two causes of empty slots, an insufficient budget for a full tree and a genuinely incomplete code.

### Page 198 · Rows, functions and propositions

- **Add** — Add a notation key translating the operators in agree to AND, OR and negation. Distinguish a computed Boolean from an equality about its value.
- **Remove or move** — Move the complete classification of unary functions to its worked solution.
- **Revise** — Label 00 through 11 as input pairs here. In the unary exercise those strings record two outputs in a fixed order.

### Page 199 · Checking four input pairs

- **Add** — Use columns for the two conjunctions in agree and mark the off-diagonal rows exchanged by swapping inputs.
- **Remove or move** — Move the unary classification prompt beside its solution if the reader otherwise has to turn the page twice.
- **Revise** — Explain what each rfl proves after applying table and why the four row proofs suffice for equality of functions.

### Page 200 · From unary tables to minterms

- **Add** — Expand the 01 row into its indicator and coefficient. Evaluate it at 01 and 11 so the role of the negated literal is visible.
- **Remove or move** — Move the two-output-wire paragraph back to the half-adder illustration on page 198.
- **Revise** — Replace the second unary classification with a comparison of the number of input rows and the number of possible output columns.

### Page 201 · A selector on an arbitrary parameter

- **Add** — Use a two-bit pair for z and reconstruct one three-bit example by choosing between the restrictions of F. Label the selector and data inputs.
- **Remove or move** — Move the XOR row analysis from the next page beside xorMux.
- **Revise** — Explain why the selected minterm can have value false even though its indicator is the unique true indicator.

### Page 202 · When a selector can disappear

- **Add** — Show two small decision diagrams, one with duplicated subtrees and one whose two arcs already share a child. Count the removable nodes in each.
- **Remove or move** — Remove the unconditional claim that every node below a duplicated branch is saved.
- **Revise** — State that irrelevant proves equality of functions. The number of saved nodes depends on existing sharing and other incoming arcs.

### Page 203 · The NAND circuit behind low

- **Add** — Draw four gates and label both uses of the wire t. Record both middle outputs in the worked trace at inputs 1,1.
- **Remove or move** — Move the explanation of reusing the first signal beside the circuit.
- **Revise** — Identify the three identities checked by basis and point ahead to the separate construction for arbitrary positive arity on page 204.

### Page 204 · Realizing a table and grouping cells

- **Add** — Distinguish the English construction at arbitrary arity from the checked binary identities. Formalize a general expression evaluator if full NAND completeness is claimed in Lean.
- **Remove or move** — Cut the paragraph that gives the consensus proof before the theorem.
- **Revise** — Outline both horizontal pairs of ones in Figure 12.4, using a distinct style for the redundant vertical pair.

### Page 205 · A term and an input are different

- **Add** — Compare the results of deleting the first term at input 110 with changing x there. Record which quantities are held fixed in each experiment.
- **Remove or move** — Move the reference to adjacent cells immediately below merge.
- **Revise** — Explain why one row can defeat a single deletion, whereas eliminating an input from all possible formulas requires a pair of rows.

### Page 206 · Essential variables and carry order

- **Add** — Extend needsX to analogous statements for y and z using the two restrictions already described. List the witness rows for each input.
- **Remove or move** — Move the map’s adjacency explanation back beside Figure 12.4.
- **Revise** — Print the low-first list of paired inputs for 7 + 1 and distinguish its ordering from the high-first numeral 1000 in the caption.

### Page 207 · Conserving value at a single stage

- **Add** — Show an eight-row full-adder table grouped by total 0,1,2,3. Mark where the two different terms of hi supply the carry.
- **Remove or move** — Move the 3 + 1 trace from the following page directly beside overflowExample.
- **Revise** — Define Prod.fst and Prod.snd in the exercise so the reader can identify which component of each pair forms each operand.

### Page 208 · A proof for all incoming carries

- **Add** — Write the induction step with tail values X and Y as low + 2(X + Y + high), then regroup using stage.
- **Remove or move** — Merge the three explanations of keeping c arbitrary into one explanation beside the induction.
- **Revise** — Contrast oneMore with two-bit truncation in the case 3 + 0. Changing the carry raises the full sum to four while the retained bits become zero.

### Page 209 · What the opening example tests

- **Add** — Name the target language before showing the two verdicts. State that a correct machine must accept exactly the words with equally many zeros and ones.
- **Remove or move** — Move the comparison of three machine types to the chapter review.
- **Revise** — Restrict the caption to the displayed prefixes 00 and 000. Two fixed trailing ones cannot distinguish arbitrary distinct zero prefixes.

### Page 210 · Derivations and even lengths

- **Add** — Draw the derivation of (()) and write the successive witnesses 0, 1 and 2 supplied by evenSize.
- **Remove or move** — Move the detailed explanation of preserving the prefix condition into the scan workshop on page 212.
- **Revise** — Separate the necessary parity test here from the later exact balance test and give a direct page link to exactScan.

### Page 211 · A derivation need not be unique

- **Add** — Construct another derivation of ()() by joining its existing proof with the empty word. Compare the last rule with the proof of its subword.
- **Remove or move** — Remove the assertion that the two copies must be built separately. The Lean proof reuses p.
- **Revise** — Explain why a join with an empty first child must consult the second child for its opening character.

### Page 212 · Completions from a nonzero height

- **Add** — Trace the suffix ()) from height one. Its initial balanced pair is followed by the close that discharges the pending opening.
- **Remove or move** — Move the interpretation of Completion directly beside its two recursive clauses.
- **Revise** — Distinguish none, which records an illegal close, from some k, which records a successful scan that may still leave k openings unmatched.

### Page 213 · Reconstructing a derivation

- **Add** — Run the opening-symbol branch on (()) and identify the inner pair, matching close and empty remainder supplied by the induction hypothesis.
- **Remove or move** — Move the explanation of how lists reassociate beside the last application of prefixCompletion.
- **Revise** — State why the recursive call on a shorter word is legitimate even when its starting height increases.

### Page 214 · A successful scan versus acceptance

- **Add** — Add one positive case alongside the two failures, for example scanning ()() through heights 0,1,0,1,0. Use exactScan to recover its derivation.
- **Remove or move** — Move the edge-detector table beside the definitions of changes and undo.
- **Revise** — Label Figure 13.2 as a run on 110. Show the initial stationary zero as well if preparing the 0110 example.

### Page 215 · Reconstructing one bit at a time

- **Add** — Display the four cases of p XOR (p XOR x) = x beside the induction and mark the state used for the tail.
- **Remove or move** — Move the two worked traces on page 216 into a single aligned table beside traceSignal.
- **Revise** — Explain why keeping p arbitrary permits the decoder to continue at x after restoring the first bit.

### Page 216 · What the starting state determines

- **Add** — Turn fixed-state injectivity into a named corollary by applying undo to equal outputs and then invoking roundTrip twice.
- **Remove or move** — Condense the repeated one-bit ambiguity calculation into the solution of 13.2.2.
- **Revise** — In the transition to recognizers, contrast the full output word of changes with the one final decision made from the last state.

### Page 217 · Pausing a deterministic run

- **Add** — Split the example 1011 as 10 followed by 11. Record the saved state between blocks and verify the two ending states coincide.
- **Remove or move** — Move the two-symbol fold expansion on page 218 next to splitRun.
- **Revise** — Make the varying start state explicit in the induction hypothesis and distinguish the general run law from the Boolean example.

### Page 218 · Distinguishing prefixes and pairing states

- **Add** — Show an unreachable pair by running two identical toggles from equal starts. The states stay on the diagonal after every symbol.
- **Remove or move** — Move the example of a distinguishing suffix beside the contrapositive of sameFuture.
- **Revise** — Explain that different final decisions imply different states only because the acceptance predicate is fixed for the two runs.

### Page 219 · Simulating two machines

- **Add** — Align the state pairs from the 1101 trace with each input bit and mark both projections at the final position.
- **Remove or move** — Move the worked intersection calculation from page 220 beside bothPass.
- **Revise** — Relate w.foldl to run from the preceding lesson and explain why the induction must allow arbitrary starting states in both coordinates.

### Page 220 · One product and two final predicates

- **Add** — Add an input with final pair (true,false), such as 10 from the specified start. Compare its two decisions with those for 11.
- **Remove or move** — Move the two product traces above the general union proof to motivate the changed connective.
- **Revise** — Specify that Config records only the tape and head and that the caller supplies both the new symbol and the direction.

### Page 221 · Which tape cell was written

- **Add** — Draw cells −1, 0 and 1 before and after the crossing-zero example. Use a head marker distinct from the stored symbol.
- **Remove or move** — Move the numerical description of those cells from page 222 into the drawing.
- **Revise** — Explain why the first component of tick uses the old coordinate even though the second component gives a new one.

### Page 222 · The head returns to changed data

- **Add** — Write the two applications of locality in order, indicating which clause supplies the unchanged cell and which supplies the original bit.
- **Remove or move** — Move the earlier one-step blank-tape illustration to page 221.
- **Revise** — When introducing EqualCounts, contrast 10 with a balanced parenthesis word. The count test disregards the prefix restriction established by exactScan.

### Page 223 · Finding distinguishing suffixes

- **Add** — Check the case i = 0 explicitly. Appending no ones then tests the empty word against a nonempty all-zero prefix.
- **Remove or move** — Move the phrase about E.4 into a direct reference to the collision theorem on page 244.
- **Revise** — Display the repetition hypothesis with its quantified function and pair of indices before asking readers to choose the function.

### Page 224 · Equal states and equal futures

- **Add** — Show two states that remain distinct yet share an acceptance verdict after every suffix, for example a machine accepting all states. This separates behavioral equivalence from state equality.
- **Remove or move** — Condense the repeated all-zero-prefix argument below noMachine.
- **Revise** — Distinguish the two declarations called sameFuture using their section namespaces. One concludes state equality and the other equivalence of language membership.

### Page 225 · Order laws behind cancellation

- **Add** — Give an example of a strict comparison on naturals and distinguish it from the comparison preserved by a particular function.
- **Remove or move** — Combine the two general introductions to these appendices and retain the section pointers.
- **Revise** — Use “comparability of distinct elements” in the setup and state irreflexivity explicitly. StrictMap encodes preservation alone, with the other laws supplied later.

### Page 226 · Injectivity from comparison

- **Add** — Follow the scaling calculation with the consequence that 3x + 2 = 3y + 2 forces x = y, identifying the three premises used.
- **Remove or move** — Move the generic observation about other strictly increasing maps to the example.
- **Revise** — Explain the role of classical contradiction in moving from the impossibility of x ≠ y to equality on an arbitrary type.

### Page 227 · Restoring subtraction above a threshold

- **Add** — Formalize the repaired subtraction claim with both lower bounds. Test the boundary pair 1 and 2, which also collapses to zero.
- **Remove or move** — Move the overview of Appendices A, B and C to page 225.
- **Revise** — Identify the specific proof obligations after applying cancel to addition and map them to the three branches solved by arithmetic.

### Page 228 · A unique interval between powers

- **Add** — State the precise comparison rule n.log2 < k iff n < 2ᵏ for n positive. Explain why consecutive power intervals never overlap.
- **Remove or move** — Remove the repeated description of the binary lengths already visible in Figure B.
- **Revise** — Label the logarithm column with base two and identify the imported lower and upper bounds used by the forward implication.

### Page 229 · Doubling and an endpoint crossing

- **Add** — Draw two half-open intervals sharing the boundary 1024. Mark 1023 on the first and 1024 on the second.
- **Remove or move** — Move the binary digit counts from page 230 into this example.
- **Revise** — Expand the doubling argument into a chain of inequalities and show why the new left endpoint is included while the right endpoint remains excluded.

### Page 230 · Bit width and the register loop

- **Add** — Place a two-line loop beside run, then tabulate the states when the seed is one and the instructions are 1,0.
- **Remove or move** — Move the search comparison involving 1024 cuts beside the logarithm example.
- **Revise** — Explain why the proof of fits can finish with the reversed comparison rule. On natural numbers, strict comparison unfolds to a successor bound.

### Page 231 · The register as an affine function

- **Add** — Display the two evaluations of the tail from seeds 2r + d and d. Align the common suffix contribution in both expressions.
- **Remove or move** — Move the numerical trace directly below the formula before the Lean block.
- **Revise** — Explain that induction must allow every initial register because the next call depends on the digit and the previous register.

### Page 232 · Concatenating two numerals

- **Add** — Extend the example to an empty suffix, whose factor is one, and compare the equal-valued suffixes 1 and 01 to isolate their different shifts.
- **Remove or move** — Move the orientation test with 110 to the opening of E.5.
- **Revise** — Label which invocation of resume and which invocation of affine account for the two steps in joinWords.

### Page 233 · From a finite list to a bound

- **Add** — Given a proposed finite list of primes, set N equal to its largest element, using zero for an empty list. Explain why N! contains each listed prime as a factor.
- **Remove or move** — Remove the duplicate promise of a short-input theorem.
- **Revise** — Give E.1 a scope line about natural divisors and the empty factorial, reserving the state-count warning for E.6.

### Page 234 · Descending to a prime factor

- **Add** — Work through a short descent such as 12 to 6 to 3, identifying the strictly decreasing argument and the composed divisibility witnesses.
- **Remove or move** — Move the two classical negation steps into a brief explanation beside the code.
- **Revise** — State exactly what exampleSix checks. Its equality and inequalities suffice to demonstrate compositeness without testing both factors for primality.

### Page 235 · One factorial covers every candidate

- **Add** — Show the successor calculation from 4! to 5!, comparing the old divisor 3 with the newly admitted divisor 5.
- **Remove or move** — Move Exercise E.1.1 onto this page with its solution to keep the simultaneous goals visible.
- **Revise** — Explain why the induction must retain positivity separately from divisibility. Zero would also satisfy every requested divisibility relation.

### Page 236 · A bounded divisor test

- **Add** — Use p = 2 to illustrate the three bounded divisor candidates, including the zero that cannot divide a positive number.
- **Remove or move** — Merge the repeated equivalence argument into the proof of primeAgreement and move that result beside PrimeN.
- **Revise** — For the finite-list conclusion, explicitly take an upper bound and apply beyond once, including the empty-list case.

### Page 237 · A weighted Pascal recurrence

- **Add** — Display H(n,2) and highlight y², xy and x² in distinct columns. Show how each earlier term gains a factor of y when k increases.
- **Remove or move** — Remove the repeated verbal explanation of the first two partial polynomials.
- **Revise** — Use aligned equations for the Pascal step and state the natural-number domain before the motivating expansion.

### Page 238 · An out-of-range coefficient

- **Add** — Connect the local outside lemma with the same recurrence and vanishing rule from Section 6.4. If that section becomes a formal dependency, include it in the standalone chapter download.
- **Remove or move** — Move the general coefficient lemma before extend.
- **Revise** — Mark the two out-of-range indices obtained after applying Pascal’s rule, showing why the hypothesis must generalize k.

### Page 239 · Interpreting the diagonal

- **Add** — Add a Lean lemma identifying poly with the explicit sum over indices zero through k, then specialize to k = n. The existing binomial theorem uses the recursive form.
- **Remove or move** — Merge the three references to setting x = y = 1.
- **Revise** — Explain how the last term enters the sum exactly once and why every earlier term gains one power of y.

### Page 240 · A domino across the cut

- **Add** — Draw the 3 + 4 split and shade the two cells occupied by a crossing domino. Mark the remaining lengths 2 and 3.
- **Remove or move** — Move the two initial Fibonacci cases into an aligned calculation before the induction step.
- **Revise** — State that splitSeven computes a Fibonacci value and point to fibonacciCount on page 241 to certify the strip count explicitly.

### Page 241 · Squares and a shifted index

- **Add** — Illustrate the rectangle of sides two and three and the new square of side three. Mark the common side and resulting area fifteen.
- **Remove or move** — Merge the two accounts of the Fibonacci index shift around fibonacciCount.
- **Revise** — Distinguish the two-value recursion used for the shift from the one-step area induction, which retains a product of consecutive values.

### Page 242 · Deleting one label

- **Add** — Show the endpoint cases a = 0 and a = n next to the middle-label diagram. Identify which part of the range stays fixed in each case.
- **Remove or move** — Move the numerical relabel calculation into a caption annotation under Figure E.4.
- **Revise** — Split the injectivity proof into the two same-side and two mixed-side cases, marking where disjoint ranges matter.

### Page 243 · Two changes of indices

- **Add** — Write the smaller function explicitly as g(i) = closeGap(f(0),f(i+1)). Mark its valid input range and output bound beside the induction hypothesis.
- **Remove or move** — Move the four-label compression trace from page 244 beside finite.
- **Revise** — Explain separately how compression changes label values and how discarding the first input changes positions.

### Page 244 · How much a collision theorem retains

- **Add** — Compare the bounded output i < j ≤ n of finite with the distinct indices retained by collision. Explain why E.6 later needs the stronger information.
- **Remove or move** — Move the example of retaining the deleted label beside compress.
- **Revise** — Replace the broad equivalence claim in E.5 with distinct goals for the two decoders and the value returned by power.

### Page 245 · Reversing a digit list

- **Add** — Compare the positional weights 4,2,1 and 1,2,4, then run the reversed list 011 from zero to verify the low-first interpretation of 110.
- **Remove or move** — Move the answer to the direction example out of the preceding introduction.
- **Revise** — Label the reversed tail and the final one-bit suffix where the proof invokes the pause law.

### Page 246 · The interfaces of the adapter

- **Add** — Turn the 64 versus 8 orientation test into a checked numerical example. Add the empty exponent at base zero to make the power convention explicit.
- **Remove or move** — Remove the repeated explanation of the namespace prefixes already provided on page 244.
- **Revise** — Annotate the four rewrites with their corresponding interfaces and indicate why reverseValue is used backwards.

### Page 247 · A strict bound on both lengths

- **Add** — Display i ≤ n − 1 and j ≤ n, then derive 2i ≤ 2n − 2 and j + i ≤ 2n − 1 for positive n.
- **Remove or move** — Move the decision argument after the existence of the repeated prefix pair.
- **Revise** — State the ordering i < j before presenting Figure E.6. It is essential for the strict length bound.

### Page 248 · The one-state case

- **Add** — List the words ε and 0 and compare the two possible accepting sets. Each choice gets one of the two words wrong.
- **Remove or move** — Move the one-state explanation from page 249 into this example.
- **Revise** — Qualify “only possible pair” by the constraint i < j ≤ 1. Without that bound any two different prefix lengths collide in a one-state machine.

### Page 249 · Choosing a failed word

- **Add** — Add a two-row decision table. If the common state accepts, the word with j zeros is wrong. If it rejects, the word with i zeros is wrong.
- **Remove or move** — Move the three course-wide reading paragraphs to page 250.
- **Revise** — State that the proof splits on an arbitrary predicate P. An executable procedure selecting a witness would need a way to decide acceptance.

### Page 250 · Reproducing the verification

- **Add** — Show one declaration with its printed page, source line and sample dependency report. Explain how readers can compare its assumptions with the English statement.
- **Remove or move** — Delete the inline copy of the three commands already in the code block.
- **Revise** — Specify the extracted Discrete directory and distinguish the standalone module name from the repository’s MathBooks.Discrete target.

### Page 251 · Index of definitions and applications

- **Add** — Give Bijection two destinations, the definition on page 32 and the separator application on page 94. Add the binomial theorem under B.
- **Remove or move** — Move entries beginning with an indefinite article under their mathematical nouns.
- **Revise** — Link the exact balance test directly to page 214 and reachable cuts to page 169 while retaining the lesson links.

### Page 252 · Index of proof techniques

- **Add** — Add entries for injectivity of compression on page 242 and the bounded collision proof on page 243. Include the logarithm under L.
- **Remove or move** — Consolidate the neighboring memory-bank entries leading to page 63 and the three finite pigeonhole labels leading to 242.
- **Revise** — Give the handshake lemma a direct link to its proof on page 180.

### Page 253 · Index of results and examples

- **Add** — Use the spare column for theorem lookups including tree edge count on page 185, truncated subtraction on 227 and the short-error proof on 249.
- **Remove or move** — Move the binomial theorem to B and the merging cost to M, retaining useful cross-references.
- **Revise** — Give truth tables separate destinations for propositional logic on page 7 and Boolean functions on 198.
