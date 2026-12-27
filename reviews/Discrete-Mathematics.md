# Discrete Mathematics with Lean 4

## Editorial review of the 212-page edition

All page numbers refer to the [PDF at commit 3423ef3](https://github.com/AItoBit/math-books/blob/3423ef3c82db3797e6fd0526381cb4e44d1a6f6c/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf). Each row is an editing instruction for that edition. Keep the two-page pairing of an argument and a problem set, the explicit witnesses, and the many counterexamples. These let a beginner check a small claim before tackling a general one.

**Update after the review.** [The second edition](https://github.com/AItoBit/math-books/pull/16) now includes 392 checked results, 94 lessons and 188 solved exercises. Its [proof index](https://aitobit.github.io/math-books/verification/Discrete/) and full Lean project replace the short companion. Use the original PDF linked above for the page references in this review.

### Before the next printing

1. **Make the first proof reproducible.** Page 3 points to `Discrete/C01.lean`. The [repository companion](https://github.com/AItoBit/math-books/blob/3423ef3c82db3797e6fd0526381cb4e44d1a6f6c/MathBooks/Discrete.lean) contains a different selection. Give each printed result a permanent address, a complete example file with imports and namespace, and a link to the corresponding build record. Label any examples that require earlier modules.
2. **Teach induction before relying on it.** Insert a one-page rehearsal at §2.4. Revisit the odd-number sum at §5.1, then contrast induction on a length with induction on a tree at §5.3. A learner taking the computing route should meet a loop invariant before binary search.
3. **Identify the exact scope of a proof in its heading.** A bound on a count, a proof about a data representation and a theorem about the represented objects can require different arguments. Give the missing bridge as a named result or label it as a prerequisite. See pp. 87, 147–148 and 162–163.
4. **Give the reader a chance to solve the problem.** Keep both questions together. Place a brief hint after them, then a clearly separated worked solution, with the full Lean term in a foldout online. End each capstone with a transfer question whose answer explains which hypothesis did the work.
5. **Use the freed space for reasoning.** When a proof ends in automation, include the last useful goal in mathematical notation. For example, on p. 48, if the current width is at most 2^(k+1) − 1, each remaining width is at most 2^k − 1. This explains the strict inequality in the induction hypothesis.

### What was checked

The review covers the text of all 212 pages, with visual spot checks of the page designs. The PDF has 869 internal link annotations and four web links. Internal page numbers are in range. The subject index still needs a vocabulary pass, and numerical validity alone does not establish a correct destination.

The PDF reports 94 lessons, 188 exercises and 376 named results in Lean 4.28.0. Counting monospaced theorem headings gives 377 appearances, including the introductory repetition of `pack` on pp. 3 and 8. At the pinned revision the repository contains 13 theorem declarations in `MathBooks/Discrete.lean`, one per numbered chapter, under Lean 4.36.0. I ran `lean MathBooks/Discrete.lean` and appended a `#print axioms` query for each theorem in a second run via `lean --stdin`. Both runs succeeded. Seven theorems use no axioms, four use only `propext`, and the two remaining theorems (`searchSpec` and `squareTiles`) use `propext`, `Quot.sound` and `Classical.choice`. The 13 names differ from the printed names. For instance, the exposure result is `interlock` in print and `blockExposure` in the companion, with a pair of implications in print and a logical equivalence in the companion. This check covers the companion only. The 376 original declarations need a separate reproducible build.

## Course guide

| Page | Edit |
|---:|---|
| 1 | Caption the triangle with the adjacent-sum rule and a pointer to p. 85. Put the edition date beside the toolchain version so readers can identify the correct download. |
| 2 | Split the single guide entry into links for notation, methods and routes. Separate the index on p. 210 from the verification notes on p. 212. |
| 3 | Replace the unresolvable chapter path with a working download. Until then, show how to paste `pack` beneath `import Std` in a fresh file. Display the goal after the first `intro`. |
| 4 | Add the paired calculations “3 − 5 = 0 in Nat” and “3 − 5 = −2 in Int”. Use 7 divided by 2 to distinguish a natural quotient from rational division. |
| 5 | Replace the ambiguous advice about `simp only` with `simp only [h]` and show which rewrite it allows. Distinguish an open goal depending on a variable from a closed computation for `decide`. |
| 6 | Replace the unexplained project commands with separate instructions for the PDF archive and the repository. Add p. 66 to the computing route before recursive correctness arguments. Move bibliographic detail to p. 212. |

## 1. Logic and proofs

| Page | Edit |
|---:|---|
| 7 | Ask the reader to mark the failing row before revealing the caption. Define T and F and state that the table uses two-valued semantics. |
| 8 | Keep the verbal proof of currying. Replace the duplicate listing from p. 3 with a diagram showing where the pair is built and split. In the example spell out why a contradiction supplies any conclusion. |
| 9 | After both questions, hint that the converse needs a true input and a false output. In the answer mark both occurrences of the same proof of P. |
| 10 | Separate the safety rule from the automatic trigger in a two-row table. Give one state allowed by the former and excluded by the latter. Explain how the pair of arrows becomes an equivalence in the companion. |
| 11 | Label the clause used in each solution. For the weaker contract, check all three truth values against both arrows so the consistency test is visible. |
| 12 | Justify 2^k by choosing one of two values independently for each variable. Mark the two occurrences of the common condition in the distributed expression. |
| 13 | Mark the exact use of excluded middle in the forward clause conversion. Follow it with the reverse argument, which only inspects the supplied disjunction. |
| 14 | Complete the least-element comparison with Nat and Int. Use the same candidate and show why subtracting one destroys minimality in Int. |
| 15 | Contrast reusing one witness with having two unrelated witnesses. On Bool, equality to true and equality to false are separately satisfiable but never simultaneous. |
| 16 | Draw the two-by-two diagonal table described in the text. Trace a row choice and then test each column against both rows. |
| 17 | Put the quantifiers above the two request games. Show that choosing n = m is legal only after the fixed response has been announced. |
| 18 | Write the intermediate clause “remote or logged” above the second use of resolution. Name the final simplification from “logged or logged” to “logged”. |
| 19 | Keep the same symbol for the hidden individual throughout the proof. Add a hint to specialize the universal rule only after opening the existential. |
| 20 | In the numerical example, separate the witness 21 from the proposition asserting existence. Show the equality 42 = 2 × 21 beside the proof application. |
| 21 | Insert the chain 2a ≤ 2a + n = 2b before taking b − a. Ask what would happen if the same subtraction were attempted in the other order. |
| 22 | Draw two consecutive half-open intervals at 36, 38 and 40. Mark both 37 and 38 to make the strict endpoint part of the uniqueness proof. |
| 23 | Use n = 2 from the first problem to identify the precise strict inequality needed by the second. Spell out the entire contradiction m < 2(j+1) ≤ 2i ≤ n ≤ m. |
| 24 | Rename the capstone “Recovering endpoints from two reports”. Place the two admissible triples beside the definition of exactly one. |
| 25 | End with the equivalence between endpoint agreement and existence of a middle signal satisfying both reports. Mark the direction using classical reasoning and link the triangle obstruction to p. 137. |

## 2. Sets, functions and matrices

| Page | Edit |
|---:|---|
| 26 | Distinguish the three row indices, five column indices and possible entry values. Give one explicit type for each of a membership predicate, a sequence and a matrix. |
| 27 | Rename “membership tests” to “membership predicates” to avoid suggesting a decision procedure. Label separately the use of propositional and function extensionality. |
| 28 | Put x ∈ S, S ⊆ T and S ∈ 𝒫(T) on one line. For the reverse implication, trace a single arbitrary x from U to S to T. |
| 29 | Draw both Boolean inputs mapping to 0. Write the two sides of the failed image equality as the empty set and the singleton {0}. |
| 30 | Name the second assumption “injectivity” and link it to p. 31. In the solution show the middle equality f(x) = y = f(z) before identifying the two witnesses. |
| 31 | Label the arrows with their domains. Under the shift example, show explicitly that the reverse composition sends 0 to 3, explaining why recovery holds in one direction. |
| 32 | Display g(y) = g(f(r(y))) = r(y) and annotate the two inverse laws in the order used. Ask where function extensionality enters. |
| 33 | Introduce the induction hypothesis as a sentence with m fixed and n varying. Mark the split at index m in the five-term example and show that the suffix restarts at local index zero. |
| 34 | Draw the two nonoverlapping strips and corner added to a 3 × 3 square. Give the check n = 0 separately and refer forward to the recurrence on p. 66. |
| 35 | Tabulate the first three rows of the less-than example, and flip their diagonal. Explain why this finite picture illustrates the construction while the proof handles every index. |
| 36 | Make the target subtype of even naturals explicit. Separate the three obligations of landing in the subtype, hitting every member and avoiding collisions. |
| 37 | Expand the first coordinate in symbols so the two coefficients of x and y can be read off. State whether a matrix entry counts moves from the column index to the row index. |
| 38 | Place the two outputs for (1,0) side by side. Explain why one differing column proves inequality while two agreeing columns prove equality in this dimension. |
| 39 | Add a strip of positions 0 through 5 with source and local index. Label the first direction as recovery here and point to p. 40 for the other half of the announced bijection. |
| 40 | Write the two compositions with the appropriate identity maps. Insert n = 2⌊n/2⌋ + n mod 2 in the replay proof, then identify the preimage explicitly. |

## 3. Algorithms and growth

| Page | Edit |
|---:|---|
| 41 | State the true-below-13 convention before the diagram. Add the successive candidate counts 8, 4, 2, 1 for readers who cannot distinguish the shading. |
| 42 | Write the list induction step as “head matches or key occurs in tail”. On the repeated-key trace, circle the unexamined suffix and distinguish success from returning an index. |
| 43 | Insert the membership-in-concatenation lemma in words, with its empty-list case. Give an input where both chunks contain the key to clarify inclusive disjunction. |
| 44 | Display ∃c > 0, ∃N, ∀n ≥ N before the transitivity proof. Label the threshold max(M,N) and the multiplier ab separately. |
| 45 | Introduce the negation of the bound before choosing n. Highlight that the counterexample n = c + N + 1 depends on both proposed constants. |
| 46 | Add a two-column trace of the equal-length inputs. Mark the first successful comparison and show which suffix contributes zero to this cost model. |
| 47 | Combine the universal upper bound with the family of attaining inputs in a boxed worst-case statement. Give a last-position hit as a counterexample to the converse of the miss lemma. |
| 48 | Show that each new width is at most ⌊(r−l)/2⌋ and use the strict bound to close the step. Distinguish width from candidate count. For a singleton with rounds left, explain why the test is false at the cut. |
| 49 | Retitle the second question “A guarantee for 1,024 possible cuts”. Its proof establishes sufficiency. Add a link to the decision-tree argument on p. 156 for the matching lower bound. |

## 4. Number theory and cryptography

| Page | Edit |
|---:|---|
| 50 | Label the common horizontal time axis beneath both clock tracks. Add a vertical guide through the shared tick and link the caption to the capstone. |
| 51 | Separate the tray and clock conventions into two short paragraphs. Put natural-number types next to the first occurrence of the symbols and give the inventory answer a unit. |
| 52 | Set the zero-divisor and clock questions in distinct blocks. Name the positive-modulus convention beside the clock statement and explain the underscore on the Lean parameter. |
| 53 | Put place values directly under their bits. Mark the low end with a text label so the reading order remains clear in monochrome. |
| 54 | Use the same typography for a Boolean bit and the numeral representing its value throughout both answers. Show the padding end of the word graphically. |
| 55 | Separate the prime definition and the common-divisor lemma with distinct subheadings. Align the successive equal signs in the worked example. |
| 56 | Put the finite check into a compact labelled table. Keep the two directions of the uniqueness argument in separate sentences and place the zero-input note alongside its conclusion. |
| 57 | Mark the starting position on a small dial. Replace the two running lists with aligned columns and keep the modulus visible in each heading. |
| 58 | Give the two directions of the second answer separate paragraph labels. Keep time and dial position in distinct type styles throughout. |
| 59 | Change “Odd stride” to “Stride three in an eight-bank model” to match the theorem. Put the assumptions beside the heading and separate lane, address and bank in the example. |
| 60 | Use a shared legend with p. 59. Keep the lane bounds in the question when wrapping the text and label each row of the comparison by stride. |
| 61 | Keep the scope statement before the example. Link directly to §2.3 and use matching letters for the text and the Lean declaration. Set the Boolean example apart as a worked illustration. |
| 62 | Place the domain and codomain labels above each arrow in a new interface diagram. Use matching names for the two stages in the question, solution and proof. |
| 63 | Reuse the two clock tracks from p. 50. Put the example of a first occurrence in a separate panel below the general statement for these two clocks. |
| 64 | Draw the interval endpoints explicitly in the gap question. Move the final observation about different clocks into a labelled extension to distinguish it from the two solved exercises. |

## 5. Induction and recursion

| Page | Edit |
|---:|---|
| 65 | Label the new pieces 4, 4 and 1. Ask which part of the border would be counted twice if both strips had length five. |
| 66 | Link the recurrence to p. 34. Separate the four one-sided growth steps from the concentric picture, where two complete rings add 36 and 44 tiles. Both count the same difference of areas. |
| 67 | Compare the two-step increment with the expansion of (n+2)². For the lower bound, mark the sole fact about each summand that the induction uses. |
| 68 | State the inductive proposition as an implication with the threshold inside it. Explain why the two arguments passed to the induction hypothesis certify strict decrease and admissibility separately. |
| 69 | Close the threshold argument by combining the impossibility of seven with the result for all n ≥ 8. Give the least-counterexample reading of the second solution alongside induction. |
| 70 | Draw the three-tip tree before and after reflection. Label the two children so that each induction hypothesis refers to a visible subtree. |
| 71 | Move the warning about unary nodes next to the extra-tip formula. Here contrast preservation of a count with equality of the whole ordered tree by displaying two different shapes with three tips. |
| 72 | Align the exponent, recursive return and multiplication at each step of the three-bit example. Identify reuse of the single tail result before calling the procedure fast. |
| 73 | Point back to the padding argument on p. 54 and specify how the two decoding definitions correspond. Add the empty bit list as a quick check on the product law. |
| 74 | Tabulate counter, accumulator and invariant value, starting with (4,7). Mark the decreasing counter separately so a preservation argument cannot be mistaken for termination. |
| 75 | Add a trace with different run lengths that produce equal outputs from different starts. For example, one step from 3 and two steps from 0 both yield 6. |
| 76 | Define `some n` and `none` before the code. Draw the stack after each instruction for 2 + (3 + 5), ending at [10]. Show why addition always has two operands in this compiled fragment. |
| 77 | Underline the two specializations of the compiler theorem in the swap proof. Use 5 − 3 versus 3 − 5 to isolate exactly where commutativity matters. |

## 6. Counting

| Page | Edit |
|---:|---|
| 78 | Number rows and columns from zero and name the subset size on the horizontal axis. Mark one interior entry and its two parents, then point back to the cover. |
| 79 | Print the fabric-by-cut grid as a two-by-two table. Repeat a fabric label once and distinguish the number of positions from the number of distinct designs. |
| 80 | Give a specific pair of unequal row lengths, such as two cuts for one fabric and three for the other. Ask why the five outcomes require an addition here. |
| 81 | Show the inequality left after removing a head of size at most k. In the server example, distinguish a witness for an occupancy value from a server index. |
| 82 | Place the equal-load list next to one of the same length and sum with an overloaded box. Explain what happens at equality to the guarantee of overflow. |
| 83 | Promote the local `shift` identity to a named lemma before the main proof. Count all attempted extensions as valid extensions plus repeated candidates. This argument also covers impossible team sizes. |
| 84 | Give the small table of P(3,k) for k = 0 through 4. Use it to distinguish one empty order, six complete orders and zero overfull orders. |
| 85 | Mark the prefix ending at k on two adjacent rows. Contrast inclusion of index k here with the length-k sum on p. 33. |
| 86 | Write the doubling step explicitly. After putting k = n in the shifted identity, the extra entry is C(n,n+1) = 0, so both old sums equal the same row total. |
| 87 | Encode (2,0,3) with adjacent bars and recover the three occupancies. Label the formal theorem as equality of two recursive counts. Add a separate encoding and decoding proof to formalize the distribution interpretation. |
| 88 | Show the six positive triples by grouping permutations of (3,1,1) and (2,2,1). Keep b for the number of separators throughout, including the closing note. |
| 89 | Label the two output blocks by their leading bit. Add a duplicated mask to an example list to show why the membership equivalence alone cannot establish unique generation. |
| 90 | Complete the no-duplicates argument by explaining how a repeated entry would leave fewer than 2^n distinct words. Mark the proof of that consequence separately from the checked length calculation. |
| 91 | Draw a 6-by-4 grid of cross-machine choices alongside the two internal counts. Mark the assumption that each job lies in exactly one of the disjoint groups. |
| 92 | Separate the change in conflicts from the final total. Starting from (6,4), compute 21 before the move and 20 after it. Explain how strict descent leads to balanced loads. |

## 7. Discrete probability

| Page | Edit |
|---:|---|
| 93 | Mark the row total 20 and the column total 117. Ask which one to divide 18 by in each direction of conditioning. Identify the different numerical model used in the repository companion. |
| 94 | Label the 36 ordered die pairs as equiprobable by fairness and independence. Contrast the single way to obtain sum two with the six ways to obtain sum seven. |
| 95 | Separate the assumption that disjoint weights add from the fraction identity Lean proves. Add a one-outcome overlap where adding twice gives the wrong union probability. |
| 96 | Display the four nonnegative cell weights in a two-by-two table with marginals. In the die example, compare the two favorable outcomes with the three retained outcomes before dividing fractions. |
| 97 | Rename the first problem “Independence of the complement”. At b = 1 the product law still holds while conditioning on the complement is undefined. |
| 98 | Reuse the labels on p. 93. Derive the denominator as 18 + 99 and write both 18/20 and 18/117 beside their different questions. |
| 99 | Compare both priors using populations of 2,000 so the flag totals are directly comparable. For p = 0 or 1 describe the rates as specified model parameters since one group is absent. |
| 100 | Put the possible values, weights, contributions to the mean and squared-deviation contributions in four columns. Explain why the two numerical answers of three generally have different units. |
| 101 | State 0 ≤ p ≤ 1 for the Bernoulli interpretation. Check p = 0, 1/2 and 1 against the variance formula and identify the deterministic cases. |
| 102 | Derive the single-success weight as (a − j) + (b − j). Move the admissible range for j from the next page into the model definition. |
| 103 | Compare opposite, independent and identical fair bits in three rows. The common mean is one, with variances 0, 1/2 and 1 respectively. Define covariance before using its name. |

## 8. Advanced counting techniques

| Page | Edit |
|---:|---|
| 104 | Label the square-first and domino-first blocks and put the five ordered tile widths beside their drawings. Add a pointer to the cut argument on p. 118. |
| 105 | Say explicitly what counting the generated lists establishes. Add the separate argument that removing the first tile gives a unique shorter tiling and that prefixing reverses this operation. |
| 106 | Contrast the empty list of tilings with a singleton containing the empty tiling, using both the Lean expressions and the counts zero and one. Use the first two counts to explain the offset in strict growth. |
| 107 | Factor the characteristic polynomial in the integers, then check the candidate in Nat. Display the two equalities carried together through each induction step. |
| 108 | Turn the observation about initial values 1,0 into a short impossibility proof. At the first step a(2) + 6 = 0 contradicts nonnegativity. Distinguish existence from uniqueness. |
| 109 | Label the four levels of the merge tree with their counts of merges and per-merge budgets. Preserve the word “budget” until an implementation and a matching worst-case input are proved. |
| 110 | Write the two-sided inequality for h ≥ 2 in a single line. State that extending it to arbitrary lengths requires a new argument about unequal halves. |
| 111 | Show the first four terms of the series for r = −2, with a second row shifted by one. Explain that coefficient multiplication by this polynomial uses at most two terms per output coefficient. |
| 112 | Work the first difference of a short cumulative sequence, including index zero. Explain how equality of series gives an equation at a selected coefficient before applying induction. |
| 113 | Give the two occurrences of 2 separate observation indices. Put the four Boolean cases in a two-column equality check for the union-plus-overlap identity. |
| 114 | Make the words “single entry” visible in the exercise title. Add the missing induction step needed to sum the three-test identity over a list, with zero contribution from the empty list. |
| 115 | Draw days 1–15 and mark day 15 twice. Explain why the total number of occupied days is seven even though there are eight task occurrences. |
| 116 | State the floor-division result in additive form first to avoid truncated subtraction. Verify the count immediately before, at and after day 15. |
| 117 | Show three coefficient lines for degrees zero, one and a general n+2. Link the integer sequence to the natural count on p. 105 by matching the initial values and the recurrence. |
| 118 | Draw the two cases at the cut for m = n = 1. Four tilings avoid the cut and one crosses it. Label the combinatorial proof and the recurrence proof as distinct routes to the identity. |

## 9. Relations

| Page | Edit |
|---:|---|
| 119 | Label the new arrow as a two-step consequence via b. Explain that a full closure may require more iterations, and that allowing zero steps also adds every diagonal pair. |
| 120 | Define a relation in Lean as a proposition for each ordered pair. State that sharing a project may fail transitivity, and use the theorem only after checking both hypotheses. |
| 121 | Mark the active set {1} in the missing-diagonal example. The claim on p. 120 applies there even though it fails to give reflexivity at zero. |
| 122 | Print the two witness rows, their projections and the recombined row in three aligned columns. Underline the matching course and the room equality supplied by the dependency. |
| 123 | Mark the fabricated triple in the join and the conflicting bits in its original predicate. In the alternate dependency proof identify which supporting row is retained. |
| 124 | Give a two-state Boolean product entry as an explicit OR of two ANDs. Explain the switch from column-vector action on p. 37 to rows as starting states. |
| 125 | Draw x → u → v → z once and bracket each of the two ways of composing it. Show how the same intermediate states give witnesses in both directions. |
| 126 | Split the closure argument into four claims. Label where stays, embedded edges, concatenation on p. 127 and the minimality lemma discharge each claim. |
| 127 | Explain why induction follows the second trip when the constructor appends an edge. Show that strict increase alone excludes a stay, which is why the containing relation is ≤. |
| 128 | Draw the chain from x through w to y and name the edge that needs reversing. Distinguish the general equivalence-relation theorem from its shared-label special case in the repository. |
| 129 | Give three differently labelled objects and let a constant second map merge them. Explain why coarsening can merge classes but cannot split one. |
| 130 | Plot (6,4), (2,9) and (6,9) with named axes. Draw both upper sets so their intersection shows the least feasible machine. |
| 131 | Use the same requests to compute the either-job requirement (6,9) and the concurrent exclusive requirement (8,13). Label the different quantifiers in those two questions. |
| 132 | Give the preorder definition before the example. Ask the reader to follow u → x → y → v, with the two within-component moves marked, before proving the reverse implication. |
| 133 | Define the order on actual component tickets. Use representative independence, reflexivity and transitivity to assemble the order. The theorem `equalTickets` supplies the antisymmetry step. Spell out why tickets agree exactly for mutually reachable vertices under reflexivity. |

## 10. Graphs

| Page | Edit |
|---:|---|
| 134 | Label each vertex with its contribution to 2 + 3 + 2 + 3. Mark both ends of a selected edge and link to the multigraph convention on p. 151. |
| 135 | Put the one-way hearing reports and the resulting undirected edge side by side. Split the target “smallest simple graph” into simplicity here and containment and minimality on p. 136. |
| 136 | Put the hypothesis that x reports y directly into the first question. An unreported direction can still become adjacent by the reverse report, so the hypothesis changes the meaning of the equivalence. |
| 137 | Draw the two terminal banks with 1 and 2 on one side and 5 on the other. Label the distinction between an arbitrary bipartite graph and the complete bipartite example. |
| 138 | Draw a five-cycle with its alternating partial coloring to rule out the converse of the triangle obstruction. Give the failed last edge a label as well as a color. |
| 139 | Show the two 2 × 2 adjacency matrices for Up and Down. Perform the row and column swaps, and explain why swapping only rows changes which loops occur. |
| 140 | Display U → V → W and the return arrows under it. Write g ∘ q next to the inverse of p ∘ f and state why diagonal preservation alone cannot certify isomorphism. |
| 141 | Contrast the first-edge constructor here with the last-edge constructor on p. 126. Use the same three-station trip to demonstrate both induction orders. |
| 142 | Draw the odd and even stations as two disjoint tracks. In the abstract converse, check containment of x, exclusion of y and closure in three separate lines. |
| 143 | Draw both directions of each spoke. Align the five vertex visits with the four arrows in the trail. Define the difference between a closed trail and a vertex-simple path before using the tests. |
| 144 | Show the two conflicting required tail lengths, four and two. Add a reminder that a general vertex permutation still requires a check of successive edges. |
| 145 | Draw the three weighted arrows. Place the route cost 7 below the two edges through 1 and keep it labelled as an upper bound until the next page. |
| 146 | Tabulate the three edge slacks 0, 0 and 2. State the two quantified claims side by side, one feasible cost of seven and a lower bound of seven for every competing route. |
| 147 | Keep “for the two moves” in the title. Add drawings of the point, path and closed triangle with the exterior face marked. State the geometric lemma needed to cover arbitrary connected plane drawings. |
| 148 | Name the side-count assumptions before each candidate. Show why a single bridge is incident to two sides of the same face. Label the numerical contradictions as conditional and list the embedding facts still needed for a graph-theoretic proof. |
| 149 | Cite the triangle argument on p. 138 and reuse it for jobs 0, 1, 2. Replace the repeated bit-case explanation with a drawing of the first five jobs and their conflicts. |
| 150 | Show the first two periods of the schedule. Combine the two-slot obstruction and the three-slot construction into one conclusion, and explain how a smaller palette embeds in Bool. |
| 151 | Print the flattened endpoints for the loop and the two parallel edges alongside their degrees [4,2,0]. Explain exactly which duplicates are allowed on the roster. |
| 152 | Follow the odd total of thirteen with the stronger parity consequence that an even number of vertices have odd degree. Prove it by grouping the odd summands, and identify it as an extension. |

## 11. Trees

| Page | Edit |
|---:|---|
| 153 | Put the three words next to their leaves and show how many three-bit continuations each has. Link the counts directly to the slots on p. 164. |
| 154 | Justify uniqueness of the simple path by showing how two distinct paths would give a cycle. Distinguish the count of forks here from the count of all internal nodes on p. 71. |
| 155 | Sum outgoing edges by parent type in a three-row table. Check the single-leaf tree and a chain of links before substituting the leaf formula. |
| 156 | Draw the depth-two quiz with an early verdict. Make explicit the injection from distinguishable cases to leaves needed to turn a structural count into a decision lower bound. |
| 157 | Compare twenty cases with capacities 16 and 32. Add a brief worked example of restricted questions that cannot separate two cases even if the tree has enough leaves. |
| 158 | Use the same tree for the three traversal lists and its reflection. Color or bracket the root, left block and right block so the reversal of concatenation is visible. |
| 159 | Show two distinct trees with equal inorder lists, for example a root 1 with right child 2 and a root 2 with left child 1. Explain why the involution proof needs the tree structure. |
| 160 | Title the formal result “Decreasing parent ranks imply root reachability”. Write adjacency as a separate condition. The type of `reaches` contains a parent map and a rank but no ambient graph. |
| 161 | Finish the finite argument in prose. Distinct nonroot selections give n − 1 edges, and root paths give connectivity. Prove or explicitly import the connected n − 1 edge criterion before concluding the result is a tree. |
| 162 | Draw the triangle and list all three edge omissions with their costs. Make the correspondence between these choices and all spanning trees of this graph explicit before minimizing. |
| 163 | Give the three costs for (3,7,7) next to the two distinct omitted edges. Add a graph with a costly bridge to show why globally deleting the heaviest edge need not preserve connectivity. |
| 164 | Specify “full binary code tree” in the equality statement. Give the disjoint sets of three-bit extensions of 0, 10 and 11. Distinguish the recursive slot count from a theorem for arbitrary prefix-free word lists. |
| 165 | Explain what counts when the budget is below tree height. Compare a truncated full tree with the incomplete prefix code {0,10}, whose fractional sum is 3/4. Restrict the closing equality to the hypotheses of p. 164. |

## 12. Boolean algebra

| Page | Edit |
|---:|---|
| 166 | Write sum = 2 × carry + low bit above the last two columns. Mark the final row as the first point where the two-bit reading matters. |
| 167 | Print the ordered four output values beside the equality detector. Show how two uses of function extensionality lead to four closed goals after case splitting. |
| 168 | Give a four-row table matching the two output bits to each unary function. Compare the number of input rows with the number of possible output columns. |
| 169 | Draw a selector with its false and true branches labelled. Use the same input order as on p. 167 and show which minterms survive for exclusive OR. |
| 170 | In the first solution evaluate one row with a false coefficient to distinguish the matching pattern from its output. For redundancy, identify exactly where function equality replaces a case split. |
| 171 | Diagram the four-gate circuit with a single shared wire. After proving the three gate identities, derive completeness for positive finite arities by recursively splitting on an input, including a way to express constants. |
| 172 | Show the four numerical equalities behind the half adder alongside the truth table. Say which wires the gate count includes before discussing sharing. |
| 173 | Add the Karnaugh map promised by the introduction, with columns in order 00, 01, 11, 10. Outline the two groups that already cover y ∧ z. |
| 174 | Place the two witness rows with y = true and z = false together. Spell out why dependence on x gives a lower bound on inputs while the number of gates still depends on the basis. |
| 175 | Draw the two-stage trace of 3 + 1 and label the final bit with weight four. Explain that `ripple` returns the numerical value in Nat, including the final carry. |
| 176 | Display the induction hypothesis with arbitrary carry. Substitute the newly computed high bit visibly. Compare the exact result four with the two-bit output zero if the final carry were discarded. |

## 13. Models of computation

| Page | Edit |
|---:|---|
| 177 | Insert a row for the previous bit, including the initial zero, so the change output can be recomputed column by column. |
| 178 | Draw the derivation of (()) as two nested applications of the wrapping rule. Label the corresponding length witness at each node, starting with zero. |
| 179 | Add the word “)(” as a challenge to the converse of even length. Prove that a nonempty derivable word starts with an opening parenthesis, including the empty-left case of a join. |
| 180 | Draw the two states with input and output labels on the transitions. Trace both reconstruction and encoding for 0110, showing their common state after the first bit. |
| 181 | Give the two one-symbol runs as a table of initial state, input and output. Point to the exact shared-state hypothesis on p. 180 that the example drops. |
| 182 | Define `foldl` with its two recursion equations before introducing the concatenation law. Mark the states before and after the split of 1011 into 10 and 11. |
| 183 | Write out the contrapositive for a fixed accepting predicate. One suffix with differing verdicts implies distinct prefix states. Link this result to p. 188. |
| 184 | Tabulate both coordinates after each bit of 1101. Name the initial convention of the last-bit test for the empty word. |
| 185 | Show the four possible pairs of final verdicts under intersection and union. Explain why the Cartesian product bounds the available state count even if some pairs are unreachable. |
| 186 | Draw three adjacent cells at −1, 0 and 1 before and after the tick. Label the theorem as a statement about the tape update, leaving finite control and halting outside its scope. |
| 187 | Trace the two writes with different symbols. Show which coordinate is restored and which cells may have changed when the head returns. |
| 188 | Narrow “every distinct prefix length” to “different lengths of all-zero prefixes”. Contrast equal counts with the stronger requirement that every zero precede every one, using 1010 as an example. |
| 189 | Call the assumption a sequence-collision property and point directly to its proof for `Fin n` on p. 205. Write the suffix as a function of the selected prefix length to clarify the quantifiers. |

## Mathematical toolkit

| Page | Edit |
|---:|---|
| 190 | Label 8 as included and 16 as excluded. Add return links to the cancellation, search-budget and accumulator problems motivating appendices A, B and C. |
| 191 | Specify comparability of distinct points and irreflexivity in the opening definition. Explicitly identify that the proof uses neither transitivity nor completeness of an order. |
| 192 | Show the images of 0, 1 and 2 under subtraction of two on Nat. Indicate the failed strict-order hypothesis, then compare the same calculation on Int. |
| 193 | Add 13 from p. 190 to the interval examples, and distinguish the mathematical domain of the logarithm from Lean’s total function at zero. Name the library bounds used in the forward implication. |
| 194 | Contrast the ten-bit capacity for values through 1,023 with the eleven bits required for 1,024. Add the separate convention for representing zero, since the theorem concerns positive integers. |
| 195 | Place the loop pseudocode beside the recursion. Add a nonpalindromic word to the trace from seed three, since 101 alone cannot reveal an accidental reversal of input order. |
| 196 | Give the concatenation equation in terms of prefix value, suffix width and suffix value. Check it on 10 followed by 01 so that the leading zero of the suffix affects the shift. |

## Further proofs and reference

| Page | Edit |
|---:|---|
| 197 | Explain the jump from appendix C to extension E, or label the sequence consistently as extensions. Add a pointer from E.4 to the two final machine results and identify the colliding paths by labels as well as color. |
| 198 | Separate the existence lemma from the motivating question. Connect the definition using natural divisors to the bounded notation on p. 55. Keep the composite example beside the distinction between a number and one of its factors. |
| 199 | Mark the quantified conclusion in a separate line and label the two earlier results used in its proof. Give the empty-list case when passing from finite lists to upper bounds. |
| 200 | Put n and k beside their separate meanings, row and degree. Write the first two partial polynomials so the role of the extra factor y is clear before the weighted identity. |
| 201 | Display the substitution k = n and the vanishing term C(n,n+1). State that the checked theorem uses natural inputs. Link the specialization at x = y = 1 to p. 86. |
| 202 | Give the dictionary T(n) = F(n+1) explicitly beside the cut picture. Mark the no-crossing and crossing cases, including why the latter contributes zero when either strip is empty. |
| 203 | Draw the first three nonempty rectangles. Put the empty-sum base case on its own line so the geometric argument begins only with positive lengths. |
| 204 | Use a table with an empty slot at the deleted label. Explain why surviving labels on opposite sides have disjoint output ranges, including deletion at either extreme. |
| 205 | Separate the case of an immediate repeat of the first label from the compression case. Show why the resulting indices must each be increased by one. Link back to the assumption on p. 189. |
| 206 | List the exact imports for the three sections and give a working lesson download. Under the input 110 place the two conventions side by side, with the reversal that makes them agree. |
| 207 | Name the three rewrites in the adapter proof and underline the second reversal. State what the empty word means at base zero before using the zeroth-power convention. |
| 208 | Change the heading to “A short input that exposes a mistake on the equal-counts problem” or give the target language in a subtitle. Show the n+1 visits to states made by the successive prefixes, counting the starting state as the empty prefix. |
| 209 | Display 2i < i + j < 2n under i < j ≤ n. Spell out which word fails in each verdict case. For n = 1, test the empty word and a single zero to show the strict bound concretely. |
| 210 | Remove initial articles from sorting keys. Merge “A binary search guarantee” and “Binary search” under one heading with subentries for the proof, example and counterexample. Add “conditional probability” at p. 96. |
| 211 | Give “left inverse” its definition at p. 31 and its application at p. 61. Replace the broad permutation-generation entry for p. 89 with “subset generation by masks”. Index “reflexive transitive closure” at p. 126. |
| 212 | Remove the phrase “uploaded eighth edition”. Give the complete project a versioned link, list the build and audit commands, and identify which edition each log covers. Distinguish the PDF’s 376 results from the 13 companion theorems checked above. |

### Release checks

- Read the first route in order from a fresh checkout. Each use of a local definition, prior result or imported lemma should have a working reference.
- Compare the English statement of every numbered item with its elaborated type, including hypotheses and the model of the underlying objects. Track correspondence separately from successful compilation.
- Test links from the contents, index and proof pages after repagination. Check the diagrams in monochrome and verify that exercises can be attempted with the answers covered.
- Have a first-year reader explain the failed converses on pp. 9, 29 and 138, then reproduce the binary-search and finite-state arguments without the Lean listings. Revise any step that requires guessing an unstated definition or invariant.
