# Discrete Mathematics with Lean 4 · Fourth edition

[Read](https://aitobit.github.io/math-books/read/discrete/) · [Verso](https://aitobit.github.io/math-books/MathBooks/Discrete/) · [PDF](../Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf) · [Proof index](https://aitobit.github.io/math-books/verification/Discrete/) · [Source](../MathBooks/Discrete.lean)

The first column refers to the [253-page third edition](https://github.com/AItoBit/math-books/blob/d92c705a9be1ab45a646d8ff0716c815f9280aba/Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf). The second links to corresponding chapters, lessons or retained declarations in the 310-page edition. Where an old page had no new heading or proof, the link leads to the surrounding lesson. Individual paragraphs and figures may have moved within that lesson.

## What changed

The book retains all 412 previously named results and adds 108. The 520 English items comprise 121 theorems, 60 lemmas, 151 worked examples and 188 exercises. All have named Lean proofs. The 94 lessons have individual scope notes, and the PDF places them on the relevant pages. The 87 tables and 39 drawings are shared with the reader and Verso.

Three further repairs from the [editorial](Discrete-253-d92c705.md) and [classroom](Discrete-253-classroom.md) reviews deserve particular attention.

* In §7.3, `fromCells` derives the posterior from four normalized cells with positive conditioning weights. Exercise 7.4.1 now allows both products to vanish. The theorem `endpoints` distinguishes the algebra at 2 from a probability law.
* In §11.2, `noTwoQuestions` rules out decoding five cuts from four transcripts, even if the second question is adaptive. In §11.4, `noReturn` excludes every nonempty parent cycle, while `missingEdge` shows why descent alone cannot certify adjacency.
* In E.2, `grow`, `partialSum` and `binomialSum` connect an explicit finite sum to the recursive polynomial for every truncation and then to the binomial theorem.

## Reproducing the checks

Use the [standalone project](https://aitobit.github.io/math-books/verification/Discrete/Discrete.zip) with Lean 4.36.0 and Std. Run `lake build`, `lake env lean Audit.lean` and `lake env leanchecker -v Discrete`. The [verification record](https://aitobit.github.io/math-books/verification/Discrete/verification.json) maps each proof to the English heading, the source line and the page where its Lean listing begins. The dependency check accepts only the standard axioms of propositional extensionality, choice and quotient soundness.

The check concerns the precise statements in Lean. Questions used to motivate a definition, modeling judgments and historical or reading notes are outside the count. In particular, the plane-move invariant assumes the stated construction rules, and the minimum-cost tree comparison has three vertices.


### Opening pages

| Original page | Fourth edition | Revision |
| ---: | --- | --- |
| 1 | [1](https://aitobit.github.io/math-books/books/Discrete.pdf#page=1) | Rows 0, 3 and 4 are labeled, a pair of parents explains the sum and the prediction for row eight returns in E.2. |
| 2 | [2](https://aitobit.github.io/math-books/books/Discrete.pdf#page=2) | The contents give separate destinations for the guide, the core chapters, A–C and all six extensions. |
| 3 | [3](https://aitobit.github.io/math-books/books/Discrete.pdf#page=3) | The same equality appears as a proposition, a Boolean comparison and a proof of the computed result. |
| 4 | [4](https://aitobit.github.io/math-books/books/Discrete.pdf#page=4) | The opening proof shows both goals after constructor, explains the two bullets and diagnoses a swapped pair of arguments. |
| 5 | [5](https://aitobit.github.io/math-books/books/Discrete.pdf#page=5) | Six questions link directly to the relevant investigations, after the course, computing and proof routes. |

### 1. Logic and proofs

| Original page | Fourth edition | Revision |
| ---: | --- | --- |
| 6 | [6](https://aitobit.github.io/math-books/books/Discrete.pdf#page=6) | The gate log gives a failed scan and an unprompted opening, leaving one complete truth table for the lesson. |
| 7 | [7](https://aitobit.github.io/math-books/books/Discrete.pdf#page=7) | The failed row refutes a proof map, and the proof compares passing a pair with passing successive arguments. |
| 8 | [8](https://aitobit.github.io/math-books/books/Discrete.pdf#page=8) | The contradiction and False.elim are separate steps, followed by a pause to identify which premise did the work. |
| 9 | [9](https://aitobit.github.io/math-books/books/Discrete.pdf#page=9) | A single assignment now tests both arrows before the transition to necessity and sufficiency in the sensor policy. |
| 10 | [10](https://aitobit.github.io/math-books/books/Discrete.pdf#page=10) · [11](https://aitobit.github.io/math-books/books/Discrete.pdf#page=11) | Parallel fault branches and necessarySuffices isolate the safety hypothesis before an independent test of feasibility. |
| 11 | [11](https://aitobit.github.io/math-books/books/Discrete.pdf#page=11) · [12](https://aitobit.github.io/math-books/books/Discrete.pdf#page=12) | The worked countermodel compares both idle triples and identifies the violated trigger before distinguishing feasibility from equivalence. |
| 12 | [12](https://aitobit.github.io/math-books/books/Discrete.pdf#page=12) · [13](https://aitobit.github.io/math-books/books/Discrete.pdf#page=13) | A two-row constructor table replaces the repeated forward proof and the reverse proof singles out the common first projection. |
| 13 | [13](https://aitobit.github.io/math-books/books/Discrete.pdf#page=13) · [14](https://aitobit.github.io/math-books/books/Discrete.pdf#page=14) | The case split is marked in the code, followed by a transition from a fixed formula to a predicate with varying input. |
| 14 | [14](https://aitobit.github.io/math-books/books/Discrete.pdf#page=14) · [15](https://aitobit.github.io/math-books/books/Discrete.pdf#page=15) | The denial consumes an explicit pair, blankColumn applies it on Bool and the band solution packages three checks for one natural. |
| 15 | [15](https://aitobit.github.io/math-books/books/Discrete.pdf#page=15) · [16](https://aitobit.github.io/math-books/books/Discrete.pdf#page=16) | The empty-domain table distinguishes who supplies the input, and separateWitnesses proves the two-element obstruction. |
| 16 | [17](https://aitobit.github.io/math-books/books/Discrete.pdf#page=17) · [18](https://aitobit.github.io/math-books/books/Discrete.pdf#page=18) | The diagonal table and proof label local and uniform choices separately and identify which column test fails. |
| 17 | [18](https://aitobit.github.io/math-books/books/Discrete.pdf#page=18) · [19](https://aitobit.github.io/math-books/books/Discrete.pdf#page=19) | The solution retains n + 1 and the refutation m < m, while the recap contrasts failure of uniformity with a blank row. |
| 18 | [19](https://aitobit.github.io/math-books/books/Discrete.pdf#page=19) · [20](https://aitobit.github.io/math-books/books/Discrete.pdf#page=20) | The branch table identifies the unused second premise, and equalSignsFail verifies that losing the negation invalidates resolution. |
| 19 | [21](https://aitobit.github.io/math-books/books/Discrete.pdf#page=21) | The solution names each local assumption, shows which supplies R x and leads directly to parity witnesses. |
| 20 | [22](https://aitobit.github.io/math-books/books/Discrete.pdf#page=22) | The 5 and 7 calculation precedes a general proof with separate witness construction and verification. |
| 21 | [22](https://aitobit.github.io/math-books/books/Discrete.pdf#page=22) · [23](https://aitobit.github.io/math-books/books/Discrete.pdf#page=23) | A single inequality and equality chain justifies natural subtraction and separates the two calls to omega. |
| 22 | [23](https://aitobit.github.io/math-books/books/Discrete.pdf#page=23) · [24](https://aitobit.github.io/math-books/books/Discrete.pdf#page=24) | The fourth interval and the exceptional zero boundary accompany separate existence and uniqueness arguments. |
| 23 | [24](https://aitobit.github.io/math-books/books/Discrete.pdf#page=24) | The interval for 37 is explicit, the hint avoids revealing the boundary and the solution eliminates all other labels. |
| 24 | [25](https://aitobit.github.io/math-books/books/Discrete.pdf#page=25) | The zero exception is beside the interval diagram, and the detector starts by testing inclusive disjunction on two true inputs. |
| 25 | [26](https://aitobit.github.io/math-books/books/Discrete.pdf#page=26) | The two possible bit triples, a short legend and labelled implications distinguish endpoint equivalence from reconstruction. |
| 26 | [27](https://aitobit.github.io/math-books/books/Discrete.pdf#page=27) | The triangle contradiction propagates a starting bit, the classical step is identified and square checks the contrasting four-cycle. |

### 2. Sets, functions and matrices

| Original page | Fourth edition | Revision |
| ---: | --- | --- |
| 27 | [28](https://aitobit.github.io/math-books/books/Discrete.pdf#page=28) · [29](https://aitobit.github.io/math-books/books/Discrete.pdf#page=29) | The chapter poses a single decoding challenge with quotient and remainder, defers recovery to 2.R and fixes the membership universe. |
| 28 | [29](https://aitobit.github.io/math-books/books/Discrete.pdf#page=29) · [30](https://aitobit.github.io/math-books/books/Discrete.pdf#page=30) | Two truth columns become an equality on Fin 2, and a counterexample on Nat separates the two extensionality steps from a change of domain. |
| 29 | [30](https://aitobit.github.io/math-books/books/Discrete.pdf#page=30) · [31](https://aitobit.github.io/math-books/books/Discrete.pdf#page=31) | The proof names membership levels and both arrows, emptyTest handles the empty set and the grid now lives in 2.6. |
| 30 | [32](https://aitobit.github.io/math-books/books/Discrete.pdf#page=32) · [33](https://aitobit.github.io/math-books/books/Discrete.pdf#page=33) | The converging arrows for the two singleton inputs explain why both preimage tests use one x whereas image witnesses may differ. |
| 31 | [33](https://aitobit.github.io/math-books/books/Discrete.pdf#page=33) · [34](https://aitobit.github.io/math-books/books/Discrete.pdf#page=34) | The second solution names distinct witnesses until injectivity applies, and the singleton argument now verifies the converse characterization. |
| 32 | [35](https://aitobit.github.io/math-books/books/Discrete.pdf#page=35) | Typed journeys and the shortened shift table lead into a verified counterexample to reversing the composition at zero. |
| 33 | [36](https://aitobit.github.io/math-books/books/Discrete.pdf#page=36) · [37](https://aitobit.github.io/math-books/books/Discrete.pdf#page=37) | shiftRange identifies the three missing outputs and checks one altered recovery rule without assuming that preimages have been chosen. |
| 34 | [37](https://aitobit.github.io/math-books/books/Discrete.pdf#page=37) | The three-term computation labels the inverse laws and the sequence section switches to an independent index i. |
| 35 | [38](https://aitobit.github.io/math-books/books/Discrete.pdf#page=38) · [39](https://aitobit.github.io/math-books/books/Discrete.pdf#page=39) | The five-term split precedes induction, whose hypothesis and added suffix term now sit together beside a zero-length check. |
| 36 | [39](https://aitobit.github.io/math-books/books/Discrete.pdf#page=39) · [40](https://aitobit.github.io/math-books/books/Discrete.pdf#page=40) | A five-cell L grows the square from side two to three and the closing question introduces exhaustive lists. |
| 37 | [40](https://aitobit.github.io/math-books/books/Discrete.pdf#page=40) · [41](https://aitobit.github.io/math-books/books/Discrete.pdf#page=41) | The typed diagonal proof distinguishes an index from its predicate, and a four-row matrix precedes the worked subset. |
| 38 | [41](https://aitobit.github.io/math-books/books/Discrete.pdf#page=41) | Every conjunct of evens has a named role, and evenComposites checks the exact domain of each inverse law. |
| 39 | [42](https://aitobit.github.io/math-books/books/Discrete.pdf#page=42) · [43](https://aitobit.github.io/math-books/books/Discrete.pdf#page=43) | The grid has moved from set theory to matrices, where row labels and both expansions specify exactly the operations on Nat. |
| 40 | [43](https://aitobit.github.io/math-books/books/Discrete.pdf#page=43) · [44](https://aitobit.github.io/math-books/books/Discrete.pdf#page=44) | A prediction precedes the second update and a time-ordered table tracks swap and projection from the identical input. |
| 41 | [44](https://aitobit.github.io/math-books/books/Discrete.pdf#page=44) · [45](https://aitobit.github.io/math-books/books/Discrete.pdf#page=45) | The proof identifies the exact fields recovered by h and k and asks for a corresponding pair of test families for streams. |
| 42 | [45](https://aitobit.github.io/math-books/books/Discrete.pdf#page=45) · [46](https://aitobit.github.io/math-books/books/Discrete.pdf#page=46) | Positions four and five are decoded together and the Lean proof labels pair equality and function equality separately. |
| 43 | [46](https://aitobit.github.io/math-books/books/Discrete.pdf#page=46) | A two-law table and a four-position trace lead to lostPosition, a checked counterexample when a single reading disappears. |

### 3. Algorithms and growth

| Original page | Fourth edition | Revision |
| ---: | --- | --- |
| 44 | [48](https://aitobit.github.io/math-books/books/Discrete.pdf#page=48) | A prediction distinguishes possible cuts from actual probes, and a duplicate key separates membership, first position and count. |
| 45 | [49](https://aitobit.github.io/math-books/books/Discrete.pdf#page=49) | The trace compares a first hit, recursion to a second hit and a complete miss, aligned with the alternatives for list membership. |
| 46 | [50](https://aitobit.github.io/math-books/books/Discrete.pdf#page=50) | Both implications of scanSpec are marked and a successful first chunk illustrates why equality of results need not imply equality of cost. |
| 47 | [51](https://aitobit.github.io/math-books/books/Discrete.pdf#page=51) | A two-row table asks for concrete multipliers and thresholds before separating witnesses from the eventual inequality. |
| 48 | [52](https://aitobit.github.io/math-books/books/Discrete.pdf#page=52) | The boundary cases 23 and 24 are evaluated once and addition of phases is distinguished from composition of bounds. |
| 49 | [53](https://aitobit.github.io/math-books/books/Discrete.pdf#page=53) | The quadratic challenge now has separate cutoff and strict growth tests, and the cost convention includes successful and empty runs. |
| 50 | [54](https://aitobit.github.io/math-books/books/Discrete.pdf#page=54) | Aligned traces label each inspected head and the universal bound identifies the strict early-termination case. |
| 51 | [55](https://aitobit.github.io/math-books/books/Discrete.pdf#page=55) | The quantifier order in tight separates worst-case from average cost, and stopInFirst proves that a successful prefix prevents further work. |
| 52 | [56](https://aitobit.github.io/math-books/books/Discrete.pdf#page=56) | The candidate interval is enumerated and keepCut proves which branch retains the midpoint, including the two-candidate test. |
| 53 | [57](https://aitobit.github.io/math-books/books/Discrete.pdf#page=57) · [58](https://aitobit.github.io/math-books/books/Discrete.pdf#page=58) | The budget proof converts strict width to weak count, and the three-probe review tabulates remaining rounds. |
| 54 | [58](https://aitobit.github.io/math-books/books/Discrete.pdf#page=58) · [59](https://aitobit.github.io/math-books/books/Discrete.pdf#page=59) | A two-survivor table explains the failure at cut 1 and distinguishes this run from the general decision-tree lower bound. |

### 4. Number theory and cryptography

| Original page | Fourth edition | Revision |
| ---: | --- | --- |
| 55 | [60](https://aitobit.github.io/math-books/books/Discrete.pdf#page=60) | A wheel with 17 moves separates quotient and position, and the divisor condition precedes any discussion of zero. |
| 56 | [61](https://aitobit.github.io/math-books/books/Discrete.pdf#page=61) · [62](https://aitobit.github.io/math-books/books/Discrete.pdf#page=62) | Zero divisibility is beside its definition, combine states its coefficient domain and the numeric witness is verified explicitly. |
| 57 | [62](https://aitobit.github.io/math-books/books/Discrete.pdf#page=62) · [63](https://aitobit.github.io/math-books/books/Discrete.pdf#page=63) | The wheel is closed out numerically before the bit table aligns each list entry with its weight and contribution. |
| 58 | [63](https://aitobit.github.io/math-books/books/Discrete.pdf#page=63) · [64](https://aitobit.github.io/math-books/books/Discrete.pdf#page=64) | Both reading orders for thirteen are identified, and the low-bit hint asks only about parity. |
| 59 | [64](https://aitobit.github.io/math-books/books/Discrete.pdf#page=64) · [65](https://aitobit.github.io/math-books/books/Discrete.pdf#page=65) | One high-zero example ends padding, and primeBoundary checks the roles of the size and divisor clauses on 0, 1 and 2. |
| 60 | [66](https://aitobit.github.io/math-books/books/Discrete.pdf#page=66) | A two-direction table and euclideanStep justify both forward remainder reduction and backward recovery before the primality exercise. |
| 61 | [67](https://aitobit.github.io/math-books/books/Discrete.pdf#page=67) | Both divisibilities are named in the uniqueness proof, and the common factor of three explains the change of modulus at the wheel. |
| 62 | [67](https://aitobit.github.io/math-books/books/Discrete.pdf#page=67) · [68](https://aitobit.github.io/math-books/books/Discrete.pdf#page=68) | The five-entry wheel table, a prediction at 10,004 and threeArrivals distinguish classes modulo five and fifteen. |
| 63 | [68](https://aitobit.github.io/math-books/books/Discrete.pdf#page=68) · [69](https://aitobit.github.io/math-books/books/Discrete.pdf#page=69) | The schedule ends before the bank model, where a new table compares stride-three cycles at two distinct bases. |
| 64 | [70](https://aitobit.github.io/math-books/books/Discrete.pdf#page=70) | The two stride sequences are compared at the point where dividing the address difference reduces the lane period to four. |
| 65 | [71](https://aitobit.github.io/math-books/books/Discrete.pdf#page=71) | distinct now rewrites each remainder with its own hypothesis, wrapLane checks the failure outside the range and the encoding maps have domains. |
| 66 | [72](https://aitobit.github.io/math-books/books/Discrete.pdf#page=72) · [73](https://aitobit.github.io/math-books/books/Discrete.pdf#page=73) | A typed two-stage diagram shows reverse decoding, and the unused-output prompt asks which additional identity would guarantee coverage. |
| 67 | [73](https://aitobit.github.io/math-books/books/Discrete.pdf#page=73) · [74](https://aitobit.github.io/math-books/books/Discrete.pdf#page=74) | The two attained and two unused pairs are explicit, and imageOfPad checks the precise scope of the reverse composite. |
| 68 | [75](https://aitobit.github.io/math-books/books/Discrete.pdf#page=75) | A compact one-period timeline precedes the short candidate list and distinguishes a representative from the least nonnegative solution. |
| 69 | [76](https://aitobit.github.io/math-books/books/Discrete.pdf#page=76) | The solution and Lean proof now isolate the positive gap from 1 through 34 and distinguish recurrence from the exclusion of intervening meetings. |

### 5. Induction and recursion

| Original page | Fourth edition | Revision |
| ---: | --- | --- |
| 70 | [77](https://aitobit.github.io/math-books/books/Discrete.pdf#page=77) | The opening counts the corner once, links odds to the indexed sum in §2.4 and derives induction from the recursive call. |
| 71 | [78](https://aitobit.github.io/math-books/books/Discrete.pdf#page=78) | The area equation precedes expansion, and jumpTwo proves induction with a stride of two from the cases zero and one. |
| 72 | [79](https://aitobit.github.io/math-books/books/Discrete.pdf#page=79) · [80](https://aitobit.github.io/math-books/books/Discrete.pdf#page=80) | After closing the lower bound, the lesson compares both induction hypotheses at n and shows why removing three tokens from ten leaves the admissible range. |
| 73 | [80](https://aitobit.github.io/math-books/books/Discrete.pdf#page=80) · [81](https://aitobit.github.io/math-books/books/Discrete.pdf#page=81) | The three base cases precede allLarge, which checks both inequalities at the inductive step and treats the order for 47 as a separate example. |
| 74 | [81](https://aitobit.github.io/math-books/books/Discrete.pdf#page=81) · [82](https://aitobit.github.io/math-books/books/Discrete.pdf#page=82) | Zero or one five-pack leaves seven or two tokens to buy in threes, and the next section compares numerical descent with the two subtree hypotheses. |
| 75 | [82](https://aitobit.github.io/math-books/books/Discrete.pdf#page=82) · [83](https://aitobit.github.io/math-books/books/Discrete.pdf#page=83) | The uneven tree has ordered children, count pairs and a precise two-child requirement at every fork. |
| 76 | [83](https://aitobit.github.io/math-books/books/Discrete.pdf#page=83) · [84](https://aitobit.github.io/math-books/books/Discrete.pdf#page=84) | The before, once and twice comparison distinguishes recovering a tree from merely recovering its number of tips. |
| 77 | [85](https://aitobit.github.io/math-books/books/Discrete.pdf#page=85) | The exponent-five trace follows every remaining bit list, fixed base and return value, while productCount proves the separate operation count. |
| 78 | [86](https://aitobit.github.io/math-books/books/Discrete.pdf#page=86) | The padded word gets an exact extra-square theorem and the solution distinguishes the common-exponent law for products from addition of exponents at a common base. |
| 79 | [87](https://aitobit.github.io/math-books/books/Discrete.pdf#page=87) · [88](https://aitobit.github.io/math-books/books/Discrete.pdf#page=88) | The table labels the decreasing counter, increasing accumulator and invariant, and a frozen hypothesis is tested at the first changed register. |
| 80 | [88](https://aitobit.github.io/math-books/books/Discrete.pdf#page=88) · [89](https://aitobit.github.io/math-books/books/Discrete.pdf#page=89) | The cut at (2,5) returns eleven from either start and shows why recovery requires a fixed remaining length. |
| 81 | [89](https://aitobit.github.io/math-books/books/Discrete.pdf#page=89) | The push and addition instructions are defined with top first, with separate names for the program suffix and stack tail. |
| 82 | [90](https://aitobit.github.io/math-books/books/Discrete.pdf#page=90) · [91](https://aitobit.github.io/math-books/books/Discrete.pdf#page=91) | The proof now supplies both continuation and stack arguments explicitly, and the emitted sequence sits beside its execution trace. |
| 83 | [92](https://aitobit.github.io/math-books/books/Discrete.pdf#page=92) | The swap calculation identifies the commutativity rewrite, tests subtraction and proves two different instruction lists can have the same stack effect. |

### 6. Counting

| Original page | Fourth edition | Revision |
| ---: | --- | --- |
| 84 | [93](https://aitobit.github.io/math-books/books/Discrete.pdf#page=93) | The opening enumerates the four paths in generation order and asks whether different paths can print the same value. |
| 85 | [94](https://aitobit.github.io/math-books/books/Discrete.pdf#page=94) | The repeated two-by-three grid separates six positions from three pairs and the induction proof identifies the row summand, remaining rows and empty case. |
| 86 | [95](https://aitobit.github.io/math-books/books/Discrete.pdf#page=95) | The example exchanges coordinates and tests order separately from length before defining a load and its sum. |
| 87 | [96](https://aitobit.github.io/math-books/books/Discrete.pdf#page=96) | The five server inequalities are added term by term to show why exceeding four means at least five jobs. |
| 88 | [97](https://aitobit.github.io/math-books/books/Discrete.pdf#page=97) | The load vectors (2,2,2) and (3,2,1) show that existence of a fit leaves room for overload at the same total. |
| 89 | [98](https://aitobit.github.io/math-books/books/Discrete.pdf#page=98) | Three named candidates illustrate two roles before the recurrences, with the meaning of k and the unique empty selection specified. |
| 90 | [99](https://aitobit.github.io/math-books/books/Discrete.pdf#page=99) | The proof first partitions orders by committee, then derives the factorial factor from Pascal’s split and the additive shift identity. |
| 91 | [100](https://aitobit.github.io/math-books/books/Discrete.pdf#page=100) | The boundary table compares k = n with k = n + 1, and committeeEdge proves both committee counts by cancelling a positive factorial. |
| 92 | [101](https://aitobit.github.io/math-books/books/Discrete.pdf#page=101) · [102](https://aitobit.github.io/math-books/books/Discrete.pdf#page=102) | The inclusive prefix definition is paired with two shifted copies of row three and an explanation of both endpoint zeros. |
| 93 | [102](https://aitobit.github.io/math-books/books/Discrete.pdf#page=102) · [103](https://aitobit.github.io/math-books/books/Discrete.pdf#page=103) | The eight subsets of three elements are grouped by size to separate an impossible request from the one empty subset. |
| 94 | [103](https://aitobit.github.io/math-books/books/Discrete.pdf#page=103) · [104](https://aitobit.github.io/math-books/books/Discrete.pdf#page=104) | The doubling exercise is next to its solution and row eight is counted in two ways before changing from distinct objects to labelled trays. |
| 95 | [105](https://aitobit.github.io/math-books/books/Discrete.pdf#page=105) | The separator word starts with a bar and includes adjacent bars, and ways now counts words explicitly before the encoding proof. |
| 96 | [106](https://aitobit.github.io/math-books/books/Discrete.pdf#page=106) | A valid and an invalid triple show why the compulsory tiles must exist before natural subtraction. |
| 97 | [108](https://aitobit.github.io/math-books/books/Discrete.pdf#page=108) | A right-to-left trace separates the current tray from the completed list and recoverTrays states the input domain and first composition. |
| 98 | [108](https://aitobit.github.io/math-books/books/Discrete.pdf#page=108) · [109](https://aitobit.github.io/math-books/books/Discrete.pdf#page=109) | The same word is reconstructed including its terminal bar, and recoverWord is identified as the other composition. |
| 99 | [110](https://aitobit.github.io/math-books/books/Discrete.pdf#page=110) | The warm-up pairs all six free triples with their positive partners and singles out the inverse law requiring positivity. |
| 100 | [111](https://aitobit.github.io/math-books/books/Discrete.pdf#page=111) | A worked list satisfies Free 2 3 and its restored list satisfies Positive 2 3, with the length and total checked separately. |
| 101 | [112](https://aitobit.github.io/math-books/books/Discrete.pdf#page=112) | The two map directions are displayed and the proof separates list equalities from evidence of the domain conditions. |
| 102 | [113](https://aitobit.github.io/math-books/books/Discrete.pdf#page=113) | The one empty mask is contrasted with an empty output, and both directions of generated are named explicitly. |
| 103 | [114](https://aitobit.github.io/math-books/books/Discrete.pdf#page=114) | The four filtered words are listed by missing position and compared with the sixteen positions counted by outputSize. |
| 104 | [115](https://aitobit.github.io/math-books/books/Discrete.pdf#page=115) | The proof separates equal-tail and different-head checks, then a new workshop proves the decoded allocations have the right size, membership and uniqueness. |
| 105 | [119](https://aitobit.github.io/math-books/books/Discrete.pdf#page=119) · [120](https://aitobit.github.io/math-books/books/Discrete.pdf#page=120) | Ten named job pairs are partitioned by location and the left endpoint explains why crossing pairs have a unique orientation. |
| 106 | [120](https://aitobit.github.io/math-books/books/Discrete.pdf#page=120) · [121](https://aitobit.github.io/math-books/books/Discrete.pdf#page=121) | The transfer table compares a strict improvement with a borderline exchange, and balancedMinimum goes beyond a local move to prove global optimality for two machines. |

### 7. Discrete probability

| Original page | Fourth edition | Revision |
| ---: | --- | --- |
| 107 | [123](https://aitobit.github.io/math-books/books/Discrete.pdf#page=123) | The sample spaces for one die and two independent dice are named before division, with the unequal weights of the sums explained. |
| 108 | [124](https://aitobit.github.io/math-books/books/Discrete.pdf#page=124) | The complement is read against all 36 ordered pairs and the disjoint row and column count avoids adding the double six twice. |
| 109 | [125](https://aitobit.github.io/math-books/books/Discrete.pdf#page=125) | Two occurrences of the same value are traced through a duplicated sample before the event-count workshop. |
| 110 | [126](https://aitobit.github.io/math-books/books/Discrete.pdf#page=126) · [128](https://aitobit.github.io/math-books/books/Discrete.pdf#page=128) | The new normalized-count and disjoint-union proofs pass from natural counts to rational shares and distinguish the empty list from a probability experiment. |
| 111 | [128](https://aitobit.github.io/math-books/books/Discrete.pdf#page=128) · [129](https://aitobit.github.io/math-books/books/Discrete.pdf#page=129) | The die strip separates the conditioning event from its intersection, and the product criterion is distinguished from conditioning on positive mass. |
| 112 | [129](https://aitobit.github.io/math-books/books/Discrete.pdf#page=129) · [130](https://aitobit.github.io/math-books/books/Discrete.pdf#page=130) | The four nonnegative cells now have a checked impossible example identifying the negative outside cell, with the unit marginal caveat retained. |
| 113 | [131](https://aitobit.github.io/math-books/books/Discrete.pdf#page=131) | The two-point weight table selects a nonempty null event and explains why existence of a point cannot justify division. |
| 114 | [132](https://aitobit.github.io/math-books/books/Discrete.pdf#page=132) · [133](https://aitobit.github.io/math-books/books/Discrete.pdf#page=133) · [134](https://aitobit.github.io/math-books/books/Discrete.pdf#page=134) | The same 10,000-item population supports both conditional questions and the two-prior comparison next to the flagged column. |
| 115 | [134](https://aitobit.github.io/math-books/books/Discrete.pdf#page=134) · [135](https://aitobit.github.io/math-books/books/Discrete.pdf#page=135) | The equal-rate argument isolates cancellation at positive rate and undefinedOrZero separates no flags from a defined zero posterior. |
| 116 | [135](https://aitobit.github.io/math-books/books/Discrete.pdf#page=135) · [136](https://aitobit.github.io/math-books/books/Discrete.pdf#page=136) · [137](https://aitobit.github.io/math-books/books/Discrete.pdf#page=137) | Shared weights are distinguished from payoffs and fixedPayoff proves a constant value has its own mean and zero variance. |
| 117 | [138](https://aitobit.github.io/math-books/books/Discrete.pdf#page=138) | A Bernoulli table records weights, squares and deviations after predictions at the three benchmark probabilities. |
| 118 | [139](https://aitobit.github.io/math-books/books/Discrete.pdf#page=139) | The feasible four-cell table is reused for the sum and its square, showing precisely where the intersection term cancels. |
| 119 | [140](https://aitobit.github.io/math-books/books/Discrete.pdf#page=140) | The support, mean and variance of each fair pair are compared, with the covariance exercise beside its derivation. |
| 120 | [140](https://aitobit.github.io/math-books/books/Discrete.pdf#page=140) | The fairLine proof gives the exact feasible segment and its variance formula, including both extremes and the independent midpoint. |

### 8. Advanced counting techniques

| Original page | Fourth edition | Revision |
| ---: | --- | --- |
| 121 | [142](https://aitobit.github.io/math-books/books/Discrete.pdf#page=142) · [143](https://aitobit.github.io/math-books/books/Discrete.pdf#page=143) | The empty and unit tilings precede a partition justified by both exhaustiveness and disjointness. |
| 122 | [143](https://aitobit.github.io/math-books/books/Discrete.pdf#page=143) · [144](https://aitobit.github.io/math-books/books/Discrete.pdf#page=144) | The five tilings are grouped by prefix, with length kept separate from the remaining proof obligations. |
| 123 | [144](https://aitobit.github.io/math-books/books/Discrete.pdf#page=144) | The repeated initial one and first strict increase are indexed precisely, and positivity is distinguished from legality. |
| 124 | [146](https://aitobit.github.io/math-books/books/Discrete.pdf#page=146) | The legalTests example checks three candidate words, and exactTiles has separate arguments for soundness and completeness. |
| 125 | [147](https://aitobit.github.io/math-books/books/Discrete.pdf#page=147) | The proof checks distinctness within and across prefix blocks and closes by combining size, exactTiles and distinctTiles. |
| 126 | [148](https://aitobit.github.io/math-books/books/Discrete.pdf#page=148) | Two starting terms determine the third by additive cancellation, and unique identifies each initial equality and each induction call. |
| 127 | [149](https://aitobit.github.io/math-books/books/Discrete.pdf#page=149) | The candidate constants are discovered separately from substitution at every index, with a comparison table and a proof of impossible initial data. |
| 128 | [150](https://aitobit.github.io/math-books/books/Discrete.pdf#page=150) · [151](https://aitobit.github.io/math-books/books/Discrete.pdf#page=151) | The merge levels distinguish height from list size and identify the comparisons made while both inputs are live. |
| 129 | [151](https://aitobit.github.io/math-books/books/Discrete.pdf#page=151) | The sixteen-entry cost follows from two eight-entry trees, while mergeLimit bounds one implemented merge and smallMerges witnesses two different costs. |
| 130 | [152](https://aitobit.github.io/math-books/books/Discrete.pdf#page=152) · [153](https://aitobit.github.io/math-books/books/Discrete.pdf#page=153) | The lower estimate is scoped to the recurrence before a new sequence indexed from zero introduces integer coefficients and cumulative sums. |
| 131 | [154](https://aitobit.github.io/math-books/books/Discrete.pdf#page=154) | A coefficient table through degree three shows cancellation after the constant term, and the negative ratio explains alternating signs. |
| 132 | [154](https://aitobit.github.io/math-books/books/Discrete.pdf#page=154) · [155](https://aitobit.github.io/math-books/books/Discrete.pdf#page=155) | The sequence 3, 2, 6 is inverted by first differences, and the uniqueness proof isolates the constant and successor equations. |
| 133 | [155](https://aitobit.github.io/math-books/books/Discrete.pdf#page=155) · [156](https://aitobit.github.io/math-books/books/Discrete.pdf#page=156) | The four indicator rows and repeated observations precede the list theorem, whose induction sums the pointwise identity. |
| 134 | [157](https://aitobit.github.io/math-books/books/Discrete.pdf#page=157) | The triple-hit correction is traced as three singles minus three pairs plus one triple, then threeCounts proves the list version. |
| 135 | [158](https://aitobit.github.io/math-books/books/Discrete.pdf#page=158) · [159](https://aitobit.github.io/math-books/books/Discrete.pdf#page=159) · [160](https://aitobit.github.io/math-books/books/Discrete.pdf#page=160) | The full inclusive fifteen-day calendar marks both tasks and prompts a prediction before giving the corrected count. |
| 136 | [160](https://aitobit.github.io/math-books/books/Discrete.pdf#page=160) · [161](https://aitobit.github.io/math-books/books/Discrete.pdf#page=161) | An explicit overlap lemma feeds the sieve, and the endpoint calculation compares day fourteen with day fifteen. |
| 137 | [161](https://aitobit.github.io/math-books/books/Discrete.pdf#page=161) | The first three coefficients and both shifts motivate the separate boundary clauses before the rational notation appears. |
| 138 | [162](https://aitobit.github.io/math-books/books/Discrete.pdf#page=162) | The product equation is read at zero, one and later degrees, and sevenGenerated checks the degree-seven count against the list. |
| 139 | [163](https://aitobit.github.io/math-books/books/Discrete.pdf#page=163) · [164](https://aitobit.github.io/math-books/books/Discrete.pdf#page=164) | The reverse exercise derives the first nontrivial coefficient and explains recovery at every natural index. |
| 140 | [165](https://aitobit.github.io/math-books/books/Discrete.pdf#page=165) | The matching-count workshop lists the tilings through length four and explains preservation of addition before connecting the formal identity to the generated list. |

### 9. Relations

| Original page | Fourth edition | Revision |
| ---: | --- | --- |
| 141 | [166](https://aitobit.github.io/math-books/books/Discrete.pdf#page=166) | A connected pair and an isolated point introduce support before a theorem characterizes reflexivity on the whole carrier. |
| 142 | [167](https://aitobit.github.io/math-books/books/Discrete.pdf#page=167) · [168](https://aitobit.github.io/math-books/books/Discrete.pdf#page=168) | The arrows 0 → 1 → 2 exhibit the missing composite, and the loop proof separates reversal from chaining. |
| 143 | [168](https://aitobit.github.io/math-books/books/Discrete.pdf#page=168) | A small matrix shows the empty row at zero and explains why no outgoing witness exists there. |
| 144 | [169](https://aitobit.github.io/math-books/books/Discrete.pdf#page=169) | Marked copies of the course key accompany the projections, and only the exclusion of invented rows uses the dependency. |
| 145 | [170](https://aitobit.github.io/math-books/books/Discrete.pdf#page=170) | The two supporting Lab rows and the fabricated crossing expose both failed dependencies before the alternative-key problem. |
| 146 | [171](https://aitobit.github.io/math-books/books/Discrete.pdf#page=171) | The join conclusion now precedes the row-first convention, with one route and one middle witness for both directions. |
| 147 | [172](https://aitobit.github.io/math-books/books/Discrete.pdf#page=172) | The same square entry evaluates to true by Boolean multiplication and two by arithmetic counting. |
| 148 | [173](https://aitobit.github.io/math-books/books/Discrete.pdf#page=173) | The two nestings of x → u → v → z precede the explanation of how extend exposes the last edge. |
| 149 | [174](https://aitobit.github.io/math-books/books/Discrete.pdf#page=174) | A fixed two-edge trip and a varying second trip motivate induction on the second argument alongside its solution. |
| 150 | [175](https://aitobit.github.io/math-books/books/Discrete.pdf#page=175) · [176](https://aitobit.github.io/math-books/books/Discrete.pdf#page=176) | A three-stop example certifies that equal ranks do not imply reachability. |
| 151 | [177](https://aitobit.github.io/math-books/books/Discrete.pdf#page=177) · [178](https://aitobit.github.io/math-books/books/Discrete.pdf#page=178) | Shared clock labels motivate the two directions of membership transport and equality of class predicates. |
| 152 | [178](https://aitobit.github.io/math-books/books/Discrete.pdf#page=178) · [179](https://aitobit.github.io/math-books/books/Discrete.pdf#page=179) | Hours 1 and 3 merge under parity, and injectivity on attained labels suffices to recover the old classification. |
| 153 | [180](https://aitobit.github.io/math-books/books/Discrete.pdf#page=180) | One pair of requests distinguishes the coordinate order from the lexicographic order. |
| 154 | [181](https://aitobit.github.io/math-books/books/Discrete.pdf#page=181) | The proposed machine (7,10) separates being a common upper bound from being the least one. |
| 155 | [182](https://aitobit.github.io/math-books/books/Discrete.pdf#page=182) | A ↔ B → C distinguishes round-trip tickets from one-way travel. |
| 156 | [183](https://aitobit.github.io/math-books/books/Discrete.pdf#page=183) | The forward and reverse representative changes each specify their three connecting trips. |
| 157 | [184](https://aitobit.github.io/math-books/books/Discrete.pdf#page=184) | Equal tickets lead into the well-definedness question, and a formal example rules out the empty predicate as a ticket. |
| 158 | [185](https://aitobit.github.io/math-books/books/Discrete.pdf#page=185) · [186](https://aitobit.github.io/math-books/books/Discrete.pdf#page=186) | Two realized labels illustrate both implications of onLabels before the order laws. |

### 10. Graphs

| Original page | Fourth edition | Revision |
| ---: | --- | --- |
| 159 | [187](https://aitobit.github.io/math-books/books/Discrete.pdf#page=187) · [188](https://aitobit.github.io/math-books/books/Discrete.pdf#page=188) | The road map asks separately for a route costing seven and a lower bound valid for every route. |
| 160 | [188](https://aitobit.github.io/math-books/books/Discrete.pdf#page=188) | A three-row table records what happens to self-reports, one-way reports and reciprocal reports. |
| 161 | [189](https://aitobit.github.io/math-books/books/Discrete.pdf#page=189) | The hearing example motivates edge inclusion from distinct reports through Near to any eligible simple graph. |
| 162 | [190](https://aitobit.github.io/math-books/books/Discrete.pdf#page=190) | Alternating signs on the four- and five-cycles lead to a checked triangle-free counterexample. |
| 163 | [191](https://aitobit.github.io/math-books/books/Discrete.pdf#page=191) | The terminal banks are explicit and edge deletion is distinguished from recoloring after an insertion. |
| 164 | [191](https://aitobit.github.io/math-books/books/Discrete.pdf#page=191) · [192](https://aitobit.github.io/math-books/books/Discrete.pdf#page=192) | The triangle exercise sits with its solution, and a parity induction proves the obstruction for every odd closed walk. |
| 165 | [193](https://aitobit.github.io/math-books/books/Discrete.pdf#page=193) · [194](https://aitobit.github.io/math-books/books/Discrete.pdf#page=194) | The matrices display the intermediate loop from a row-only swap and the result of permuting both axes. |
| 166 | [195](https://aitobit.github.io/math-books/books/Discrete.pdf#page=195) | The forward and backward maps are typed in sequence with both adjacency tests and inverse cancellations. |
| 167 | [196](https://aitobit.github.io/math-books/books/Discrete.pdf#page=196) | An inward-only boundary introduces first-edge induction for Walk and explains how this differs from Trip.extend. |
| 168 | [197](https://aitobit.github.io/math-books/books/Discrete.pdf#page=197) | The rail problem is paired with its solution and the target cut proof now separates exclusion from closure. |
| 169 | [198](https://aitobit.github.io/math-books/books/Discrete.pdf#page=198) · [200](https://aitobit.github.io/math-books/books/Discrete.pdf#page=200) | A formal inclusion theorem and a three-stop witness show why the source and target cuts can differ. |
| 170 | [200](https://aitobit.github.io/math-books/books/Discrete.pdf#page=200) · [201](https://aitobit.github.io/math-books/books/Discrete.pdf#page=201) | The edge ledger records all five visits and the changing start in the recursive edge count. |
| 171 | [201](https://aitobit.github.io/math-books/books/Discrete.pdf#page=201) · [202](https://aitobit.github.io/math-books/books/Discrete.pdf#page=202) | The Hamilton route flags two unused edges and makes the incompatible tail lengths two and four explicit. |
| 172 | [202](https://aitobit.github.io/math-books/books/Discrete.pdf#page=202) · [203](https://aitobit.github.io/math-books/books/Discrete.pdf#page=203) | Adding the two potential inequalities cancels the internal value without natural subtraction. |
| 173 | [203](https://aitobit.github.io/math-books/books/Discrete.pdf#page=203) · [204](https://aitobit.github.io/math-books/books/Discrete.pdf#page=204) | Slacks 0, 0 and 2 precede the two-column certificate of optimality. |
| 174 | [204](https://aitobit.github.io/math-books/books/Discrete.pdf#page=204) · [205](https://aitobit.github.io/math-books/books/Discrete.pdf#page=205) | The starting equality and the count changes for each move precede the induction. |
| 175 | [205](https://aitobit.github.io/math-books/books/Discrete.pdf#page=205) · [206](https://aitobit.github.io/math-books/books/Discrete.pdf#page=206) | Closing the triangle counts the exterior region, and a one-edge counterexample separates the incidence hypothesis from Euler’s identity. |
| 176 | [207](https://aitobit.github.io/math-books/books/Discrete.pdf#page=207) · [208](https://aitobit.github.io/math-books/books/Discrete.pdf#page=208) | A checked four-side bound and a two-candidate table separate count obstructions from constructive embeddings. |
| 177 | [208](https://aitobit.github.io/math-books/books/Discrete.pdf#page=208) · [209](https://aitobit.github.io/math-books/books/Discrete.pdf#page=209) | A three-job obstruction is separated from the periodic coloring of the entire relation. |
| 178 | [209](https://aitobit.github.io/math-books/books/Discrete.pdf#page=209) · [210](https://aitobit.github.io/math-books/books/Discrete.pdf#page=210) | The constant renaming breaks an edge and the minimum palette size is proved for arbitrary finite numbered palettes. |
| 179 | [211](https://aitobit.github.io/math-books/books/Discrete.pdf#page=211) | The endpoint roster now distinguishes omitted, repeated and isolated vertices with explicit totals. |
| 180 | [212](https://aitobit.github.io/math-books/books/Discrete.pdf#page=212) | The handshaking induction shows where tail validity and each endpoint increment are used, including a loop. |
| 181 | [213](https://aitobit.github.io/math-books/books/Discrete.pdf#page=213) | The odd total thirteen is contrasted with the even sequence 2,2 in two graph models, followed by the parity theorem for odd degrees. |

### 11. Trees

| Original page | Fourth edition | Revision |
| ---: | --- | --- |
| 182 | [215](https://aitobit.github.io/math-books/books/Discrete.pdf#page=215) | The opening tree connects yes and no to bits and identifies which two words disappear when one branch stops early. |
| 183 | [216](https://aitobit.github.io/math-books/books/Discrete.pdf#page=216) | A two-row table tracks the effect of placing one unary link above a leaf. |
| 184 | [216](https://aitobit.github.io/math-books/books/Discrete.pdf#page=216) · [217](https://aitobit.github.io/math-books/books/Discrete.pdf#page=217) | The uneven tree now lists all four child contributions and explains why every nonroot has one parent. |
| 185 | [217](https://aitobit.github.io/math-books/books/Discrete.pdf#page=217) · [218](https://aitobit.github.io/math-books/books/Discrete.pdf#page=218) | The count identity leads to the difference between unary links and binary questions, measured by maximum depth. |
| 186 | [218](https://aitobit.github.io/math-books/books/Discrete.pdf#page=218) · [219](https://aitobit.github.io/math-books/books/Discrete.pdf#page=219) | The unequal-depth quiz now precedes the capacity proof and illustrates a common child budget. |
| 187 | [220](https://aitobit.github.io/math-books/books/Discrete.pdf#page=220) · [221](https://aitobit.github.io/math-books/books/Discrete.pdf#page=221) | The lower bound is paired with a formally verified five-bit assignment distinguishing all twenty outcomes. |
| 188 | [223](https://aitobit.github.io/math-books/books/Discrete.pdf#page=223) | An asymmetric two-node example introduces reversal of postorder under reflection. |
| 189 | [224](https://aitobit.github.io/math-books/books/Discrete.pdf#page=224) | A visit table locates the root in all three orders, and two different trees with equal inorder refute structural recovery. |
| 190 | [224](https://aitobit.github.io/math-books/books/Discrete.pdf#page=224) · [225](https://aitobit.github.io/math-books/books/Discrete.pdf#page=225) | The reversed lists flank the singleton root before the change from traversal to parent arrows. |
| 191 | [226](https://aitobit.github.io/math-books/books/Discrete.pdf#page=226) | The predecessor example traces ranks 3, 2, 1 and 0, separating the root from the strict descent case. |
| 192 | [227](https://aitobit.github.io/math-books/books/Discrete.pdf#page=227) | The two opposite inequalities lead to a formal bound for arbitrary chains and exclusion of every positive-length return. |
| 193 | [230](https://aitobit.github.io/math-books/books/Discrete.pdf#page=230) | Edge names AB, AC and BC match the three omission constructors and explain why each deletion is safe here. |
| 194 | [231](https://aitobit.github.io/math-books/books/Discrete.pdf#page=231) | The criterion labels necessity and sufficiency, and equal costs explain exactly which choices tie. |
| 195 | [232](https://aitobit.github.io/math-books/books/Discrete.pdf#page=232) | The code-tree introduction distinguishes leaf depth, tree height and counting budget using the extensions of 10. |
| 196 | [233](https://aitobit.github.io/math-books/books/Discrete.pdf#page=233) · [234](https://aitobit.github.io/math-books/books/Discrete.pdf#page=234) | Each length-three string is grouped by its first leaf and the proof identifies the child height bound. |
| 197 | [234](https://aitobit.github.io/math-books/books/Discrete.pdf#page=234) | One table compares budgets one, two and three, and fullIff proves exact filling precisely at sufficient depth. |

### 12. Boolean algebra

| Original page | Fourth edition | Revision |
| ---: | --- | --- |
| 198 | [236](https://aitobit.github.io/math-books/books/Discrete.pdf#page=236) | Row order and a sample gate evaluation distinguish Boolean data, operations and propositions. |
| 199 | [237](https://aitobit.github.io/math-books/books/Discrete.pdf#page=237) | The four branches of the extensionality proof appear in row order with a counterexample to relying on a single test. |
| 200 | [238](https://aitobit.github.io/math-books/books/Discrete.pdf#page=238) · [239](https://aitobit.github.io/math-books/books/Discrete.pdf#page=239) | Four output columns classify unary functions before the discussion of the selector and its unused branch. |
| 201 | [239](https://aitobit.github.io/math-books/books/Discrete.pdf#page=239) · [240](https://aitobit.github.io/math-books/books/Discrete.pdf#page=240) | The XOR restrictions give identity and negation, and the minterm table aligns each indicator with its coefficient. |
| 202 | [240](https://aitobit.github.io/math-books/books/Discrete.pdf#page=240) · [241](https://aitobit.github.io/math-books/books/Discrete.pdf#page=241) | A formal two-function comparison distinguishes a globally irrelevant input from one needed by XOR. |
| 203 | [242](https://aitobit.github.io/math-books/books/Discrete.pdf#page=242) · [243](https://aitobit.github.io/math-books/books/Discrete.pdf#page=243) | The shared NAND trace reports both outputs at 11 while separating functionality from minimal gate count. |
| 204 | [243](https://aitobit.github.io/math-books/books/Discrete.pdf#page=243) · [246](https://aitobit.github.io/math-books/books/Discrete.pdf#page=246) | The weighted equation 1 + 1 = 0 + 2·1 is followed by constructive NAND synthesis for every positive finite arity. |
| 205 | [246](https://aitobit.github.io/math-books/books/Discrete.pdf#page=246) · [247](https://aitobit.github.io/math-books/books/Discrete.pdf#page=247) | The consensus column identifies its two covering terms, and a concrete witness shows that deleting a retained term fails. |
| 206 | [247](https://aitobit.github.io/math-books/books/Discrete.pdf#page=247) · [248](https://aitobit.github.io/math-books/books/Discrete.pdf#page=248) | Each bit pair has a specified weight and the empty word with carry one has value one. |
| 207 | [249](https://aitobit.github.io/math-books/books/Discrete.pdf#page=249) | The all-ones stage and its successor connect a carry of weight two to doubling the tail. |
| 208 | [249](https://aitobit.github.io/math-books/books/Discrete.pdf#page=249) · [250](https://aitobit.github.io/math-books/books/Discrete.pdf#page=250) | The failed fixed-carry induction and a two-bit overflow example lead to a proof that one extra bit always suffices. |

### 13. Models of computation

| Original page | Fourth edition | Revision |
| ---: | --- | --- |
| 209 | [252](https://aitobit.github.io/math-books/books/Discrete.pdf#page=252) | The parentheses receive Boolean names before the grammar. The opening asks about derivation trees. |
| 210 | [253](https://aitobit.github.io/math-books/books/Discrete.pdf#page=253) | The diagram contrasts nesting with joining, and the proof explains exactly what even length can exclude. |
| 211 | [254](https://aitobit.github.io/math-books/books/Discrete.pdf#page=254) | The two four-symbol constructions lead to a two-symbol failure whose first prefix already goes wrong. |
| 212 | [255](https://aitobit.github.io/math-books/books/Discrete.pdf#page=255) | Three short traces distinguish a rejected prefix from unmatched openings. The invariant keeps both a suffix and an initial height. |
| 213 | [256](https://aitobit.github.io/math-books/books/Discrete.pdf#page=256) | The completion argument tracks a pending obligation through a closing symbol and the final zero height. |
| 214 | [257](https://aitobit.github.io/math-books/books/Discrete.pdf#page=257) · [258](https://aitobit.github.io/math-books/books/Discrete.pdf#page=258) | The directions of exactScan are named separately. A closed proof rejects the reversed pair despite its even length and equal counts. |
| 215 | [258](https://aitobit.github.io/math-books/books/Discrete.pdf#page=258) · [259](https://aitobit.github.io/math-books/books/Discrete.pdf#page=259) | The change trace shows previous bit, new bit, flag and recovery before the general decoding argument. |
| 216 | [259](https://aitobit.github.io/math-books/books/Discrete.pdf#page=259) · [260](https://aitobit.github.io/math-books/books/Discrete.pdf#page=260) · [261](https://aitobit.github.io/math-books/books/Discrete.pdf#page=261) | The length proof precedes ambiguity. Decoding 0101 with opposite seeds recovers two different signals. |
| 217 | [261](https://aitobit.github.io/math-books/books/Discrete.pdf#page=261) · [262](https://aitobit.github.io/math-books/books/Discrete.pdf#page=262) | The intermediate state becomes the initial state of the second trace. Each prompt has its own answer beside it. |
| 218 | [262](https://aitobit.github.io/math-books/books/Discrete.pdf#page=262) · [263](https://aitobit.github.io/math-books/books/Discrete.pdf#page=263) | Two different histories reach one state. A common continuation gives identical final observations. |
| 219 | [263](https://aitobit.github.io/math-books/books/Discrete.pdf#page=263) · [264](https://aitobit.github.io/math-books/books/Discrete.pdf#page=264) | A single product trace records parity and last bit, followed by the convention for empty input. |
| 220 | [265](https://aitobit.github.io/math-books/books/Discrete.pdf#page=265) · [266](https://aitobit.github.io/math-books/books/Discrete.pdf#page=266) | The three-cell tape drawing identifies the old head, write location and new head in that order. |
| 221 | [266](https://aitobit.github.io/math-books/books/Discrete.pdf#page=266) · [267](https://aitobit.github.io/math-books/books/Discrete.pdf#page=267) | A left move from zero lands at −1. The before and after rows separate a changed value from an unchanged neighbor. |
| 222 | [268](https://aitobit.github.io/math-books/books/Discrete.pdf#page=268) · [269](https://aitobit.github.io/math-books/books/Discrete.pdf#page=269) | A surviving write contrasts tape storage with the finite set of control states. |
| 223 | [269](https://aitobit.github.io/math-books/books/Discrete.pdf#page=269) · [270](https://aitobit.github.io/math-books/books/Discrete.pdf#page=270) | Prefixes 00 and 000 get the same continuation 11. Only one total has equal counts. |
| 224 | [270](https://aitobit.github.io/math-books/books/Discrete.pdf#page=270) · [271](https://aitobit.github.io/math-books/books/Discrete.pdf#page=271) · [272](https://aitobit.github.io/math-books/books/Discrete.pdf#page=272) | The state diagram locates the repeated prefix, then separates impossibility from the strict length bound in E.6. |

### 14. Mathematical toolkit

| Original page | Fourth edition | Revision |
| ---: | --- | --- |
| 225 | [273](https://aitobit.github.io/math-books/books/Discrete.pdf#page=273) | The register preview identifies Appendix C. The toolkit links back to the first applications in both directions. |
| 226 | [274](https://aitobit.github.io/math-books/books/Discrete.pdf#page=274) | A constant map explains why mere weak order preservation cannot support cancellation. |
| 227 | [275](https://aitobit.github.io/math-books/books/Discrete.pdf#page=275) | The inputs zero and one merge under truncated subtraction of one. |
| 228 | [277](https://aitobit.github.io/math-books/books/Discrete.pdf#page=277) | The number line locates seven, eight and nine, and a separate warning explains why zero has no power interval. |
| 229 | [278](https://aitobit.github.io/math-books/books/Discrete.pdf#page=278) | The adjacent binary strings at 1023 and 1024 expose the extra occupied position. |
| 230 | [278](https://aitobit.github.io/math-books/books/Discrete.pdf#page=278) · [280](https://aitobit.github.io/math-books/books/Discrete.pdf#page=280) | Two rows distinguish ten questions for 1024 possible cuts from eleven bits to write the integer 1024. |
| 231 | [280](https://aitobit.github.io/math-books/books/Discrete.pdf#page=280) · [281](https://aitobit.github.io/math-books/books/Discrete.pdf#page=281) | Two runs on 101 with initial values three and zero expose a difference of 24 in the final registers. |
| 232 | [282](https://aitobit.github.io/math-books/books/Discrete.pdf#page=282) | The split 10 followed by 1 explains why the second run starts at the first result. |

### 15. Further proofs

| Original page | Fourth edition | Revision |
| ---: | --- | --- |
| 233 | [283](https://aitobit.github.io/math-books/books/Discrete.pdf#page=283) | The six-row guide pairs each extension with a prerequisite. Both columns link to the corresponding material in print. |
| 234 | [284](https://aitobit.github.io/math-books/books/Discrete.pdf#page=284) · [285](https://aitobit.github.io/math-books/books/Discrete.pdf#page=285) | The descent through a proper factor of twelve separates finding a prime factor from showing a number is prime. |
| 235 | [285](https://aitobit.github.io/math-books/books/Discrete.pdf#page=285) | The factorial argument builds positivity before invoking the prime-divisor result. |
| 236 | [286](https://aitobit.github.io/math-books/books/Discrete.pdf#page=286) · [287](https://aitobit.github.io/math-books/books/Discrete.pdf#page=287) | Divisibility of consecutive numbers is compared by taking their difference. The result is a prime beyond the chosen bound. |
| 237 | [287](https://aitobit.github.io/math-books/books/Discrete.pdf#page=287) · [289](https://aitobit.github.io/math-books/books/Discrete.pdf#page=289) | The three polynomials for n equal to two illustrate the moving exponent. The finite-sum proof handles every truncation. |
| 238 | [290](https://aitobit.github.io/math-books/books/Discrete.pdf#page=290) | The vanishing coefficient is discharged with the earlier lemma from §6.4. The remainder gains a factor of y. |
| 239 | [290](https://aitobit.github.io/math-books/books/Discrete.pdf#page=290) · [292](https://aitobit.github.io/math-books/books/Discrete.pdf#page=292) | The binomial expansion is proved for an explicit list sum. Both weights set to one recover the cover prediction. |
| 240 | [293](https://aitobit.github.io/math-books/books/Discrete.pdf#page=293) | Two strips cut after three cells show the boundary and crossing cases, with the exact lengths of both residual strips. |
| 241 | [293](https://aitobit.github.io/math-books/books/Discrete.pdf#page=293) · [294](https://aitobit.github.io/math-books/books/Discrete.pdf#page=294) · [295](https://aitobit.github.io/math-books/books/Discrete.pdf#page=295) | Numerical checks distinguish the odd-index identity and the sum of squares, with the empty strip fixing the index shift. |
| 242 | [295](https://aitobit.github.io/math-books/books/Discrete.pdf#page=295) · [296](https://aitobit.github.io/math-books/books/Discrete.pdf#page=296) | A cross marks the removed label. The remaining labels and their new positions are displayed together. |
| 243 | [297](https://aitobit.github.io/math-books/books/Discrete.pdf#page=297) | The small collision example distinguishes a repeated initial label from the branch that compresses the remaining labels. |
| 244 | [298](https://aitobit.github.io/math-books/books/Discrete.pdf#page=298) · [299](https://aitobit.github.io/math-books/books/Discrete.pdf#page=299) | The text identifies the use of Fin.ext to transport equality of label values back to equality of bounded elements. |
| 245 | [299](https://aitobit.github.io/math-books/books/Discrete.pdf#page=299) | The word 110 gives six from the high end and three from the low end. The order now changes the example. |
| 246 | [300](https://aitobit.github.io/math-books/books/Discrete.pdf#page=300) · [301](https://aitobit.github.io/math-books/books/Discrete.pdf#page=301) | A common word connects the high-first register to the reversed low-first input. The adapter proof uses both conventions. |
| 247 | [302](https://aitobit.github.io/math-books/books/Discrete.pdf#page=302) | The bounds on the colliding indices precede the strict inequalities. The lemma witnessLengths checks both lengths. |
| 248 | [303](https://aitobit.github.io/math-books/books/Discrete.pdf#page=303) · [304](https://aitobit.github.io/math-books/books/Discrete.pdf#page=304) | The one-state calculation compares the empty word and a single zero, which need opposite verdicts. |
| 249 | [305](https://aitobit.github.io/math-books/books/Discrete.pdf#page=305) | A decision table gives one failed word per verdict. The theorem chooses the input after the machine and predicate. |

### Verification and indexes

| Original page | Fourth edition | Revision |
| ---: | --- | --- |
| 250 | [306](https://aitobit.github.io/math-books/books/Discrete.pdf#page=306) | A worked record for exactScan distinguishes its two implications from finite tests. The verification guide lists the expected inventory and replay commands. |
| 251 | [307](https://aitobit.github.io/math-books/books/Discrete.pdf#page=307) | The index sends grammar and exact recognition to distinct places and separates the bijection definition from its application. |
| 252 | [308](https://aitobit.github.io/math-books/books/Discrete.pdf#page=308) | The pigeonhole entries separate a load bound, a finite collision and the particular collision of machine states. |
| 253 | [310](https://aitobit.github.io/math-books/books/Discrete.pdf#page=310) | The closing index links symbols to first uses and connects logarithms, decision trees and the short counterexample. |
