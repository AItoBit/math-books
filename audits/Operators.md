# Linear Algebra · From Vector Spaces to Tensors

## Editorial and mathematical review of the original 247 pages

**Year 1, semester 2.** These page numbers refer to the [original PDF](https://github.com/AItoBit/math-books/blob/3423ef3c82db3797e6fd0526381cb4e44d1a6f6c/Year%201/Semester%202/Linear_Algebra_with_Lean4.pdf) as it stood at Git blob `d7b211b23336abbd685becd279a999be7d65f238`. The companion reviewed was [MathBooks/Operators.lean](https://github.com/AItoBit/math-books/blob/3423ef3c82db3797e6fd0526381cb4e44d1a6f6c/MathBooks/Operators.lean), blob `786e3253c80516c471a2999ceae6a582e35394b1`. Page numbers below are physical PDF pages. Recommendations describe that edition, including items a subsequent revision may already address.

The strongest feature is the immediate sequence from an English proof to a calculation, two problems and formal statements. Keep that rhythm. Give extra space to arguments that depend on a substantial external theorem. Identifying a Mathlib result is useful for formal work, but the student still needs a mathematical reason to believe it.

**Verification boundary.** Page 247 reports a separate Lean 4.28.0 project called `LinearWorkshop`. Each of 72 lessons prints four declarations on its formal page and one in the worked example. The reviewed Verso file imports Std and supplies nine theorems, one per chapter. For instance, the two statements named `fourTurns` quantify over different spaces. An exercise in rational coordinates can motivate the complex theorem without verifying its full domain. The source for the historical project and the book’s earlier Verso companion have different verification scopes.

**Cross-check of the original listings.** For each of the 360 distinct identifiers in the archived lesson inventory, the complete code block occurs in `LinearWorkshop.lean` and on its designated PDF page after extracting with `pdftotext -layout` and removing whitespace. This confirms text correspondence, including examples. The archived source matches its recorded SHA-256 digest. The archived release record reports a successful Lean 4.28.0 build. Its pre-delivery PDF digest starts with `6f08c16e`, while the linked repository PDF digest starts with `b5eb5174`. The two files differ at the byte level. The listing check does not imply a fresh Lean build, semantic equivalence of all teaching claims or verification of a later edition.

**Highest priorities.** Supply the missing analytic steps on pp. 97 and 160. Introduce determinant facts before pp. 118 and 124, and Cayley–Hamilton before p. 196. Distinguish the specialized calculations on pp. 151, 177, 186 and 189 from general existence or optimization theorems. Finally, make p. 247 point to the exact source that the reader can build.

## How to apply the review

Read each row as an editorial instruction. A proposed extension or new example needs its own proof and coverage entry if it becomes a numbered claim. Preserve the identifiers of existing results so returning readers can still locate them. Print the assumptions in the English statement whenever changing the field, dimension, basis or norm would affect correctness.

### Orientation

| Page | Recommended edit |
| ---: | --- |
| 1 | Caption the two scaled singular directions. Give the reader an initial question about the longest image of a unit vector and a return link to Lesson 53. |
| 2 | Put the three page types beside the first lesson number, with a working example of the theory → practice → proof path. Identify the nine revision papers as selections from existing exercises. |
| 3 | Give the two-term plan an entry diagnostic. A student who cannot solve the two equations on p. 6 should start at Lesson 02 before following the rank route. Include 41–42 before the projection route. |
| 4 | Reserve a separate symbol for the dual map and the adjoint, then type both arrows. The dual goes from W∗ to V∗ while the adjoint goes from W to V under inner-product assumptions. |
| 5 | Pair the dimension test with the two coordinate axes. Their equal dimensions do not give equality. Name the missing inclusion and link to the proof that uses it. |
| 6 | Label the arrow from 3u to v as w. Keep the two checks separate and identify the basis attached to each pair of numbers, so the final (3,1) cannot be mistaken for an ambient point. |
| 7 | Insert the proof that the eight coordinate vectors form a basis, or link directly to the statement of `coordinateDimension`. Explain that `omega` receives the natural-number equation 5 + k = 8. |
| 8 | Print the actual import lines and provide a direct source link. Distinguish the convention for finite-dimensional vector spaces from `Fintype` on an index set. |

### 1 · Vector spaces

| Page | Recommended edit |
| ---: | --- |
| 9 | Show two parallel arrows next to the parallelogram. Give two decompositions along the parallel arrows to motivate the difference between adding vectors and recovering coefficients. |
| 10 | Use the conjugate product to derive the inverse of a nonzero complex number. Justify why the denominator a² + b² is positive. Replace the repeated expansion with this application. |
| 11 | Give each exercise a separate hint. After finding z = −iw, illustrate the sign with w = 1 and explicitly check i(−i) = 1. |
| 12 | Show how the two inverse-cancellation lemmas depend on i ≠ 0. Keep the universal complex type of `fourTurns` when moving the theorem into Verso. |
| 13 | Delete the second verbal account of pointwise addition and include the empty index set. Explain why all functions from it agree, and why the Lean proof does not need finiteness. |
| 14 | In 02.5 write the reverse substitution (6+3,6−3) = (9,3). Relate the second-coordinate obstruction in 02.4 to a linear functional. |
| 15 | Contrast `funext` for tuples with `Prod.mk.injEq` for pairs. The examples change representations, so show how their two coordinate tests correspond. |
| 16 | Correct the attribution of uniqueness in “A closer look”. Recovering x from any solution gives uniqueness. Checking the proposed value gives existence. |
| 17 | Apply the displacement identity to the three vertices of a triangle and indicate which two terms cancel. This gives geometric meaning to the rearrangement of signs. |
| 18 | Expand the single tactic `abel` once as reassociation, swapping terms and inverse cancellation. Qualify the note about omitted scalars since the worked example explicitly uses real pairs. |
| 19 | Derive a·0 = 0 from a(0+0) before using it after multiplying by the inverse. The printed lemma covers 0·v, which has a different zero in the first slot. |
| 20 | Add a failed cancellation for each problem. Distinct scalars agree on the zero vector, and scalar zero sends distinct vectors to the same output. |
| 21 | Write the two functions whose injectivity is invoked, a ↦ av and v ↦ av. Mark which argument is held fixed and where its nonzero proof enters. |
| 22 | Parenthesize the displayed two-term test with quantifiers over both vectors and both scalars inside one closure hypothesis. Include the empty set to explain the independent nonemptiness condition. |
| 23 | Expand the left side for the proposed linear combination before invoking closure. For 05.5 include an empty family, whose intersection is the entire ambient space. |
| 24 | Explain that `buildSubspace` returns a structure and an equality of its carrier with the given set. Label the three goal blocks by the closure conditions they discharge. |
| 25 | State 06.1 as an identification with the least subspace containing S and T. This makes the proof of minimality do work beyond restating the opening definition. |
| 26 | Show a = (x+y)/2 and b = (x−y)/2 explicitly in the solution. Explain why the two diagonal directions coincide in characteristic two. |
| 27 | In the directness proof label the step that transfers s−u into T and the step using disjointness. Explain why equality of the first components alone suffices in the converse. |
| 28 | Put the printed page number beside each destination. Question 1 has its English answer on p. 11 and formal proof on p. 12. Give both checks a place in the scoring rubric. |

### 2 · Bases and dimension

| Page | Recommended edit |
| ---: | --- |
| 29 | Explain that shading a bounded parallelogram illustrates a small part of the span. The two inclusions come from w = u+v and v = w−u. Keep Lesson 11 in the core route before the dimension formula. |
| 30 | Make the empty sum do a concrete job by computing the span of the empty set. Compare this with the span of the singleton containing zero. |
| 31 | After giving the witness (4,3), ask which of existence and uniqueness was required. Link the impossibility in 07.4 to the equation y−2x = 0. |
| 32 | In the proof of 07.4 print the two goals after projection, a = 2 and 2a = 5. State explicitly which direction of the singleton equivalence supplies a witness. |
| 33 | Exhibit the pair (u,0) with u nonzero. No multiple of the second vector equals u, yet the pair is dependent. This isolates the need for the other hypothesis. |
| 34 | Change “repeated indices” in the hint to “distinct indices with equal values”. A relation between two different family positions is essential. |
| 35 | Annotate the symmetry step in 08.4. The criterion excludes a·w₁ = w₀ while the supplied equality has w₀ on the left. |
| 36 | Establish existence directly from spanning before speaking of “the coordinates”. Then use independence for uniqueness and define the coordinate map. This avoids presupposing the main result in the reconstruction lemma. |
| 37 | Turn the repeat of p. 6 into a check by reversing the basis order. In 09.5 define finite support before extending the explanation to infinite bases. |
| 38 | Put the types of the finitely supported representation and the full tuple side by side. Mark why the first two results need a finite index set and the last does not. |
| 39 | Add a case where exchange fails if x already belongs to the old span. Take S containing the first coordinate vector, x that vector and y the second coordinate vector. |
| 40 | In 10.5 state Zorn’s lemma or declare it as a prerequisite for the arbitrary-dimensional extension. Spell out the finite procedure by scanning a fixed spanning list once. |
| 41 | Explain how the index type is obtained in the witness for 10.5. Show which inclusion of ranges is required after invoking the basis extension construction. |
| 42 | Prove the exchange bound before basis-size invariance. To use 10.2, take a minimal subset of remaining generators needed for the next vector, then remove one of them. A nonzero coefficient in a redundant list alone does not establish indispensability. |
| 43 | Display the coordinate vector at index i as a function of j. For d = 0 identify the unique tuple with the empty function and its expansion with the empty sum. |
| 44 | Expand the transitivity step as r ≤ dim V ≤ s. Indicate where the dimension of a coordinate space reduces to the cardinality of its index set. |
| 45 | Label three blocks in the combined basis and show which coefficients vanish first. Explicitly allow an infinite ambient space when both subspaces are finite dimensional. |
| 46 | Realize the numerical example inside seven-space using the first four and last five coordinate vectors. Name the two shared coordinates so the arithmetic has a geometric check. |
| 47 | Decode complementarity as the two equations involving the join and meet. Contrast the finite-dimensional assumption on T in 12.5 with the ambient condition of 12.4. |
| 48 | Specify the permitted maximality principle for question 3. Give separate credit for constructing an upper bound for chains and proving that a maximal independent set spans. |

### 3 · Linear transformations

| Page | Recommended edit |
| ---: | --- |
| 49 | Label two distinct inputs over the same point on the axis. Write their difference next to the vertical kernel and refer back to the picture when introducing cosets. |
| 50 | For 13.2 show why the formula for T is a finite sum even for an infinite basis. Verify its values on single basis vectors before claiming uniqueness. |
| 51 | Derive T(0) = 0 once from homogeneity before rejecting the translation. Preserve the real domain of the functional in the live example, which the original companion treats over the rationals. |
| 52 | Separate the witness, prescribed values and uniqueness obligations in the explanation of the basis extension theorem. Distinguish extending a map from extending a basis. |
| 53 | Write the arrows V → W → U above the distributive law. Explain which step uses linearity of the outer map and which step follows from the definition of addition of maps. |
| 54 | Draw the two evaluation paths for (1,0) through D and P. The outputs (0,1) and (0,2) illustrate why associativity permits moving parentheses but never swapping factors. |
| 55 | Mark that the swap and scaling example defines plain functions and compares outputs at one point. If their linearity is claimed as a checked fact, package them as linear maps. |
| 56 | Close the opening question by proving that every nonempty solution set is x₀ + ker T. Include the empty case when the requested output lies outside the range. |
| 57 | Add a composite of two nonzero maps that vanishes. Embed a scalar on the first axis and then read the second coordinate. |
| 58 | Name the ambient space for each lattice constant. The kernel bottom lies in V and the range top lies in W. Annotate why a range element comes with a preimage. |
| 59 | Write the kernel relation and the expansion in its basis on opposite sides, then subtract. Identify the independence of the full extended basis as the step proving independence of the images. |
| 60 | Explain why 6−5 counts missing output directions while 8−5 counts invisible input directions. Give the formulas names before substituting the data. |
| 61 | Track the exact finite-dimensional class for each type. Add a warning against interpreting a natural-valued finite rank as an infinite cardinal when the hypothesis is dropped. |
| 62 | Show the dimensions of the two rectangular matrices and expand one entry with the middle index k. Require the same middle basis on both sides of the product. |
| 63 | For the worked product check its second column by applying the right matrix to e₂ and then the left matrix to that output. Make the field commutativity step in 17.4 explicit. |
| 64 | Explain why transpose reversal sums only over J, whereas the column action also sums over L. Translate the different finiteness assumptions into matrix dimensions. |
| 65 | Insert the proof that a matrix image equals its column span. This bridges the transition from the column definition to the image argument in 18.1. |
| 66 | Extend the 5 × 8 example by constructing one factorization of rank two and one of rank zero. A narrow factor alone gives an upper bound. |
| 67 | Type the shapes of D, B and A in 18.5 and identify which identity appears in DB. Use a tall inclusion matrix to show why a two-sided inverse is unnecessary. |
| 68 | Distinguish existence of some isomorphism from invertibility of a given map. Answer the opening question using rank–nullity under equal finite dimensions. |
| 69 | Mark 19.4 as a revisit of 16.5 and ask for an alternative basis proof. For the shear verify both compositions with the inverse shear. |
| 70 | Explain the role of `Nonempty` in 19.2. The result asserts existence without selecting a canonical isomorphism between spaces of equal dimension. |
| 71 | State explicitly whether the two bases have the same index set, including in 20.1. Carry a column through the three factors from right to left with basis labels on every intermediate vector. |
| 72 | Compute the transition matrix from the two given directions and show it sends (3,2) to (7,1). Link this example to the inverse coordinate functionals on p. 81. |
| 73 | Translate `C.toMatrix B` as “columns of B expressed in C”. Point out that the shared finite index type is part of the formal statement of the composition rule. |
| 74 | Relate paired measurements to injectivity by applying 15.2 to the intersection. Give the test for the case where neither sensor is individually injective. |
| 75 | Explain why 7x = 0 forces x = 0 over the reals. In characteristic seven the input (1,3) vanishes under both readings, so retain the field restriction. |
| 76 | Explain the difference between the paired map, which has one input, and a product of maps acting on two independent inputs. Use the displayed projection types. |
| 77 | Define addition and scaling of classes, then check independence from the chosen representatives. The first isomorphism theorem uses these operations when asserting linearity. |
| 78 | For the universal property illustrate the obstruction when f fails to vanish on S. The class of zero then has two representatives giving different outputs. |
| 79 | Explain the explicit coercion to W in the range isomorphism. The output of the equivalence initially includes a membership proof and its underlying vector is f(x). |
| 80 | Derive linearity of each coordinate functional from uniqueness of expansion. Show how evaluating a dual relation at one basis member isolates exactly one scalar. |
| 81 | Add “linear” before f in 23.5. A general function need not pull a linear functional back to a linear functional. Contrast with the translation on p. 51. |
| 82 | Identify the source and target of `f.dualMap` before feeding it a functional. Note which declarations use the globally finite index n and which require no finite basis. |
| 83 | Write dim(ann im f) = dim W − rank f and substitute it in rank–nullity for the dual. This makes the cancellation of dim W transparent. |
| 84 | Explain how to extend the functional in 24.4 by assigning value zero to the added basis vectors. Give one free scalar parametrizing the line 2a = 3b in the example. |
| 85 | Separate the dimension-free annihilator identities from the finite rank comparison. Show that duality gives a transpose even over complex scalars, unlike the adjoint in orthonormal coordinates. |
| 86 | For question 5 write f, its domain and target, and which of B and C is the basis of each. Require the reversed arrow and matrix shape before comparing entries. |

### 4 · Polynomials

| Page | Recommended edit |
| ---: | --- |
| 87 | Explain the graph by testing the sign of each factor on both sides of −1 and 1. Specify that this sign argument concerns the real graph. |
| 88 | Define the product coefficient as a convolution before using it. Display both degree conventions for zero and show why the natural-degree product theorem excludes a zero factor. |
| 89 | Distinguish cancellation of the two formal quadratic terms from agreement of values at a point. Work through k = 0 separately in the power exercise. |
| 90 | Show why the power theorem can omit the nonzero hypothesis present in the product theorem. Retain the polynomial type over K when replacing the original rational coefficient example. |
| 91 | Write the multiplier for one division step as the ratio of leading coefficients times the appropriate power of X. Say why the procedure also stops for a nonzero constant divisor. |
| 92 | Show the invariant p = qs+r at one intermediate stage. In 26.4 compare two possible remainders by subtracting and explaining why a nonzero multiple of q is impossible. |
| 93 | Distinguish the ordinary remainder operator from `modByMonic`. Decode the constant-polynomial embedding around the scalar evaluation in 26.5. |
| 94 | Justify the coprimality step using (X−a)−(X−b) = b−a for distinct roots, or use successive division. Derive the promised sampling test for polynomials of degree at most d using d+1 distinct samples. |
| 95 | In the repeated-root case distinguish the singleton root set from two occurrences in the multiset. For 27.5 show why agreement at every element of a finite field need not suffice. |
| 96 | Read the coercion of the multiset cardinality to `WithBot ℕ` aloud. Relate the extra bottom element to the degree convention for zero on p. 88. |
| 97 | Move Liouville’s theorem and the existence of a global minimum into a clearly marked prerequisite box, or give a minimum-modulus proof by local descent. Explain polynomial growth at infinity before using compactness. |
| 98 | State that the displayed conjugate identity is pointwise in z. Use 27.5 to infer the polynomial identity. Connect the example to the double-root case v = 0. |
| 99 | Explain the empty root multiset assigned to the zero polynomial and distinguish it from the set of scalar solutions to 0 = 0. Keep this convention beside the degree-count identity. |
| 100 | Put the zero-polynomial degree conventions above the questions. Specify the coefficient field in the division and multiplicity problems so they can be attempted independently. |

### 5 · Eigenvalues and invariant subspaces

| Page | Recommended edit |
| ---: | --- |
| 101 | Label the images of both standard basis vectors. Compute the image of (1,1) and explain why it is not parallel to the original diagonal. |
| 102 | Write a surviving coefficient after applying T−λⱼI as cᵢ(λᵢ−λⱼ). The nonzero factors establish that the shorter relation is still nontrivial. |
| 103 | In the shear example give the eigenvectors as the horizontal axis with the origin removed. Show how 29.4 applies to the identity, whose zero eigenspace is trivial. |
| 104 | Contrast `HasEigenvector` with membership in the eigenspace. Identify which hypothesis supplies the nonzero vector and which gives distinct eigenvalues. |
| 105 | Justify the multiplication rule in a possibly noncommutative operator algebra by showing how scalar identities pass through T. Use one quadratic polynomial to demonstrate the notation. |
| 106 | After 30.5 warn that vanishing at every eigenvalue need not imply annihilation. For the shear on p. 103, X−1 gives a nonzero operator despite vanishing at the only eigenvalue. |
| 107 | Distinguish `aeval T` producing an endomorphism from `eval a` producing a scalar. Show where the scalar action on v joins the two types. |
| 108 | Prove that the operator space has dimension n² from the matrix description. Explain that a product of injective maps is injective and that the zero endomorphism of a nonzero space cannot be injective. |
| 109 | Pair the real obstruction with a complex solution, for example (1,−i) for the eigenvalue i. This separates failure over the reals from failure of the computation. |
| 110 | Unpack `IsIntegral K T` into a monic polynomial and its zero evaluation. Explain exactly where `Nontrivial E` is used in the eigenvalue theorem. |
| 111 | Explain how dividing a nonzero difference by its leading coefficient restores monicity in the uniqueness proof. In the converse, name a vector u for which q(T)u ≠ 0. |
| 112 | State that the identity is annihilated by X−1 even in infinite dimension. Explain why this example works beyond the finite-dimensional context used to guarantee general existence. |
| 113 | Mark the difference between `IsRoot` for scalar evaluation and the zero endomorphism in the divisibility test. Show which direction of 32.4 gives the degree bound. |
| 114 | Prove the connection promised by the heading. The first j coordinate directions span an invariant subspace exactly when each of the first j columns stays in that span. Apply this for all j. |
| 115 | Draw the shear flag using the first coordinate line. Check 33.5 by isolating the error Tx−ax and explicitly placing the remaining term cax in the added line. |
| 116 | Decode `S ≤ S.comap T` as “x in S implies Tx in S”. Relate the direction of this inclusion to invariance, and illustrate the forbidden index pair in `BlockTriangular id`. |
| 117 | Derive the map on cosets using invariance, then prove a single new vector increases dimension by exactly one. Show how reading the new vectors in order produces a triangular basis. |
| 118 | Supply the permutation formula for the determinant and define the characteristic polynomial before 34.4–34.5, or move these problems after Lesson 69. The indicated solution currently assumes that formula. |
| 119 | State precisely what `triFullFlag` returns. It proves reachability by successive extensions. Add a bridge from an arbitrary such chain to a basis and the triangular matrix statement before claiming direct formal coverage of those outputs. |
| 120 | Explain how to find a prospective eigenbasis by combining bases of eigenspaces and checking their total dimension. Include a shear whose single eigendirection prevents diagonalization. |
| 121 | Use the sum and difference decomposition from p. 26 to apply the kth power to a general vector. Retain t = 0 in the calculation while excluding it when naming eigenvectors. |
| 122 | Illustrate the unequal-diagonal hypothesis with a repeated diagonal entry. Inside a repeated block, an off-diagonal entry can survive commutation. |
| 123 | Expand the off-diagonal row sum and show separately where the triangle inequality and maximal coordinate bound enter. Explain why the maximal absolute value is strictly positive. |
| 124 | Give a matrix with rows (2,1) and (2,8) to produce the two disks. Distinguish their real slices from the full complex regions. Establish the determinant criterion before invoking it. |
| 125 | Translate the erased index set into a row sum omitting the diagonal. Show how the distance in the closed ball becomes the modulus of z−Aᵢᵢ. |
| 126 | Include the zero map as S to demonstrate why the conclusion is preservation of the eigenspace rather than preservation of nonzero eigenvectors. |
| 127 | Write the preimage Sx for S(Tx) in 37.4. In the power argument, supply the one-line induction proving TᵏS = STᵏ. |
| 128 | Mark the orientation of `Commute S T` before using its symmetric form. Give the pointwise image and range consequences different labels. |
| 129 | Explain why the restriction has codomain the same invariant subspace. Show with a shear commuting with the identity that one common eigenvector need not extend to a common eigenbasis. |
| 130 | Separate the assumptions for the two claims. A single shared eigenvector suffices for the product formula. Agreement on a whole common eigenbasis is what proves commutation. |
| 131 | Label the two complex finite-dimensional existence results separately from the two field-general consequences. Highlight the survival of the nonzero condition under restriction. |
| 132 | Add a diagnostic after question 4 using equality in the dominance bound. A two-by-two matrix of ones is singular, so the strict inequality matters. |

### 6 · Inner products and approximation

| Page | Recommended edit |
| ---: | --- |
| 133 | Label the feasible line S and its right angle with the residual. Point to the squared term that becomes zero precisely when the competing point is p. |
| 134 | State the positive-definiteness and bilinearity conditions separately. Expand the two mixed terms before combining them, then explain the role of symmetry over the reals. |
| 135 | Put the expansions of the two squared diagonal lengths in aligned rows. Indicate the addition yielding the parallelogram law and the subtraction yielding polarization. |
| 136 | Show how replacing y by −y in the first expansion produces the identity needed for the two exercises. Preserve arbitrary real inner-product spaces rather than restricting the formulas to coordinate pairs. |
| 137 | Complete the square in t and identify the minimizing value. Show that equality requires a zero residual for y ≠ 0, and account separately for y = 0. |
| 138 | Include an example of strict triangle inequality and one of equality using the same two lengths. In 40.5 show explicitly how the two one-sided estimates combine. |
| 139 | Identify `abs_real_inner_le_norm` as a library result. Explain which bounds the nonlinear arithmetic step needs before it can infer an inequality from the squared one. |
| 140 | State the Gram–Schmidt recurrence in full, including the sum of projections. Show why the new vector is orthogonal to each previous unit vector by evaluating one pairing. |
| 141 | In 41.5 define the projection onto the span of a zero residual to be zero. Compute the residuals of the list (e,e,f) for orthonormal e,f as a test of dependence. |
| 142 | Decode `Set.Iic j` as indices through j, including j. Separate the independence requirement for the normalized list from the unconditional statement about unnormalized prefix spans. |
| 143 | Either establish continuity by bounding the finite coordinate formula or omit it from the proof setup. The finite-dimensional representation can be derived solely from the basis expansion. |
| 144 | Explain why the example uses `EuclideanSpace` and `WithLp.toLp 2` for the dot product. Ordinary ordered pairs do not by themselves specify the Euclidean norm convention. |
| 145 | Compare the types of the algebraic functional and the representing vector. In Parseval’s identity locate the step where a real coefficient multiplied by itself becomes a square. |
| 146 | Write p as a sum over an orthonormal basis of S. Specify that finite dimensionality of S suffices, even for an infinite-dimensional ambient inner-product space. |
| 147 | Derive the complementary dimensions from the direct sum on p. 46. Then show how idempotence follows because a vector in S projects to itself. |
| 148 | Point out that `starProjection` takes its values in H, so membership in S is extra information. Explain how the two predicates in 43.2 provide the characterization of its output. |
| 149 | Explain why the closest output is unique even when several inputs map to it. Construct the minimum-norm input by removing its kernel component before introducing the pseudoinverse. |
| 150 | Identify the fitted point (4,4) and residual (−2,2). Check the dot product with (1,1) and use the square term to characterize equality at t = 4. |
| 151 | Label `freeCoordinate` as a two-scalar squared-length comparison. To claim general pseudoinverse coverage, prove a separate statement quantifying over a linear map and its minimizing inputs. |
| 152 | Ask students to name the hypotheses needed in the Parseval question. Award credit for identifying orthonormality and give a scaled-coordinate counterexample in the feedback. |

### 7 · Operators and orthogonality

| Page | Recommended edit |
| ---: | --- |
| 153 | Label input and output spaces separately. If one singular value vanishes, show the collapsed segment and explain why it has no second active unit output direction. |
| 154 | Replace “orthonormal matrix representation” with “matrix in an orthonormal basis”. Use the uniqueness from p. 143 to prove linearity of the assignment y ↦ A∗y. |
| 155 | Write the shear matrix and its transpose next to the measurement identity. Indicate which terms supply the two coordinates of the input test vector. |
| 156 | Explain why the reversal theorem concerns endomorphisms of a single finite-dimensional real space here. State the two-space formula separately if using it in Lesson 53. |
| 157 | Define a Hilbert space, boundedness and the adjoint of a bounded map. For the converse use the quadratic form of D = T∗T−TT∗ at x+y and x−y to obtain 4⟨Dx,y⟩ = 0. |
| 158 | Connect the scalar calculation `shearNormMismatch` to the adjoint relation on p. 155. State explicitly which part of the non-normality argument remains an English deduction. |
| 159 | Explain the change from algebraic to continuous linear maps and where completeness enters the adjoint construction. In 46.5 distinguish the range from its closure. |
| 160 | Supply the missing maximizer argument. For a unit maximizer u set λ = ⟨Tu,u⟩. For y perpendicular to u apply maximality to normalized u+ty. Then 2t⟨Tu,y⟩ + t²(⟨Ty,y⟩−λ‖y‖²) ≤ 0. Both signs of small t force ⟨Tu,y⟩ = 0. Set y = Tu−λu to conclude. State the compactness input. |
| 161 | Compute the companion eigenvector (1,1) with eigenvalue four and normalize both directions. Check the orthogonality predicted by 47.1 before working with complements. |
| 162 | Decode the basis index `Fin (finrank ℝ H)` in 47.2, including dimension zero. Distinguish the join over eigenspaces in 47.5 from a union of their underlying sets. |
| 163 | Use the eigenvalue existence result on p. 108 to avoid an unproved characteristic-polynomial criterion. Show how moving T across the inner product keeps the perpendicular complement invariant. |
| 164 | Turn the scalar i into a one-dimensional operator example and explain why its adjoint acts by −i. In 48.5 explicitly verify the symmetry identity on the restricted subspace. |
| 165 | Explain why the eigenvalue list has real type even though the space is complex. Read the nested joins and meets as the span of all joint eigenspaces. |
| 166 | Name the convention “positive semidefinite” alongside “positive”. Use the zero map to demonstrate why the Gram inequality alone does not imply positive definiteness. |
| 167 | Recover the symmetric matrix with rows (2,−1) and (−1,1) from the completed squares. Identify when equality in the quadratic form is possible. |
| 168 | Unpack `IsPositive` into symmetry and nonnegativity. Explain why adding two positive maps is dimension independent while the chosen algebraic adjoint construction uses finite dimension. |
| 169 | After constructing R on an eigenbasis, show that it is positive by expanding a general vector. Distinguish this stronger conclusion from the stated existence of a linear square root. |
| 170 | Give a second square root of the diagonal example with one negative sign. This shows why the scalar uniqueness exercise requires nonnegativity. |
| 171 | Label the conclusion of `positiveHasRoot` exactly. It supplies R with R² = P. Uniqueness of a positive operator root requires another theorem beyond the scalar comparison. |
| 172 | Prove injectivity by testing norm preservation at kernel vectors. Explain why U∗U = I only supplies a left inverse in a general Hilbert space. |
| 173 | Check the rotation on both coordinate vectors and identify its inverse rotation. Mark precisely where surjectivity supplies the preimage in the proof of 51.5. |
| 174 | Give a short key to the three map types for a linear isometry, a continuous map and a surjective linear isometry. Point out where an inverse is available as data. |
| 175 | Work one rank-deficient example with a zero first column. Filling its slot requires an orthogonal complement to all retained directions, so an arbitrary early choice can fail. |
| 176 | Derive the triangular factor for the given positive matrix by solving for its three entries starting with the positive leading diagonal. Retain the multiplication as verification. |
| 177 | Distinguish the general triangular-basis result, the Gram matrix identity and the two-dimensional Cholesky check. Add general existence and positive-diagonal uniqueness before claiming a full Cholesky theorem. |
| 178 | Prove symmetry and positivity for A∗A when A maps between two spaces. State the convention for counting zero singular values when the domain has larger dimension than the target. |
| 179 | Connect the two square roots to the Gram matrix diag(25,4). The formal example computes the scalars, so supply a separate matrix argument identifying the eigenvectors. |
| 180 | Mark the type change from a rectangular map H → D in 53.1–53.2 to endomorphisms of H in the exercises. Explain which proof would also work for the rectangular case. |
| 181 | Distinguish an expansion indexed by all input vectors with zero placeholders from a compact SVD indexed only by positive scales. State explicitly which output vectors form an orthonormal family. |
| 182 | Compute the inactive term of the example as well as the active one. Verify that setting the inactive direction to zero leaves the same output for all x,y. |
| 183 | Explain the reciprocal convention at zero and the nonzero assumption needed for unit length. The expansion asserts pairwise orthogonality of images without choosing a full output basis. |
| 184 | Derive the existence of the unit kernel vector for a rank-at-most-one planar competitor from rank–nullity and normalization. Keep the specific two-dimensional lower bound in the theorem title. |
| 185 | Combine 55.2 and 55.5 to show a matching lower and upper worst-case error of two for diag(7,2). Identify why a single test vector alone gives only a lower bound. |
| 186 | Match p,q,r,s to the rows of the competitor and identify the two zero equations as hypotheses. Add the rank-to-kernel and supremum steps to Lean before claiming a rank-constrained optimization theorem. |
| 187 | Move the determinant rules used here ahead of the volume proof or provide them locally. Distinguish the given orthogonal factorization from a theorem that constructs polar factors for every matrix. |
| 188 | Write the two matrices for the reflection and stretch. Verify the reflection is orthogonal and the stretch positive, then distinguish the signed determinant −15 from the area factor 15. |
| 189 | Explain that `planePolarFactors` checks the coordinate composition. Add explicit orthogonality and positivity assertions if classifying it as a formally verified polar decomposition. |
| 190 | Group the questions by hypotheses. The Hilbert-space argument needs a bounded operator, the joint-basis argument needs complex finite dimension and the QR identity uses only matrix algebra. |

### 8 · Generalized eigenvectors and trace

| Page | Recommended edit |
| ---: | --- |
| 191 | Put v₁ ≠ 0 on the chain diagram and write D²v₃ = v₁. These checks show why v₃ first dies at step three rather than merely by step three. |
| 192 | Move the persistence argument from the sidebar into the proof. If G(r) = G(r+1) and v belongs to G(r+2), then Dv belongs to G(r), so v belongs to G(r+1). |
| 193 | Contrast G₀ = {0} with G₁ for the identity and scalar one. In 57.5 expand the commutation with T−λI before passing to powers. |
| 194 | Translate `Set.MapsTo` into one implication about a vector in a layer. Retain the original commutation assumption on T and S, explaining how the shifted-map version follows. |
| 195 | Display the entire finite geometric sum and both products with I−N. Specify that a single exponent works for all vectors, a stronger requirement than each vector eventually vanishing. |
| 196 | Give the statement and proof of Cayley–Hamilton before invoking it in 58.5, or identify it explicitly as a prerequisite. Explain how successive basis extension along the kernel filtration produces a strictly triangular matrix. |
| 197 | Explain the difference between exhibiting a specific inverse in the geometric series and proving `IsUnit`. Mark finite dimension as an extra assumption for the characteristic polynomial test only. |
| 198 | Restrict the opening claim of nilpotence on each piece to finite dimension. In arbitrary dimension each vector may have a different annihilating exponent. Prove the polynomial Bézout identity via division, and use the splitting minimal polynomial to avoid requiring Cayley–Hamilton for this step. |
| 199 | Work the order-d equality for a nontrivial two-dimensional shear. In 59.5 show exactly why D^(2d)w = 0 implies D^d w = 0 by stabilization. |
| 200 | Explain why `iSupIndep` tests independence of subspaces against the sum of all the others. Pairwise zero intersections fail to guarantee independence for three different lines in the plane. |
| 201 | Define D before the proof and write χ_D(X) = χ_T(X+a). Explain why D is injective on its stabilized image using the trivial intersection from 59.5, so that block contributes no zero root. |
| 202 | Compute both multiplicities of eigenvalue one for the identity and the unit shear in dimension two. The same characteristic polynomial can coexist with different eigenspace dimensions. |
| 203 | Display the implications from an ordinary eigenvector to layer one, then the maximal layer, then the root multiplicity bound. Note that no algebraic closure appears in these four declarations. |
| 204 | Use the equation (u+w)t = b to classify the missing case u+w = 0. For the prescribed diagonal there is no solution for b ≠ 0 and every t works for b = 0. |
| 205 | Try the alternative diagonal roots −2 and 1 in the example. The resulting upper-right entry −9 shows why uniqueness in 61.5 requires fixed root choices. |
| 206 | Explain how equality of matrices yields a scalar equality at entry (0,1). The theorem assumes a nonzero denominator even though Lean gives a total meaning to division. |
| 207 | Clarify that the drift occurs for starting vectors off the fixed line. Derive independence of the two chain vectors by applying D to a relation. State the scope of the calculation as a two-by-two unipotent block. |
| 208 | Verify the value −60 by applying the thirtieth iterate to the second basis vector. Compare it with the first vector, fixed at every step. |
| 209 | Decode the cast of k into K. In characteristic p the pth power of a shear is the identity. Separate that general algebraic formula from the real picture of unbounded displacement. |
| 210 | Use one row and one column to illustrate that the two products can have different sizes but the same trace. Mark where commutativity of the coefficients enters the double sum. |
| 211 | Give the sizes of ABC and CAB before taking traces. Acknowledge that the bilinear coordinate product in 63.5 lacks complex conjugation and can vanish on a nonzero vector paired with itself. |
| 212 | Decode `Unit` as a one-element index type for the middle dimension. Write the outer matrix entry aᵢbⱼ before restricting to its diagonal. |
| 213 | Replace the opening definition by a construction using one chosen basis, then prove independence before introducing the intrinsic notation. Explain why input and output basis changes must match. |
| 214 | Give the identity in dimension two over a field of characteristic two as a zero-trace example. Qualify any obstruction to writing the identity as a commutator by the dimension viewed in K. |
| 215 | Identify the unit group in the conjugation statement and its coercion to endomorphisms. Explain why summing the root multiset retains algebraic multiplicities. |
| 216 | Pair questions 1 and 2 as a single kernel-filtration check. Award separate marks for proving preservation under commutation and for using the dimension bound only in stabilization. |

### 9 · Multilinear algebra and determinants

| Page | Recommended edit |
| ---: | --- |
| 217 | Label the transformed edge v+u/2, keeping the base vector and its orientation fixed. Relate the drawing to the invariance under addition of a multiple of another slot in 68.5. |
| 218 | Give two distinct bilinear forms with the same diagonal, for example the zero form and the signed area form. This answers exactly how information can be lost. |
| 219 | Test the converse of 65.4 in characteristic two. The one-dimensional form B(x,y) = xy satisfies the skew equation there but has B(1,1) = 1. |
| 220 | Read the nested linear-map type in two stages. Explain how fixing x leaves a functional in y, and why the formal alternation implication needs no division by two. |
| 221 | Distinguish the doubled identity from reconstructing B by dividing by two. For complex scalars distinguish symmetric bilinear forms from the conjugate-linear first slot used in Hermitian geometry. |
| 222 | Evaluate the completed square at (1,0) and (−2,1) to expose both signs. Connect this example to the earlier positive Gram forms. |
| 223 | Identify which statements concern a general quadratic form and which begin with a specified symmetric bilinear form. Explain why `symmetricPolarization` remains valid in characteristic two. |
| 224 | Choose a nonzero coefficient in a dependence relation and solve for that particular slot explicitly. Show how each summand in the expanded form inherits a repeated input. |
| 225 | Add the zero alternating form as a counterexample to the converse of 67.5. A zero value alone cannot diagnose dependence. |
| 226 | Separate the finite-family hypotheses for the dependence argument from decidable equality for a slot update. Indicate where the assumption i ≠ j protects the unchanged slot. |
| 227 | Establish that the parity of the number of transpositions is independent of the chosen decomposition. An inversion-count argument avoids relying on the determinant before its construction. |
| 228 | Show overlapping swaps on a triple. The order of the vectors changes even though the alternating value returns to its starting value. |
| 229 | Explain why a permutation sign acts on the result via scalar action. Annotate the order of composition in the two-swap statement before applying the sign rule twice. |
| 230 | Move the uniqueness argument from the sidebar into 69.2. Write the explicit signed permutation sum and show it defines a normalized alternating form, establishing existence as well as uniqueness. |
| 231 | Put one row scaling beside a whole-matrix scaling. Check the resulting factors c and c² on the given two-by-two matrix, then generalize the second factor to cᵈ. |
| 232 | Translate `A.updateRow` as a change at one index and contrast it with scaling every row. Explain why no division or nonzero scalar condition is needed. |
| 233 | In the reverse implication give the short link from independent columns to an invertible linear map. Explain why squareness lets the dimension count guarantee spanning. |
| 234 | Derive the characteristic-root product from the constant term of det(XI−A) as a second check. Show the two factors of (−1)ᵈ cancel, including the empty determinant case. |
| 235 | Separate the role of `IsUnit` for matrices over a field from algebraic closure needed to guarantee a full list of roots. Point out that the invertibility criterion works over the base field. |
| 236 | Construct the tensor product as a quotient of the free space on pairs by the bilinear relations. Show one such relation lands in the kernel of the proposed extension, then invoke the quotient result on p. 78. |
| 237 | Write the four terms in the English expansion before displaying the Lean proof. For the exchange map, show swapping twice fixes every pure tensor and hence every tensor. |
| 238 | Decode the distinct notations for the tensor space and a pure tensor. Connect uniqueness of the lift with the proof principle of agreement on all pure tensors. |
| 239 | Write the product of two coordinate functionals as a bilinear map, lift it, and apply it to a putative relation among basis tensors. This isolates an arbitrary coefficient and establishes independence. |
| 240 | Put the product-space dimension five beside the tensor-product dimension six. For the pairing explain that bilinear extension alone does not establish positive definiteness. Restrict a finite sum to finite-dimensional spans and expand in orthonormal tensor bases to obtain a sum of squares. |
| 241 | Mark the difference between arbitrary basis index types, finite dimension for the rank formula and the real tensor square used in the two geometry results. Distinguish algebraic tensors from their Hilbert completion. |
| 242 | Give the spaces and types of S and T explicitly in question 5. Require a justification that the bilinear rule descends to a linear map before calculating its value on a pure tensor. |

### Index and verification

| Page | Recommended edit |
| ---: | --- |
| 243 | Qualify the Cholesky entry as a two-by-two check. Add “algebraic dual” as an alternate entry for dual space, and distinguish the adjoint from the dual map. |
| 244 | Add “Jordan chain” at Lesson 62, “kernel stabilization” at 57 and “least-squares residual” at 44. Let the reader locate the calculation as well as the general topic. |
| 245 | Mark the planar scope of truncation and the polar example. Add “tensor basis” and “pure tensor” as separate search terms, and include the proof of the tensor norm formula. |
| 246 | Replace the external reading crosswalk with internal prerequisites and a map of dependencies. Preserve any necessary attribution in the appropriate credits. Identify imported results and the exact scope of the Jordan and singular-value arguments. |
| 247 | Replace the generic “Pinned source” link, which targets Mathlib, with separate immutable links to the book source, dependency revision and per-declaration audit. Give the exact environment and command for the published edition and distinguish it from the historical 4.28.0 record. |

### Release checks

1. Reconcile all 360 identifiers against the printed statements, examples and exercise solutions. Match domains and hypotheses as well as names. The revised manuscript should identify a calculation as such whenever the broader conclusion is proved separately.
2. Check the build in the pinned environment and inspect transitive axioms for every declared result. Publish the evidence with the exact source digest. A successful build alone cannot establish equivalence between prose and a declaration.
3. Test the routes from the contents, revision papers, subject index and reader on both narrow and wide screens. For paper readers, print distinct page numbers for answers and formal proofs.
4. Ask a reader to reconstruct the basis exchange, real spectral theorem, generalized eigenspace splitting and determinant product law without leaving the course. Unexplained invocations of outside theorems identify the next prerequisite to teach.
